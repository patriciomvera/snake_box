import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s11612 : Store4 := (node (node (node (node (node (lf 1138821) (lf 53332555817045) (lf 1117004866700378188) (lf 8560081960708442816524)) (node (lf 1319067) (lf 109412288176133264657432618) (lf 9371972904725949218860) (lf 1319067)) (node (lf 11363464596172608782356) (lf 8121032793) (lf 9150539925943575281722) (lf 11363464596172608782356)) (node (lf 140200551833775) (lf 3424599) (lf 9371954912317672259668) (lf 140200551833775))) (node (node (lf 79791760605869320014184452) (lf 139103053717709) (lf 1135030260326170720) (lf 7305766418486741418004)) (node (lf 8486285992611741450374) (lf 7315497005) (lf 8043735274921919152174) (lf 8486285992611741450374)) (node (lf 1531963) (lf 1040509) (lf 8043708269816829296716) (lf 1531963)) (node (lf 7047094345) (lf 3506535) (lf 9371972927815693402198) (lf 7047094345))) (node (node (lf 918828891447050372) (lf 827491) (lf 1144052852743716988) (lf 7010591507102250238000)) (node (lf 26941055082509) (lf 16040911023) (lf 8264979113515059462196) (lf 26941055082509)) (node (lf 33539064438813) (lf 3514795) (lf 7896161339924160348238) (lf 33539064438813)) (node (lf 1712209) (lf 3416479) (lf 9150612004428334268512) (lf 1712209))) (node (node (lf 5972893719) (lf 62129454243881) (lf 1135030259721961500) (lf 5972893719)) (node (lf 8781505959233624260750) (lf 2072805) (lf 9371981916323250487348) (lf 8781505959233624260750)) (node (lf 1564735) (lf 3391803) (lf 1117005965339525198) (lf 1564735)) (node (lf 990910679573102740) (lf 810743599364210734) (lf 1144040757645934694) (lf 990910679573102740)))) (node (node (node (lf 7158066364012550996100) (lf 68725718605909) (lf 1008922873689800788) (lf 6493974571253223391252)) (node (lf 1564827) (lf 1958059) (lf 9372080991117006307372) (lf 1564827)) (node (lf 104465954168982) (lf 1040507) (lf 1008908578629353530) (lf 104465954168982)) (node (lf 516129) (lf 3391835) (lf 9150621005030519259220) (lf 516129))) (node (node (lf 1646725) (lf 1843415) (lf 1135032459349426276) (lf 6789194540624220913696)) (node (lf 11879653541) (lf 15906480301) (lf 9371909855430677545006) (lf 11879653541)) (node (lf 94905178115550791936065562) (lf 1040481) (lf 9150539935839179931724) (lf 94905178115550791936065562)) (node (lf 13893214411) (lf 3457387) (lf 9372062999808240975958) (lf 13893214411))) (node (node (lf 1140973581) (lf 13134568226422340206628) (lf 1135002771930857500) (lf 8117423173124600873008)) (node (lf 103915728511141) (lf 7584161873) (lf 9371873829932193398836) (lf 103915728511141)) (node (lf 8389107765) (lf 3293449) (lf 9371900865823608832078) (lf 8389107765)) (node (lf 62127843434513) (lf 3473791) (lf 1117015860944175200) (lf 62127843434513))) (node (node (lf 50031738724379) (lf 9150634525732254580904) (lf 1144050653250650140) (lf 50031738724379)) (node (lf 7583703085) (lf 1876149) (lf 9372062981116543303732) (lf 7583703085)) (node (lf 4228309039) (lf 3522875) (lf 9372081009808703979598) (lf 4228309039)) (node (lf 48934106603593) (lf 95666438012974) (lf 1144050653250650224) (lf 48934106603593)))) (node (node (node (lf 1351813) (lf 68725718605853) (lf 119855693824090) (lf 6936768486617095995412)) (node (lf 55528894341157) (lf 8389533805) (lf 9371756733043346669614) (lf 55528894341157)) (node (lf 3825655861) (lf 14020088513050138345532) (lf 9371981919621785370682) (lf 3825655861)) (node (lf 1613893) (lf 3539291) (lf 9372062998708729348180) (lf 1613893))) (node (node (lf 1384601) (lf 2089179) (lf 136348502524016) (lf 8117423164328507850784)) (node (lf 3959791659) (lf 7584210991) (lf 9298167915131978907694) (lf 3959791659)) (node (lf 103366643761306) (lf 1024113) (lf 9150566957436944203852) (lf 103366643761306)) (node (lf 100344827939109294114947084) (lf 3359091) (lf 9298167939321234718810) (lf 100344827939109294114947084))) (node (node (lf 10403094675) (lf 108203214782563297027211302) (lf 1008922871206674460) (lf 8560280138883256778800)) (node (lf 8707709976289488437388) (lf 811091) (lf 9150548929844295155764) (lf 8707709976289488437388)) (node (lf 33538661785629) (lf 3440941) (lf 9371909873022863589454) (lf 33538661785629)) (node (lf 1744981) (lf 95666571690012) (lf 9372063005305799114848) (lf 1744981))) (node (node (lf 15944730714125) (lf 1007725) (lf 9371873825534146887724) (lf 15944730714125)) (node (lf 97318457409680) (lf 8121147447) (lf 9150593966940080570422) (lf 97318457409680)) (node (lf 69823216672815) (lf 3440973) (lf 8265123246295321624660) (lf 69823216672815)) (node (lf 9150593986187708924056) (lf 819754097153851444) (lf 855785090914435128) (lf 9150593986187708924056)))) (node (node (node (lf 1171591) (lf 51132995575837) (lf 123154228707424) (lf 6936804515414115024916)) (node (lf 100617059360931) (lf 7315693645) (lf 8043708253324154880046) (lf 100617059360931)) (node (lf 833265998702641304) (lf 14093884496544902529086) (lf 9372062984415078187066) (lf 833265998702641304)) (node (lf 47834057990211) (lf 3457381) (lf 9371927891819419615318) (lf 47834057990211))) (node (node (lf 10403029131) (lf 6510321753) (lf 139646433361927) (lf 8560081973902582349860)) (node (lf 12550774955) (lf 8523735119) (lf 1144009971320356910) (lf 12550774955)) (node (lf 4094124061) (lf 991329) (lf 9371981929517390020684) (lf 4094124061)) (node (lf 44535523106831) (lf 3506547) (lf 1144034160576168026) (lf 44535523106831))) (node (node (lf 954862087250813060) (lf 1908841) (lf 1135026961187029020) (lf 954862087250813060)) (node (lf 91277957943850287122169894) (lf 2072825) (lf 9371927873127721943092) (lf 91277957943850287122169894)) (node (lf 139100906021045) (lf 3375413) (lf 1008919573745631310) (lf 139100906021045)) (node (lf 51132995510293) (lf 1008900883457245228) (lf 9372063007504822370404) (lf 51132995510293))) (node (node (lf 51129505521677) (lf 909355) (lf 8412724198492798189612) (lf 51129505521677)) (node (lf 3959857203) (lf 7986798679) (lf 1144014369366868022) (lf 3959857203)) (node (lf 12819325103) (lf 3440975) (lf 9371927890719907987540) (lf 12819325103)) (node (lf 12765696388745191309338) (lf 1135006071070359604) (lf 7010483400919983849484) (lf 12765696388745191309338))))) (node (node (node (node (lf 1204357) (lf 68725987057755) (lf 1135019265209892940) (lf 8117423153333391573004)) (node (lf 10403111055) (lf 1958125) (lf 1116987273641852972) (lf 10403111055)) (node (lf 11363464596172608667668) (lf 8121032761) (lf 9298122885732774887482) (lf 11363464596172608667668)) (node (lf 17114325175) (lf 3473751) (lf 8486529211176512684116) (lf 17114325175))) (node (node (lf 1187973) (lf 17114603739) (lf 1144037459580928096) (lf 7674701299961603538964)) (node (lf 7046766631) (lf 15906676941) (lf 9371900848231422787630) (lf 7046766631)) (node (lf 94905178124558541550665770) (lf 8523817073) (lf 9371873843126332932172) (lf 94905178124558541550665770)) (node (lf 5302231115) (lf 3539303) (lf 1117010363386036310) (lf 5302231115))) (node (node (lf 1171471) (lf 843875) (lf 1144052852877934716) (lf 7231952435987167510576)) (node (lf 90673421238059478307651620) (lf 17114718415) (lf 9371864822732938641460) (lf 90673421238059478307651620)) (node (lf 68723570860061) (lf 3547567) (lf 8043735292514105196622) (lf 68723570860061)) (node (lf 62127843434573) (lf 3506557) (lf 1035951067114553440) (lf 62127843434573))) (node (node (lf 10805780629) (lf 66528037642341) (lf 136347495825436) (lf 10805780629)) (node (lf 3288719405) (lf 2072789) (lf 1116991671688364084) (lf 3288719405)) (node (lf 4228341815) (lf 3440955) (lf 1135020364117442638) (lf 4228341815)) (node (lf 12618104419557713788998) (lf 918829990421299246) (lf 9372063008604333998182) (lf 12618104419557713788998)))) (node (node (node (lf 565253) (lf 51133398294557) (lf 116557158940756) (lf 7010483405318030360596)) (node (lf 6509830173) (lf 1663147) (lf 7896017207143898185774) (lf 6509830173)) (node (lf 101167352037526) (lf 1007707) (lf 9150593969139103825978) (lf 101167352037526)) (node (lf 4094107697) (lf 3440987) (lf 1117009263874408532) (lf 4094107697))) (node (node (lf 1253521) (lf 17114603727) (lf 126452763590758) (lf 6936768493214165762080)) (node (lf 12416589993) (lf 1957999) (lf 9371927869829187059758) (lf 12416589993)) (node (lf 94905178124557991190806554) (lf 8389599345) (lf 9371900864724097204300) (lf 94905178124557991190806554)) (node (lf 13758980291) (lf 3506539) (lf 9372081014206750490710) (lf 13758980291))) (node (node (lf 5435957263) (lf 13134568224772871192612) (lf 1144009971319816220) (lf 8560145030894435418160)) (node (lf 6936768500368374268044) (lf 974947) (lf 8043735278220454035508) (lf 6936768500368374268044)) (node (lf 4094009373) (lf 3244303) (lf 8043744299713359953998) (lf 4094009373)) (node (lf 5839167571) (lf 3506559) (lf 1135030259722092640) (lf 5839167571))) (node (node (lf 12550627475) (lf 1117020816129196200) (lf 1144052852273938460) (lf 12550627475)) (node (lf 797232803100295312) (lf 1745077) (lf 9372080995515052818484) (lf 797232803100295312)) (node (lf 8523341879) (lf 3547567) (lf 8043744303011894837332) (lf 8523341879)) (node (lf 66526426882133) (lf 1116988374025961518) (lf 1144052852273938544) (lf 66526426882133)))) (node (node (node (lf 1613957) (lf 68725987057749) (lf 1117012563281772634) (lf 7010555462912068419604)) (node (lf 6641602578041397330052) (lf 7584194637) (lf 9371864819434403758126) (lf 6641602578041397330052)) (node (lf 8120639543) (lf 16980353213) (lf 1116994970223247418) (lf 8120639543)) (node (lf 55531042086981) (lf 3318163) (lf 9372081013107238862932) (lf 55531042086981))) (node (node (lf 7379454317793767374980) (lf 2089175) (lf 138547391594608) (lf 6789194542823244169252)) (node (lf 3959808043) (lf 8523735143) (lf 9371972905825460846638) (lf 3959808043)) (node (lf 104466155389082) (lf 1024097) (lf 9371927886321861476428) (lf 104466155389082)) (node (lf 100344827939107644646129676) (lf 3391859) (lf 9371972930014716657754) (lf 100344827939107644646129676))) (node (node (lf 46732801187861) (lf 130857454854342) (lf 1117009263874179100) (lf 7969876246530466807864)) (node (lf 1433647) (lf 811059) (lf 9371909858729212428340) (lf 1433647)) (node (lf 68723570810909) (lf 3457325) (lf 981897975981359182) (lf 68723570810909)) (node (lf 51133264076869) (lf 8926396444) (lf 9372081019704308629600) (lf 51133264076869))) (node (node (lf 51129237069837) (lf 893003) (lf 9371900847131911159852) (lf 51129237069837)) (node (lf 97318457376912) (lf 8523800679) (lf 9298167919530025418806) (lf 97318457376912)) (node (lf 105015911309487) (lf 3457357) (lf 8412697198885266473044) (lf 105015911309487)) (node (lf 1794139) (lf 1008905281503756340) (lf 7010429357724455305228) (lf 1794139)))) (node (node (node (lf 1237127) (lf 68725718556701) (lf 1117015861816655968) (lf 7231952420594004721684)) (node (lf 127005338427555) (lf 7315693613) (lf 927837188266770478) (lf 127005338427555)) (node (lf 1116994424628740264) (lf 17114710206) (lf 9372080998813587701818) (lf 1116994424628740264)) (node (lf 56630687948871) (lf 3506533) (lf 1008923971792142422) (lf 56630687948871))) (node (node (lf 1155085) (lf 6510321745) (lf 1135043454465704056) (lf 6936804524210208047140)) (node (lf 11745452195) (lf 8523735087) (lf 9372062977818008420398) (lf 11745452195)) (node (lf 8389107771) (lf 925793) (lf 1117004865827897420) (lf 8389107771)) (node (lf 12322920481182758551622) (lf 3252619) (lf 9372063002007264231514) (lf 12322920481182758551622))) (node (node (lf 1237015) (lf 62129454243941) (lf 1144034160575987740) (lf 1237015)) (node (lf 7010555477762724118670) (lf 2040037) (lf 1008905280094470196) (lf 7010555477762724118670)) (node (lf 139100906021037) (lf 3424565) (lf 9150593980134220103758) (lf 139100906021037)) (node (lf 12544200349672429731908) (lf 94566926385196) (lf 9372081021903331885156) (lf 12544200349672429731908))) (node (node (lf 51129237020685) (lf 811083) (lf 1008900882047959084) (lf 51129237020685)) (node (lf 3959873587) (lf 7986667575) (lf 9372062982216054931510) (lf 3959873587)) (node (lf 140200551866543) (lf 3457359) (lf 1008922872280514644) (lf 140200551866543)) (node (lf 104576584816600607743361050) (lf 1116992772072472630) (lf 6936768482219049484300) (lf 104576584816600607743361050))))) (node (node (node (node (lf 1335429) (lf 53332555816989) (lf 113258624057422) (lf 7010429358823966933006)) (node (lf 1269911) (lf 1941675) (lf 1144008871808729132) (lf 1269911)) (node (lf 93696104730989123407855654) (lf 136904768684216) (lf 9298140900131284402234) (lf 93696104730989123407855654)) (node (lf 17114325167) (lf 3490135) (lf 9150611997831264501844) (lf 17114325167))) (node (node (lf 1253509) (lf 1843419) (lf 125353251962980) (lf 8117423157731438084116)) (node (lf 11879653543) (lf 16980484301) (lf 8043744282121173909550) (lf 11879653543)) (node (lf 94905178124558541550665754) (lf 1040505) (lf 7896161338824648720460) (lf 94905178124558541550665754)) (node (lf 6107537483) (lf 3309929) (lf 1135024762163953750) (lf 6107537483))) (node (node (lf 9961448974183116652550) (lf 57731139018789) (lf 1008901980485435420) (lf 8117396151526836600880)) (node (lf 90673421238059478307651596) (lf 17114718383) (lf 7896134304032744914996) (lf 90673421238059478307651596)) (node (lf 4094074925) (lf 3383707) (lf 8412670173988967317582) (lf 4094074925)) (node (lf 62127843434569) (lf 3383707) (lf 9150621011627589025888) (lf 62127843434569))) (node (node (lf 12416393365) (lf 108807751488355205353373736) (lf 138546787516444) (lf 12416393365)) (node (lf 62125695688749) (lf 2072757) (lf 1135006070466281524) (lf 62125695688749)) (node (lf 4228341807) (lf 3473723) (lf 1144027563506401358) (lf 4228341807)) (node (lf 12618104419007622332438) (lf 954858787440328750) (lf 9372081023002843512934) (lf 12618104419007622332438)))) (node (node (node (lf 1155205) (lf 68725718605901) (lf 1117009264746889300) (lf 8117306064141126238228)) (node (lf 123156108083344) (lf 130857723052202) (lf 8043591159733843034158) (lf 123156108083344)) (node (lf 104465886920854) (lf 1007675) (lf 9298167921729048674362) (lf 104465886920854)) (node (lf 401441) (lf 3473755) (lf 1135023662652325972) (lf 401441))) (node (node (lf 1384593) (lf 1843407) (lf 1135033558861054054) (lf 7010555469509138186272)) (node (lf 15637815465) (lf 8523751535) (lf 1008901981559586862) (lf 15637815465)) (node (lf 104466222637226) (lf 8389599329) (lf 9371909871923351961676) (lf 104466222637226)) (node (lf 13758980235) (lf 3539307) (lf 1008926170815397978) (lf 13758980235))) (node (node (lf 11879456909) (lf 1062977070777794724) (lf 1144016568389681180) (lf 8117450194722365145136)) (node (lf 8707709976289488486564) (lf 974931) (lf 9150539922645040398388) (lf 8707709976289488486564)) (node (lf 8389107757) (lf 3522845) (lf 963883577471844430) (lf 8389107757)) (node (lf 6107603027) (lf 3539327) (lf 1144037459111051360) (lf 6107603027))) (node (node (lf 12550627467) (lf 1117020815994978472) (lf 9371756731943835041836) (lf 12550627467)) (node (lf 97318457409704) (lf 8523817079) (lf 9371864823832450269238) (lf 97318457409704)) (node (lf 8523341871) (lf 3227973) (lf 9150548947436481200212) (lf 8523341871)) (node (lf 66526963769429) (lf 1135002772535476270) (lf 9372081032898448162936) (lf 66526963769429)))) (node (node (node (lf 122887) (lf 53332555767837) (lf 1026943869269082208) (lf 8117360107336654782484)) (node (lf 1368103) (lf 7584194605) (lf 7822347324439237607470) (lf 1368103)) (node (lf 8120639541) (lf 139104060407996) (lf 1135009369001164858) (lf 8120639541)) (node (lf 97926681115941660810297348) (lf 3514795) (lf 981902374027870294) (lf 97926681115941660810297348))) (node (node (lf 1006739467) (lf 2089167) (lf 139646433361925) (lf 6936768495413189017636)) (node (lf 3959775243) (lf 7449927759) (lf 1116988373153480750) (lf 3959775243)) (node (lf 1548349) (lf 8121098337) (lf 9150593979034708475980) (lf 1548349)) (node (lf 8707800064226900869260) (lf 3424627) (lf 1117012562409291866) (lf 8707800064226900869260))) (node (node (lf 810731505810817156) (lf 130857454854310) (lf 1135023662652096540) (lf 8117450199120411656248)) (node (lf 25841409253391) (lf 679987) (lf 981883682330198068) (lf 25841409253391)) (node (lf 68723570745373) (lf 3522861) (lf 9150566958536455831630) (lf 68723570745373)) (node (lf 51133264076821) (lf 136348368306204) (lf 1117018059967430756) (lf 51133264076821))) (node (node (lf 18143888187405) (lf 892971) (lf 9371909854331165917228) (lf 18143888187405)) (node (lf 97318323159184) (lf 8523800663) (lf 1116992771199991862) (lf 97318323159184)) (node (lf 12819325111) (lf 3490125) (lf 9150566961834990714964) (lf 12819325111)) (node (lf 12765696388745191374922) (lf 98964972896308) (lf 8117234002149041668108) (lf 12765696388745191374922)))) (node (node (node (lf 1368199) (lf 139103322218709) (lf 1117015861950873696) (lf 7969822183543728963604)) (node (lf 127005875364007) (lf 8389501005) (lf 9371873826633658515502) (lf 127005875364007)) (node (lf 1116994424628740248) (lf 8523849849) (lf 7822347340931912024140) (lf 1116994424628740248)) (node (lf 7896134315035445444742) (lf 3408231) (lf 9150593984532266614870) (lf 7896134315035445444742))) (node (node (lf 42334217805837) (lf 6510288977) (lf 1144050653720461432) (lf 8560081975002093977638)) (node (lf 12550791339) (lf 7449731119) (lf 9372080992216517935150) (lf 12550791339)) (node (lf 33539064504349) (lf 3416479) (lf 1144026463994773580) (lf 33539064504349)) (node (lf 12322920481182758551566) (lf 3449251) (lf 9372081016405773746266) (lf 12322920481182758551566))) (node (node (lf 14429905047) (lf 66527500755045) (lf 123152819290140) (lf 14429905047)) (node (lf 8781505959783715651726) (lf 2040021) (lf 9150593965840568942644) (lf 8781505959783715651726)) (node (lf 138551150198964) (lf 3522871) (lf 9298167932724164952142) (lf 138551150198964)) (node (lf 12544200349672429731860) (lf 1116987274514333740) (lf 1117019159479058534) (lf 12544200349672429731860))) (node (node (lf 85837127663781805736280084) (lf 811051) (lf 9150593961442522431532) (lf 85837127663781805736280084)) (node (lf 1482805) (lf 2039929) (lf 9372080996614564446262) (lf 1482805)) (node (lf 17114325179) (lf 3424597) (lf 9150593983432754987092) (lf 17114325179)) (node (lf 12765696388194831515674) (lf 102263507779642) (lf 7010555458514021908492) (lf 12765696388194831515674))))) (node (node (node (node (lf 1597573) (lf 51133398294605) (lf 113258758275150) (lf 8560081961807954444302)) (node (lf 1269903) (lf 1958091) (lf 9372062976718496792620) (lf 1269903)) (node (lf 104465954168998) (lf 1024123) (lf 8486511182484352008250) (lf 104465954168998)) (node (lf 4228325409) (lf 3359067) (lf 9371972926716181774420) (lf 4228325409))) (node (node (lf 1384581) (lf 17114603735) (lf 1117018060839911524) (lf 8560172037099036901396)) (node (lf 15637749927) (lf 16980484269) (lf 9150548926545760272430) (lf 15637749927)) (node (lf 94905178124558541550600218) (lf 1040497) (lf 8043735291414593568844) (lf 94905178124558541550600218)) (node (lf 6107553867) (lf 3359083) (lf 1144031961552912470) (lf 6107553867))) (node (node (lf 7600842263877932630150) (lf 13134568226422340206660) (lf 1116988373152940060) (lf 8560118009296671146032)) (node (lf 90673421238057828838834188) (lf 62129722695761) (lf 8043708256622689763380) (lf 90673421238057828838834188)) (node (lf 4094074909) (lf 3227913) (lf 954876378217087054) (lf 4094074909)) (node (lf 62128917192783) (lf 3408255) (lf 9298194964217533874272) (lf 62128917192783))) (node (node (lf 1269787) (lf 136904835916005) (lf 139646433361948) (lf 1269787)) (node (lf 7583703087) (lf 1876181) (lf 1144013269855240244) (lf 7583703087)) (node (lf 8523341883) (lf 3506491) (lf 9372062995410194464846) (lf 8523341883)) (node (lf 1777753) (lf 981880385204600878) (lf 1135043453861691504) (lf 1777753)))) (node (node (node (lf 1220741) (lf 51133398229021) (lf 117656670568534) (lf 6789194534027151147028)) (node (lf 93469629776035) (lf 7584194661) (lf 9150395804158429397038) (lf 93469629776035)) (node (lf 1515577) (lf 2072701) (lf 1035930176393625658) (lf 1515577)) (node (lf 13624729795) (lf 3490139) (lf 1144030862041284692) (lf 13624729795))) (node (node (lf 1646737) (lf 2089185) (lf 136348368306288) (lf 8560118000500578123808)) (node (lf 3154485291) (lf 7584211023) (lf 9150593962542034059310) (lf 3154485291)) (node (lf 104466222637210) (lf 1024121) (lf 981896876469731404) (lf 104466222637210)) (node (lf 100344827939109294114947140) (lf 3482023) (lf 9150593986731289870426) (lf 100344827939109294114947140))) (node (node (lf 14027202705) (lf 108203214782563847118798918) (lf 981901273039798300) (lf 8560172052492199690288)) (node (lf 8707655931444491223180) (lf 974899) (lf 9371900851529957670964) (lf 8707655931444491223180)) (node (lf 8389107741) (lf 3375405) (lf 9150548944137946316878) (lf 8389107741)) (node (lf 6107619411) (lf 95666437472284) (lf 9298276029010826690656) (lf 6107619411))) (node (node (lf 14698373275) (lf 893027) (lf 9371864818334892130348) (lf 14698373275)) (node (lf 797232803100295312) (lf 8121147479) (lf 1008906379606097974) (lf 797232803100295312)) (node (lf 69823216705583) (lf 3375437) (lf 9371909876321398472788) (lf 69823216705583)) (node (lf 136904298930389) (lf 1144009971790233646) (lf 846773493613166640) (lf 136904298930389)))) (node (node (node (lf 188423) (lf 68725987057693) (lf 1026943869403299936) (lf 8560081965106489327636)) (node (lf 56628540203047) (lf 8389501029) (lf 7896134300734210031662) (lf 56628540203047)) (node (lf 136901614297269) (lf 2089087) (lf 1144016568390123578) (lf 136901614297269)) (node (lf 1630279) (lf 3424613) (lf 9150566962934502342742) (lf 1630279))) (node (node (lf 2885804043) (lf 1843297) (lf 139646903238768) (lf 8117360116132747804708)) (node (lf 11745468587) (lf 7449927727) (lf 1135002771931398190) (lf 11745468587)) (node (lf 4094124085) (lf 991345) (lf 9371972922318135263308) (lf 4094124085)) (node (lf 8707854107422429315212) (lf 3473779) (lf 1135026961187209306) (lf 8707854107422429315212))) (node (node (lf 954862087049461892) (lf 130857387475110) (lf 1008926169741606940) (lf 8117540271112959230008)) (node (lf 34637770711055) (lf 13651140118577370775602) (lf 9150566944242804670516) (lf 34637770711055)) (node (lf 103916399665325) (lf 3522863) (lf 9371927887421373104206) (lf 103916399665325)) (node (lf 48933972254741) (lf 783720902088310828) (lf 1144039658134306916) (lf 48933972254741))) (node (node (lf 51129505521685) (lf 909387) (lf 9371927868729675431980) (lf 51129505521685)) (node (lf 3691421747) (lf 8523800631) (lf 1135007169977909302) (lf 3691421747)) (node (lf 140200551866551) (lf 3408207) (lf 9298140914424935563348) (lf 140200551866551)) (node (lf 12765696388745191374874) (lf 1116991672560844852) (lf 6789122472035066576908) (lf 12765696388745191374874)))) (node (node (node (lf 1630343) (lf 139103322218701) (lf 1135030259721961477) (lf 8117396136133673811988)) (node (lf 6715398561535624495238) (lf 8389500973) (lf 7896161322331974303790) (lf 6715398561535624495238)) (node (lf 1116994424494424216) (lf 8523849825) (lf 7896134317226884448332) (lf 1116994424494424216)) (node (lf 4899528773) (lf 3457383) (lf 9298167937122211463254) (lf 4899528773))) (node (node (lf 774698310208405636) (lf 15101305041) (lf 1144052852273938437) (lf 6936804530807277813808)) (node (lf 12550758563) (lf 17114718439) (lf 9371765743541136310324) (lf 12550758563)) (node (lf 68723570860085) (lf 3449251) (lf 9372081008709192351820) (lf 68723570860085)) (node (lf 12322920480632667160590) (lf 3375485) (lf 1026943867859796064) (lf 12322920480632667160590))) (node (node (lf 7896026202252887867526) (lf 66528037642343) (lf 1117015860944044060) (lf 7896026202252887867526)) (node (lf 8781505959783715618958) (lf 2039989) (lf 9298167918430513791028) (lf 8781505959783715618958)) (node (lf 138551150149804) (lf 3359035) (lf 9371972923417646891086) (lf 138551150149804)) (node (lf 12544200348022960848916) (lf 1135001673023848492) (lf 1135033558256975974) (lf 12544200348022960848916))) (node (node (lf 85837127663780156267462668) (lf 614443) (lf 1026915280557473836) (lf 85837127663780156267462668)) (node (lf 31339638464533) (lf 66528440164409) (lf 9298086856935755857978) (lf 31339638464533)) (node (lf 12819292335) (lf 3473749) (lf 9298167936022699835476) (lf 12819292335)) (node (lf 1810525) (lf 112159112429644) (lf 7231916387398939181068) (lf 1810525))))))
set_option maxRecDepth 524288 in
private def p11612 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15b205dc0bd071101060d2828106fa199c1c68274807300e4020408f8176026404740c3815e030a141c2830635115618482bb016605bc1be8365071a04ac16a80c6869f0394057834f018900b6131802c8893090c22441b1834a06c2196c21106591116105844488a70cc43104117822e041a127c2b5049d113e0ad853c82ab086c0aa43d182ee04b21a3c183063502a619e81f6812702a40494289826e0a2200bc01700c20d1a026c04d007d084e0688457089e084c22c428981f2111c1e88100830b0b140c2831a81bf068c0d740db81be0a2406d420384ce095201fc039007d03460688201040a080c22a445188ae15c410d85b08897024431a40d181a21184104845081a30844105857e8197032c14280d088930ecc1ce8250888f04dc0b2811a805b097c2c1402b805a00ac08f406388a615d4034850080b3018c02c40518b0a096c2c4404780a2011a1e8c66106b10f3e1d281dc80670f3c1e88032875b0cec33741258722199c0924257846216ba106c3270ba106d6026803e803b095c00e8252809f013402781b483530eb410681a8849f090c127444584120804222844905b2111c117832508950d3e1a2834e86330df418c439b87320e321bac37507351a2607b831086930dec0dd4305822e042200dc183003502fe1418287036902b605f8130815703cc05580ad06090956160809d04a909960e781cb0aed0086010834904c91a1e0e781cb0af11a160cb81e48a7b02e409844858b1e14f427385d7013e1212341c2bb03ed1a0608880f70cff014c080467d866616b2337c329067217a214fc2b905ea07da0aac155053d19b60bb866d0cdd19ee07c8137024919e60b98677817a04ca0d9c1a5036519d602981de8ce7027408646718ce217aa310c3210c4119c619083290b9519be0bb831a8cdb0a24099465d80a6119a050c091014118c613f812a859f0b3c0fb4181858a0602311c1cd0199188619985cc8c0b069c15e81be865b050c0348604863f09ec0ce429d80d209c20d4c29d03510c7618f832d063a173218fc5e9063e17221c7c2bd071d182e07d81248c0b07e4092460386360a2409643b983960ee21e2c0b902590ef6029807c832b0dcc1bf40a7839e07ac0ca401d814e00721ddc15303f50ee60f581e2832b064c0ca41c1838206ea1dbc1e307020e2a1cbc0bd0259076e14c8396832b081c0ed819487630f1c0d68194835306a40fd429f853e07ea1d7c37b07190eb60e7820d034a06721d5c1cd0753069c0ce41db83b60e961b4838a872f064c0224395852e07ea1c9c0b302550de61bc838103c50e3e057837c832b06940ca436d861a19b20d8c30b036109d60d2827484e30c341c7426f84e209ba127c2f9049d046e186811a86870c241cb4247861619720cac30b0685049e1868126808b0904123400b8016065200ac01500890c461e2831086d70eec1b6435d86d60d721aac36b06a90d361b5834c870b0e541c24375872a0dd21bec3af07510d6e1de835a86d30ef41be434987260e9216bc3b905ad0c661db82d686230ec416b4281875a0a02124c3ab050100861a4802083fb0da41b583cd03ed048e186812282570c340954125861a0492094c30d025107ee183831083ef0c2418c41f5861607f20cec30b03e9033618581f6818f0c2c0fd40a18482092204fc2a1018d019605c80cc80bf003c0324055801e015200ec01d013d015e00e80a0803f007c0ce4041801a0102023c00f00ad006600c80468037006c02f4059801e0162049c0110125030e14d8091018517e6301862500ea18c21a9c5f90c1601ec31841b98c0a188c0dc862083c3003c00981e083df0ebc1a941e183de078232dc1a70cb50cfe059833e823702cc08d4397839e07da1bdc3af06f50d46048835085670c24159831886a3090414d80e3015e051412480c3072e0ef41a8424b84960b5a20bc289019d0e661d78398868f0eec1a3802087830e7c1c643b387820ecc16b43b5877a0ed416b4415882a105c019438f85ea073c0fb838f072a0d9c1e5812704f20c62336c1270cd607f21d3c2c5074d19ae1b4836b072119a615f831a87030ef41c04275861a01a410782748ccf0dac1b4439f875e0e7a332c661077d0cfe1868163067d198e1218662849f066c127465d839e07d21d4c3a905010a3605e828c870f0f141c340f182ea04ba076c0f1005a03b2128c24304a10e9e0bd831a8303060418d4345868a0e9c140434186820e3a1c4c179026506b61e08388835706b40d58008867b0cf41c440cd82b60a9c0664373875e0dca1abc21f0cb909ce15482728687073410381f480bb0174084418b86860d5a082c18b0209036605980d88cc7066c128437185020e341d783a886bf05d4096433f81f6048a0d8c1f503620e1c1e2836e83530e1c1e283be831f007c0c781a9033909ce05c828c80ab014402a406580a2019402a403f801a00fa0fcc30706be0d9c1a28341077e0e3c0fc8273062109d609482d503f5031e0488151018d09be137827505ae048c125c3b5077a0d8a063c219032600f4120824b072e0cfc1a88371018e09fc0d94661878a0d7a32fc09901c1020e041810c867b0cf41e340c78542031a32ec2a506290d861e3811d87820d82063c03d018d046e07c812280630474018811a8cb70c2c0e6820903e91966160809d04ad03d6015803101e9) (ReplayFast.packedGroup 6 0xe410582e30af900e6098847d0cca173c2e480e908be00ac01c805f05ca192402680f500aa020403b405f8cca173c16a85d10442180c2be813108fa19942e782d50ba21724074845f0056056426e8047074e014c0768612807304c423e82d50ba21724074845f005614d401c803d0bfa0e9c076402b805600fe16a85d0805700ac257818109e205ac2e8802b095e08cc2ce82fb046216bc0e782c5017a058422f803f09ba0bc422c85cf00ce08443348235010e1714066855b01c20e3415a819b012a094201fc4f101fa00c420d841d02d6174401584af08be00fc09880fd02be1164036806b00ce0444119859d05f608c42d781cf058a02f40b0847d046a0204043855b01ba03840d381b5012a07d41c6839f00be00f429a82a503ae06ac04d85c500eb0ad4331405f831217da01fc02b095e02f40b0812c80570584098847d01a605a407184f1009e13740a282cf025e0204042845f02120434015805f014a00fc03a42cf8262013c0af813108fa013c26e816d0ba205842e482e10cd217042e2825b06a104c609885c10cca0b842e741318262056c2e78297059e137422f82eb0b5e08441dd83bf070e0d7c119859d0caa0d9611a855a86bf04c40ad81da85d704c40ad823103b50b5619385c8826304c417182cc82630b3c26e845f0afa014c05c8131008e117c16784dd0172051c1af84f10062044430c42cf85ca0b3633285ce80df01bc2d741fd85aa0b340b781fd0725053e0c084f0827704ec226814f0a350a6e33485de809f013c287829b06ca194a15cc21704250a6e167804f045e0b94175850f067215fa0ecc2410535063e18681d8809f0ae428782e5059e09f2017c02f031e013a1c7c2ef07710d9619c850e8613060c33442cf865e143a0f6c1ed03a10a6e14d838e85730c94287427b816609ea103c1cd0326081c0ef412386120ae40d1837d06ca0f241678122863b016c04a831d03c9143e28783210a1e0b7c17283270bcd199619885c88a23096c127450f85be0b9428785e9066217b2287c22f05be0b94287833106661722287c5e70676173a054c0a90685014615782b1093900b601680508543083c15045078a1e141c19385108a0f1994117850685430a8401e81b0879f084432a42018402014c0e683ce8ccb0cec2874035806a00520edc14b0b9e0c842e841b383b6064c0d9465d865e09f232bc1470cfd19560e783a882970ce407540c582960312050c29b0141194e11781d08c6b0cdc2334631866e16e2144c053051109f619b85ea82530e2c1c883b50cce09f4094462b88d6082c2de4621839a072c2cc413b827204ec23544d585ca1352305c1390c15187e08e81ad0c3d07260e481ba8c3f18c40fa43d184820a6418682bb01660df21d8c3b103ed0f361e882d684ef199c1e683670682073c0fb827703e9097e12f824e8c1701a4305460989be0f1a260c20b0c3d07ee05981fa8203014c09e810083f7048c33281fa8707004c00681b68497082c125414180a60c440a0431d84a20e0a13fc2fd06560c720ecc0b304fd05061ac810081630504058829503b10e960ee83a503390d1602180e085af0ae40fb427f857a068c1a2427b834e1882125c1cd00a603e4034813d05ae031c13f827b049604a216bc0f907160e441a0836906b6199c0ee810102520bfc13e82d683a7004c00781d2863f0cdc18f428d82fa19a20a4c28d0982052428645cd829e04e428644df861a047431a427180d2082c13841d1866e07421e8c33d075107460e8831f864a1732146c13b026e137a075c325065e174a052c0a501d5075e162828c83a308c4197865303ae0cdc17e81d109b6172c2d6850908ba045402981470616073410583d10c1213bc3408359070e0c7c315460988f606040bb866d095a03b4023808101c6184c0c486088ca70cbc19b858385ca172a0ebc583066e16b4277845d039a01a409c820b03ad160e0c083370b5a117425680690272082c2c185f88c6b086c1d945838cd6188a1e8c15b01720f440188619078b011c098437582b60f12178c1590b05075e18682f102c603ec0eb837480bb060c02e43d181720f42315c2f10d11080610083aa84a70afc129458382f60e5a1cdc1cb073506be1b981ae88b7090c15a81a706f9031605780e30189080e10185d683b307640944307860e072c2c1421b84fa0b4c09142098412086c22d40df8326037a310c2bd06f9187e034857084ab096412a4571839a15c230ec2a30499160e1218582830f061c03e461b80d208942dd46118386037a2fdc0690bf30594059812686eb058c30541b386ea06ca2f9c13902ca02cc0eac06903aa162633581268367081c0d9458584fe049a1b1c09d020d075603481d483af075c1b180c704f60ed22c1c2f907690e6e0f581dc83af0c341c58391076a199c13e812a83ab081c1cd41d383aa074c0eb4571834e031a29ec011001a032a0ecc2d306f9031601e82a1018901d62fd862b00ea18420eac1d703aa076432941d38c36074c30e415782ae0f12280c1a703e911660bd8676873707340d280c686a7051c1a94045840e0a3c13181cd03260694022839b018d0d4e029861882e7052c0a3846c80f305cc1cb40778bf20d4c03b80790be5112e0a2844a83af195c30f81d70ca9115e10c820b0a650e2632e84e684a30e7c128413382ea04ca13ac2ed05ea)) (q (ReplayFast.packedGroup 6 0xb8419b842480670b840ac80c5004a008c0078027005200f41f783eb0066088c1f3826d008a0f8c171821f05ca01ec1f283e101de0f5c222805301821852022c0c507d205641f7822307ce011417183e4808b098c147800f002601140d9819300e2189a01ec06502b210f4111841307aa08dc170800f0026009c014806f04da0a3c171840d041600f417283f700a601ec2008193034a081c313837f059206ba03dc2a7018a008c0068011004e087c02c80bc807b01941ea8159087a088c209823700de0b8c206820b004e00a4170826d018a008c008801301de0f74072803d0802087c03d864d048a18da01ec00d002600f2032c0c50046009c079815b01ce038c032404186160102032c01107a60f6c172806505c60fd41fe840b022a0a220adc15b043a087c0b883370816064c1ff417185c2013c0098025004e00a408f817104da193a0adc2e102b505c600880130606190c122863282b705640038027005209b419b843707a601ec12e842b04a608ac113801e80f7003c00686010c2e01ec328415982b2052e192814a82b30b6419383210865054610583aa829f0044009861c829b0314011800d0022009c15480b90179044e07b8112828b0b6c21240c5818a0c84193843305b20514062814b864e00c20a2c325018b06140a28185018a0506211833b086d044e12083b4818b05040c281e1043a0312088c11307ee04441fd4113822604541f84141830a0502092c125019905060a082d901890306007800d002217d4060860c807b064c01e85fe828305040a2c43d066e10da0a0c141045e102419c840c828304240a0822f0055050608486528263004400982a3049a0b6c13540e986621102062c0c5088101ae03580ba81a303a40688450825f15ec195857e8093072c0ef4035809200d2096c291052e175a078c3310a2d03ae078823701d5036622980d882570cc423340fb81f600aa08ec3890b1d042619c833b00610416275846b00a6164a078c0f104fa17b2078c331065e01ba075c0f104fe041407540f181e200aa082c3350bd503ee0e8858081eb03d411b80fb064a197207dc0fb066201ba07dc5ed064e01ba07ac1db0652052c078c3330bd903a615c80d1042608542bb40dd83a200aa06cc5d3067617aa062c331086d00260018001000a001c20580310832002420883d307ea07b410a8200817b03cc06740ad81c603a41f440a5839e0e741d081ad070a195411c81e281370c940184009880e1014004408b865e00c2040c2bd01f6058c17d809700be0e741d1811d03160d7419f810501b101661458285070500c603783ad006208c42da403180de0eb4231809b006212d40c084f500b2144c03480fb0c160cb41b385e7068202f202cc031096a05ec056403180de029404d80dd0a26020427a80d308c601bc04580c5090603b407182e305ca162c271803100a6044430780590c51031617180c4817b01bc2318205017903760378463040a01a409c85f906ce07e41a085e7017b188c078408181a6118c037808b02ee19b404083330bce0dd424180ed01c618b204dc1610cd2177404d80dd0969026e04d851302c202b633485dd0466168c05e82c500de118c10282350ac20ad40cd80ad00ee02541a240dd88c601bc10282b7046a158411985a3033602b406b8076815b069c12383c100bd029619985e6813705940b184b5030213d2037c02b08c6026c28982250b6a01a403783210bce02941b38341007202b2052c1670cf60b94271409b814a12d404d85e902da118c11285b5045a158411485a3039e0bd41e68211041603c42f340a5814a19e4231806b00ce01e409a80bd02ea026c2f482250b6a10c421783210bce0dd40ac848309c608b42b080dd07160e441b4834d05c6162c0e6820b00a6077c03f8191007600f429d821f054a06dc04382870cbe06aa06ec2250b6a069c0fa81cf015b08a42d140a580de0294056817908c613d417b82250b6a0b941ba84e3090603dc0a8803102d604442f880dd01e30b8c2c540dd861607340a040ad80de0c842f384b509ea05c415d82f7044a16d4056821d043e162c1d8853a818b118c2c584f505ca056c05c84e300620f140888352815b12d417085d501ba14ec06280ad0905031614c82250b6a0694120830b015e0a041aa80c508c5037625a84f5044a16d4172835705c6118c271803102b6162c1058111090603b40718644815b0a9c0ad8314814b0c842f3409b862e01ba049c39f00bd01de0d38655075e06fa03ac1cf04ee187c09583c704f207da037c22f0bd101b60e7850080571724106802b04ad017e17c80748087010c0df403f83460f441e4402b805600fa02ac2f3056500e60b382f5039e04e403481f504ee1612015c02b034e0d92015c02b04661672015c055068200ac28581cf007207d202ac2cd0b9208341b3802b0a160b9426e8447095e053c1b3802b0a16058c22f860b04ad013612082990346092201cc06908bd00ae01583a7007d00ae01f804d00560564166402b80721374015866d006100ae01c802b0cda13c2015c17d026211f425780e3005604440768640809b12bc01c804d02fa04ba026c03901e213c4056804d026211f4071805509ba00c4088863f03b6024c170863b0122170202ac2e503b50136098847d028a053426e82e50b9d00e603782d50ba205f433285cf08be) (ReplayFast.packedGroup 6 0x16dc08f834107960152061c5530a8e126c0b782708027004c04e80b780a216aa04ec32100870c9c2d24039864a15b2009c037007204ec06185690a3617ac15782250b7a01a40d3811f071a0e441bd86670bf6001c00984bd09fa1224160817f0cb2027405b819700860382068c66102ca086c0c740cd8386009416d85da818703c4075813b044a025419885b9042201a41e781f9068217ec00383c3097213e41ca8202812b0cc42b24039806e0c8401c4093864e16da01cc039064e145201cc225064e059c2b180390b6d01b6335811e80b7073c0348127023d00f609e8064805b117401e802c806f00a422e803d005200b6061845c80570be408b831d060900a601b802b00520744171802c806f0b64014402d866e15ea014c0dd005208c401b802b005a166c2e585ad051a170c0858211039e0bbc0cd83a9015a0e341cf8301049d00b6016803781ba00a4118817d046a0b7401b859b0b9616b42bd85590396196c1c6838b06820e7c1c083c302aa19a423d85c302ae0be40cd830700be136c0f280f7012a016c08684ee806f0374014823105ba034411a806d0662167c20f85b10afe09942ae85c7055e0eac0d382f903360e341c580ad00ee0dec1cf838103d206ec007805f049e079416380a3002e032c1a5803701aa0052036c28d01b900a60368141005101b609880dd025e03342868093023213cc11a85b100d201b41c88667000d046601585b100d2172c2cf8183046a1574036838d073e097c33485c6812714342d8806901ba173404984f3000e0d9c1a08136812714342d880690b3e060c11a81170aba01b408c8095013a0e3404985c6819b04bc19880cc82830b7c0984137846a01b2098c0dd030a08d4097814902320cc428484db095a16b407c8165065904662cf850d0b6212c42ae8069039e069c08c412f84620372083c1a706e21952036c59f0b6201b42ae410180b61a1206ec0dd01f7040406782d901f503ce0e580f281bb040408380dd064e15ea094c1cf024a0d0a093c0f9024b0c34094411f80d201b2085c2350ab1033628485ad00d2166c2e585090b5a050c10881cf0216033208dc31f00550466059811182ca0db2085c34107860e5417385be80cb05bc032811a80df03e4037867a820f0b64067409782ce0f3201cc2f5012e00e2040c59b0ab2142427784ad0102170a080c2e3019d03fe191857481e703e409b84de81df0c942cb40e9832a0122067c0c1019d039610b82050b6d038e0e683a481bf01a402b404585ee011202ac16700a9033e229867080cb0d840324029805200aa065c30b08b503160a3868081870cec198846081830c9c06c40bd864a1552058c2c5063502b60e783b70ca9000600082728153070c15040a58b42027c296402780d2009a04bc33d05ad023603481cf024901ee03d8481064e11fa045c2fb012e066c052805e80f711fc19d822f08f101d6059816f024d01c612d80a080df195c029818680cb05bc3414059834a083c0ce40578b1215c2028c3310b4d01160b583cc80670be40cd82b5034e073c1bc81ba800300040d540238576008a008c2b1002100a60e8812e804f0bd403a40258532037a011c2f50151007e185827a803b082431540038386000a00dc2bb03f90066156805080270c340584011852a0d3a007c2af0391003607c810080130c2c125400782c6182a002c2930c21000e0d182af037500060278003000e00a400d8033003a000412c80050866100c0a7842904b610b400f8252800b0074002833107fd0016002800906620f6a004c331000a000412c814f018a008c01380f30012000c0088425015a057c2254001803a00240018065000210cc1ff800507b60d440a2808a800301940008027003a002400180290662100c00283df06a210a40988267008900160628023004e03cc001814d02ba14f2000c00500020314011802701e600cc0048025001e004407386170c7203fc3238183023100160008161018a008c01380f3003a0024001800d002210cc1ff814f084a0a5c1a883db029a0aa406783fd00b203e40ff807080030314001806f000a009c06280330cd2015c009802301e6000400d801900f6039c303864b01ae18f203dc0c50046009c079801d00660024006801107fe10941a883db06360aa420b40138022004c141824c80e304fc0fd406f87da0cc41f44065818a0fa400180c506620fb200ec0650066000c1178331003901960198009000610cc1198231081e10440d4815307a5017607280c280670564019401b82b2006c019c437000603a200dc01b045600ca022c337087500ce0018433003b0cec210401b866208ac199841880130fd4001833107f1000e0628023004e03cc0018033018a004400480ad003a112c027801a807b0cdc16c802a803b00cc17080250046009c01484150676109200dc3f306760fd2004c003001a004406583db0066000c006801101960cec1ec4003809e001401380c5003a015c00482d9000600f40138025023e0172001c03d004e009408f80030216006c083401d807a0c24004c03d018a0014003802900120afc00e8235003f08cc00f402d866e0424015400986260b8c0628023004e03cc01282d9023e00f401982e1005207c4046823504620024014802704d2044402281d300590116317818d0c8d00f60ac814100670b6401982e1084e))) (q (q (ReplayFast.packedGroup 6 0x1e401780670bda07d416e838d07160e442c9810500360dec1b4834d003a0124000807f03220b0401d85e5017e066c0e04003855e069c0e780d30616083c02c81c305260e341c581b106e60dec1ad8005000606f40cf81970332066c01a85e5069619641b584fd05f6044c062800a805f0bbc0d381cf0cf2019c0fa838d07160e7c1c0825f0096179200cc01905be03d200cc0230086008c00f803d0031009e0af83968033007c011800700220bd40e780270caa0f341c8807701ea0d340a38327008a062427b867905ba019c1de806c8023013c011801f000e00dc01c8569097a0af42d581a7039e13ac18585eb028e039c00c848902be03b414a80af0bde0df40088106803307cc00c801d009a164a00cc0b9097a17ac07384eb028e16ac0d381cf03e619541c6838b07220dcc1b4835b069a00fc29f82a9009a164c00c8105018a038c33a85ed09fa079c0c881750266019c023807d0312189430980ab047e021c01781b8809b0b7407a403f8bd603d406682dd0b2500e601180390085005602980148073007c011803d007100461c6801100e607d201ec0f504160c9c16e858c80730bd400f81cf0046009c1e6816d00c1009e19385628047013c00f832100a2008c19884e68047084404a83cf06820f0c1dd80eb05b604b200fc037003e089402f401f806e0c8411283310b71006e04780990192020c06d4019820a164c00e801583d6038a007c22d006d001e01b822d000d003604f85b2800f00dc1178007001a145c007800d05b2026a006c007001e0b6419383370a31001e01b822f001e00dc00c8006801315e42b784730a56073c054400785ca005411282d90036001c2a8856f0b52166426986210012082c260805307160da41ad81dd05fe0032003c687009a008c09c801f00d2082c260838b07220d6c1c0834d0cce01bc2748007071e12fc0cb819b0cb2138200fc30d09b216ec07c811505de195c1ac831104820b842d9401b844a0b6400f801b007203bc034820b0982009c19284d0804f0e44333834d07160d6c09e806e803f089416c82f5003e015c0e5803d0416025c01f401f844a0b6409e80f9004e016c05e82f502ce007c14f405b85ea01a41058128804f03e401383250ae900fe01f84c680af0c942664055866e13a2026c4cf0b2215e42a4813d00b500960c980e90049010619b85a880430cdc2c8401b8a8213142a7801b0a95007e07983c680330b8c007401585c6089400a8019093a12ac25184c100d2082c1c5839106b60d34333813900de024a00cc0190042082c00f804f091600fe09c81670539007e105813d007e054416c801e807f059c0514021894a12640b382f5053e0f1c07982e50919007e0e6820b00d203f409e80f9024a0bb40204019892a128400f849e802b089400c82e301660054010803f05b20b941ab81350046059402a85b8804715440118556807f008409c809d0be616e2011c56709920bbc00440218a9215bc2bc868700d2047c1a080210a560b6417283570b22133c09a82ef024d00862a482bd01660c3402682e10b0d0056059822500320b8c0b7801505b2008c1728357026a008401f80558416037a01fc0ef05ea019401ec32509ad008613a8021064a018a011c16f0a8e15342a9813904e1006e1768008802b089400c82e300460b8400a801b04160864297401b82de02cc01e8069034e006c09c836c807b05bc293856b0ae600fc14f4015807a151428e8543053204e400a403d84160864290402385c60064112813902de02cc011805501be16540b782f5053a00f426a4055804605bc05980c300a9008e0b780b30046015c292856b034601a400d836c80af05bc17a829d007a015a02ac54b03aa147a010c16f004201d2011c16f0a8601542a0401985c6089400c82d900460c9c25484bb0956128c177800901270b942484041894e123c17a80f90251008e193802305b20cdc0494023826a0d5a00cc22505c60b6400c83270952124c25d84ab09460bbc00480a709220ba425940198032008c09c8040804704e4011405785ca132a011c16f0166008c149801501fe015c191859702460bd414f81cb05a6182202bc3230aa9005603481a5041e005422a4023816a02dc0348323041605bc059802300ae153a05bc3230a6102d619185288083027414980b50386010422b820f0af10106068836f01660b8402085f3004a16ca020c5790082161a05ac5570be61522051c497053a1262049c0b30ace16a42dd861b012501061208040813b02cc29185330a5a01a4049c1cf034e044202dc2ef00b501de19384e480db0c9c2c64061864e12da013c167004d017e04985bc80ab01a4011400f806e08b4007404b8cb20404339402186c20b5a00fc11f06820f2c0b3829e802f035c302401585a20b2c1698125018d003e01b822f001d004e0368006801f003c05b809d001f004c02a80210bca15a421f851b0bd6003c02585bc801f066c15a82f90486073c0d3811f071a0e2c1bd839f070206fc0dd800f049e078c0f282c7038a098400b801f01960d2c05a80148097089401b4021806e004c02a833101d6145c0a185650bc2066c15a82f9086a10e417e82250b72073c10881a7079e01dc056838d07160d041bd839f07020f0c0dd824f00be07941ca81a10096028c030802080ab004c19083270ac6177c28a8037044a) (ReplayFast.packedGroup 5 0xf401c866d010a0c14001801b007500f6010833b008a00d2010c33b004100e619d8032803f00f42838025008200e40cd801e80930ccc00b40378cfa008a014c029067600da014c029066612b2023c333006900b6016822f000d00b6016801b066600ea008c13f01f20042022c02f0116008a005c2290001001e00580068003002c000404380160302020c00b09fd00fe00585ca807b002c281403b8016119201cc00b0a0900de00584b0806b002c2d24033801613da017c00b0ac500a600584b6804f002c2f5402580161452011c00b0b6d008600585de803b0cc42ac400d819e002e16c800b003a08bc16c800c803f071c00cc2f9001208e4019400d80320032002c005003b04240164017845e005a00dc33b005900660278002802302cc0084017846600da008c2f9002100561148015064e117400183210b050056114823301f500460cd8243061a073c0d383b308920c641bb801704dd003e1878006801b052c31a8468800f001c095846a80170b940014007864e0c842324005800e002a001c00505b2000c11480078466042408d4005800608cc11480ce8007000c002801100020ccc003800106761392003c003045e001c005c1090051001e0018007068e0aac0c1822f005208c411a82d906760ccc07285a50b6e0a6c0068562800f000c11780290462061411a814706760ccc16c80e50ac616942db84f7096e03dc0b4808b011a0a6c0be8514800b08bc0144003800a000c000823701b1001600183290001000e0088007001600540b980110052000c1ab82e3000e0894007800b05c2001400ac2d90295004616c8108801b0be40cd8009834e1954056838d047a0d22001c00105c6000416c814b006e001c000800f026a0b641708225001600440048019000601042d34003834e0034105830b0caa0e341c5836906b6000c02a839f00a603141cd84fb0bb205d404881d90a22040c25d85e3021e0d8a006c0210b1d0026238847304160052002c0050036002422b800c8037157c264852308e2027c2a44015834e11d42398487002a11b2001c003006100662b383370ac9004631885ba801300242c7400d890a0024310800d002219541c6838b01520e640f7835b0a6e130c038805d018a028429c849304aa13b2008c0a509a50036236847508de01ec02981c30049002e1ba8089089d001623b84d90a6600342bc4003823a0e6a000c037045a00dc1178007003e008c0088019009e17ac0bc80270b5615a427581cf0616000427e82fb00060e2c1ad8113018a176c1738592800716ac2b481a7039e07d403380ba800313ac001853f028e0abc0d381cf088605e403581f30cf2)) (q (ReplayFast.packedGroup 3 0xcc0028183000500460088009004e05f4117803f0672000c0184009801208dc00940118022004e000803a8023004411b800c802308d40178025006a00b4009823100450026194803e800700241998009046608bc00880030662166a008c00906360b0c117801c80070024001812104660c6c16182ab016219a41178331095a170c040819b046200dc0e780110056136a004c01704660c6c161801900120cec0234019867600ba004c66900420be4117831b0556066c00c823b038e00241188036803319a4010831b05560064118833b004500660cd8018800708c4024823306360b0c15580b10cd208bc00b801f0052) (q (ReplayFast.packedGroup 1 0x10c005800680070cec00b400180060ccc0018015002e00040074003800a00341198002800b08a4001c009004e000c117803e800708dc00480270022) (ReplayFast.packedGroup 0 0x8003000a08dc02140058006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11612 : (runProg 5 (evenMask 217) (s11612,get4 s11612 0) p11612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h111 h120 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s11612 := ⟨⟨⟨⟨⟨(R u65 Z20 65),Z2349,Z4502,Z6827⟩,⟨(R u111 (R u79 Z735 79) 111),(R u53 Z2736 53),Z5182,(R u111 (R u79 Z735 79) 111)⟩,⟨(R Z1311 u58 58),(R u64 Z3069 64),Z5548,(R Z1311 u58 58)⟩,⟨Z1597,Z3719,Z5773,Z1597⟩⟩,⟨⟨(R u4 Z158 4),Z2391,Z4666,Z7138⟩,⟨Z966,(R u53 Z2763 53),Z5269,Z966⟩,⟨Z1447,(R u64 (R u32 Z3268 32) 64),Z5655,Z1447⟩,⟨(R u4 Z1837 4),Z3791,Z5806,(R u4 Z1837 4)⟩⟩,⟨⟨(R Z279 u78 78),(R u57 (R u53 Z2512 53) 57),Z4730,Z7634⟩,⟨Z1088,(R u117 Z2845 117),Z5333,Z1088⟩,⟨Z1508,Z3337,Z5708,Z1508⟩,⟨Z2030,Z3875,Z5840,Z2030⟩⟩,⟨⟨(R u4 Z555 4),Z2673,(R Z4887 u78 78),(R u4 Z555 4)⟩,⟨Z1181,(R u122 (R u121 Z2977 121) 122),Z5411,Z1181⟩,⟨Z1553,Z3591,(R Z5747 u120 120),Z1553⟩,⟨(R Z2184 u105 105),Z4190,(R Z5865 u120 120),(R Z2184 u105 105)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2354,Z4562,Z7070⟩,⟨(R u111 (R u79 Z747 79) 111),(R u117 Z2745 117),Z5192,(R u111 (R u79 Z747 79) 111)⟩,⟨(R (R Z1390 u89 89) u123 123),(R u57 (R u53 Z3116 53) 57),(R Z5568 u120 120),(R (R Z1390 u89 89) u123 123)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z3735,Z5780,(R u64 (R u32 Z1616 32) 64)⟩⟩,⟨⟨(R u68 Z167 68),(R u111 (R u79 Z2434 79) 111),Z4686,Z7423⟩,⟨(R u68 Z1008 68),(R u117 Z2789 117),Z5284,(R u68 Z1008 68)⟩,⟨Z1472,(R u64 (R u32 Z3274 32) 64),Z5669,Z1472⟩,⟨(R u117 Z1900 117),Z3806,Z5815,(R u117 Z1900 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z2582 u58 58),(R Z4782 u78 78),Z7656⟩,⟨Z1113,(R u64 Z2876 64),Z5372,Z1113⟩,⟨(R u32 Z1513 32),Z3357,Z5716,(R u32 Z1513 32)⟩,⟨Z2040,Z3884,(R Z5847 u120 120),Z2040⟩⟩,⟨⟨Z609,Z2716,(R Z4902 u78 78),Z609⟩,⟨(R u32 Z1197 32),(R u122 (R u121 Z2981 121) 122),Z5416,(R u32 Z1197 32)⟩,⟨(R u32 Z1558 32),Z3596,Z5752,(R u32 Z1558 32)⟩,⟨Z2244,(R Z4238 u120 120),(R Z5870 u120 120),Z2244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z2358,(R Z4634 u120 120),Z7108⟩,⟨Z882,(R u53 Z2755 53),Z5207,Z882⟩,⟨(R u32 Z1395 32),(R Z3183 u58 58),Z5580,(R u32 Z1395 32)⟩,⟨Z1712,Z3741,Z5787,Z1712⟩⟩,⟨⟨(R u68 Z171 68),(R u111 (R u79 Z2443 79) 111),(R Z4712 u120 120),Z7457⟩,⟨(R u53 Z1032 53),(R u53 Z2810 53),Z5296,(R u53 Z1032 53)⟩,⟨(R (R Z1498 u89 89) u125 125),(R u64 (R u32 Z3279 32) 64),Z5684,(R (R Z1498 u89 89) u125 125)⟩,⟨Z1948,Z3833,Z5821,Z1948⟩⟩,⟨⟨(R u65 Z418 65),Z2639,(R Z4861 u78 78),Z7683⟩,⟨Z1128,(R u57 Z2926 57),Z5387,Z1128⟩,⟨Z1517,Z3530,Z5724,Z1517⟩,⟨Z2136,(R Z3984 u78 78),Z5851,Z2136⟩⟩,⟨⟨Z657,(R u53 Z2723 53),Z5147,Z657⟩,⟨(R (R Z1232 u96 96) u120 120),(R u57 Z3003 57),Z5491,(R (R Z1232 u96 96) u120 120)⟩,⟨Z1571,Z3674,Z5761,Z1571⟩,⟨Z2294,Z4254,Z6497,Z2294⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z2366,(R Z4658 u120 120),Z7118⟩,⟨Z954,(R u53 Z2759 53),Z5260,Z954⟩,⟨(R Z1441 u96 96),(R Z3237 u47 47),Z5585,(R Z1441 u96 96)⟩,⟨Z1776,Z3780,Z5795,Z1776⟩⟩,⟨⟨(R u65 Z206 65),(R u64 Z2466 64),(R Z4719 u120 120),Z7510⟩,⟨(R u117 Z1058 117),(R u53 Z2820 53),(R Z5309 u120 120),(R u117 Z1058 117)⟩,⟨(R u32 Z1503 32),(R u64 (R u32 Z3283 32) 64),Z5701,(R u32 Z1503 32)⟩,⟨Z1984,Z3840,(R Z5834 u120 120),Z1984⟩⟩,⟨⟨(R Z492 u78 78),Z2666,(R Z4881 u78 78),(R Z492 u78 78)⟩,⟨Z1151,(R u122 (R u121 Z2973 121) 122),Z5396,Z1151⟩,⟨Z1533,Z3563,(R Z5734 u120 120),Z1533⟩,⟨Z2154,Z4162,Z5861,Z2154⟩⟩,⟨⟨Z667,(R u53 Z2729 53),Z5172,Z667⟩,⟨(R u57 Z1242 57),(R u57 Z3013 57),(R Z5505 u120 120),(R u57 Z1242 57)⟩,⟨(R u79 Z1593 79),Z3683,Z5767,(R u79 Z1593 79)⟩,⟨(R Z2319 u47 47),Z4306,Z6784,(R Z2319 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2351,Z4506,Z6852⟩,⟨(R u79 Z742 79),(R u117 Z2737 117),(R Z5187 u120 120),(R u79 Z742 79)⟩,⟨(R Z1314 u58 58),(R u64 Z3070 64),Z5557,(R Z1314 u58 58)⟩,⟨(R u79 Z1598 79),Z3721,Z5774,(R u79 Z1598 79)⟩⟩,⟨⟨(R u68 Z164 68),(R u111 Z2430 111),Z4670,Z7139⟩,⟨(R u4 Z980 4),(R u117 Z2785 117),Z5276,(R u4 Z980 4)⟩,⟨Z1469,(R u64 Z3269 64),Z5662,Z1469⟩,⟨(R u53 Z1874 53),Z3792,(R Z5811 u120 120),(R u53 Z1874 53)⟩⟩,⟨⟨Z281,(R u57 (R u53 Z2518 53) 57),Z4732,Z7635⟩,⟨Z1098,(R u117 Z2846 117),Z5362,Z1098⟩,⟨Z1510,Z3339,Z5709,Z1510⟩,⟨Z2033,Z3878,(R Z5843 u120 120),Z2033⟩⟩,⟨⟨(R u68 Z583 68),Z2677,(R (R Z4898 u78 78) u120 120),(R u68 Z583 68)⟩,⟨(R u32 Z1184 32),(R u122 (R u121 Z2978 121) 122),(R Z5412 u120 120),(R u32 Z1184 32)⟩,⟨(R u32 Z1554 32),Z3593,(R Z5748 u120 120),(R u32 Z1554 32)⟩,⟨(R Z2210 u47 47),Z4206,Z5867,(R Z2210 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z2355,(R Z4574 u120 120),Z7073⟩,⟨(R u32 Z774 32),(R u117 Z2751 117),Z5199,(R u32 Z774 32)⟩,⟨(R (R Z1391 u89 89) u123 123),(R u57 (R u53 Z3122 53) 57),Z5569,(R (R Z1391 u89 89) u123 123)⟩,⟨(R u32 Z1617 32),Z3737,(R Z5783 u120 120),(R u32 Z1617 32)⟩⟩,⟨⟨(R u68 Z168 68),(R u111 Z2435 111),(R Z4694 u120 120),Z7424⟩,⟨(R u68 Z1013 68),Z2806,Z5291,(R u68 Z1013 68)⟩,⟨Z1473,(R u64 Z3275 64),Z5671,Z1473⟩,⟨(R u117 Z1903 117),Z3808,Z5816,(R u117 Z1903 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z2585 u58 58),(R Z4783 u78 78),Z7658⟩,⟨Z1123,(R u57 Z2920 57),Z5374,Z1123⟩,⟨(R u32 Z1514 32),Z3385,Z5717,(R u32 Z1514 32)⟩,⟨(R u57 Z2086 57),Z3885,(R Z5848 u120 120),(R u57 Z2086 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z2717 u120 120),(R Z4903 u78 78),(R u79 Z637 79)⟩,⟨(R Z1229 u96 96),(R u122 (R u121 Z2982 121) 122),Z5417,(R Z1229 u96 96)⟩,⟨(R u32 Z1560 32),Z3620,Z5753,(R u32 Z1560 32)⟩,⟨Z2245,Z4242,(R Z5871 u120 120),Z2245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z2360,Z4638,Z7109⟩,⟨Z911,(R u53 Z2756 53),Z5257,Z911⟩,⟨(R u32 Z1401 32),(R u122 Z3203 122),(R Z5581 u120 120),(R u32 Z1401 32)⟩,⟨Z1729,Z3756,Z5788,Z1729⟩⟩,⟨⟨(R u68 Z174 68),(R u111 (R u79 Z2446 79) 111),(R Z4714 u120 120),Z7501⟩,⟨(R u53 Z1038 53),(R u53 Z2817 53),Z5302,(R u53 Z1038 53)⟩,⟨(R (R Z1499 u89 89) u125 125),(R u64 (R u32 Z3280 32) 64),Z5686,(R (R Z1499 u89 89) u125 125)⟩,⟨Z1949,Z3835,Z5827,Z1949⟩⟩,⟨⟨Z459,(R (R Z2660 u113 113) u123 123),(R Z4865 u78 78),Z7707⟩,⟨Z1129,(R u57 Z2927 57),Z5389,Z1129⟩,⟨Z1519,Z3531,(R Z5728 u120 120),Z1519⟩,⟨Z2147,(R (R Z4034 u78 78) u120 120),Z5852,Z2147⟩⟩,⟨⟨Z661,(R u53 Z2724 53),Z5156,Z661⟩,⟨(R (R Z1233 u96 96) u120 120),(R u57 Z3010 57),Z5492,(R (R Z1233 u96 96) u120 120)⟩,⟨Z1590,Z3675,Z5762,Z1590⟩,⟨Z2295,Z4286,Z6739,Z2295⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z2367,Z4662,Z7120⟩,⟨Z956,(R u53 Z2760 53),(R Z5264 u120 120),Z956⟩,⟨(R Z1442 u96 96),(R (R (R Z3259 u123 123) u125 125) u128 128),Z5586,(R Z1442 u96 96)⟩,⟨Z1782,Z3782,(R Z5798 u120 120),Z1782⟩⟩,⟨⟨Z228,(R u64 Z2468 64),Z4722,Z7512⟩,⟨(R u117 Z1062 117),(R u53 Z2821 53),Z5311,(R u117 Z1062 117)⟩,⟨(R u32 Z1504 32),(R u64 (R u32 Z3284 32) 64),(R Z5702 u120 120),(R u32 Z1504 32)⟩,⟨(R Z1998 u47 47),Z3854,Z5836,(R Z1998 u47 47)⟩⟩,⟨⟨Z493,Z2667,(R Z4882 u78 78),Z493⟩,⟨Z1176,(R u122 (R u121 Z2974 121) 122),(R Z5399 u120 120),Z1176⟩,⟨Z1535,Z3566,Z5735,Z1535⟩,⟨(R Z2157 u58 58),(R Z4174 u120 120),Z5862,(R Z2157 u58 58)⟩⟩,⟨⟨Z670,(R u53 Z2731 53),(R Z5174 u120 120),Z670⟩,⟨(R u57 Z1248 57),(R u57 Z3015 57),Z5507,(R u57 Z1248 57)⟩,⟨Z1594,Z3684,(R Z5770 u120 120),Z1594⟩,⟨Z2320,Z4358,Z6819,Z2320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2352,(R Z4538 u120 120),Z6892⟩,⟨(R u111 (R u79 Z744 79) 111),(R u117 Z2741 117),(R Z5189 u120 120),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1363,(R (R Z3103 u123 123) u128 128),Z5564,Z1363⟩,⟨(R u79 Z1599 79),Z3722,Z5776,(R u79 Z1599 79)⟩⟩,⟨⟨(R u68 Z165 68),(R u111 (R u79 Z2431 79) 111),(R Z4678 u120 120),Z7141⟩,⟨(R u68 Z1002 68),(R u117 Z2787 117),Z5277,(R u68 Z1002 68)⟩,⟨Z1470,(R u64 (R u32 Z3271 32) 64),Z5663,Z1470⟩,⟨(R u53 Z1879 53),Z3799,(R Z5812 u120 120),(R u53 Z1879 53)⟩⟩,⟨⟨(R Z302 u15 15),Z2576,(R Z4777 u78 78),Z7639⟩,⟨Z1100,(R u117 Z2847 117),Z5364,Z1100⟩,⟨(R u32 Z1511 32),Z3341,Z5711,(R u32 Z1511 32)⟩,⟨Z2036,Z3881,Z5844,Z2036⟩⟩,⟨⟨(R u68 Z586 68),Z2692,(R (R Z4899 u78 78) u120 120),(R u68 Z586 68)⟩,⟨Z1186,(R u122 (R u121 Z2979 121) 122),(R Z5413 u120 120),Z1186⟩,⟨(R u32 Z1555 32),Z3594,(R Z5749 u120 120),(R u32 Z1555 32)⟩,⟨(R Z2215 u47 47),Z4214,Z5868,(R Z2215 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z2356,Z4578,Z7091⟩,⟨(R (R Z810 u78 78) u96 96),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z5200,(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u57 (R u53 Z3123 53) 57),Z5570,(R (R Z1393 u89 89) u123 123)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z3738,(R Z5784 u120 120),(R u64 (R u32 Z1626 32) 64)⟩⟩,⟨⟨(R u68 Z169 68),(R u111 (R u79 Z2436 79) 111),Z4702,Z7425⟩,⟨(R u68 Z1015 68),(R u53 Z2808 53),(R Z5294 u120 120),(R u68 Z1015 68)⟩,⟨(R (R Z1495 u89 89) u125 125),(R u64 Z3276 64),Z5679,(R (R Z1495 u89 89) u125 125)⟩,⟨(R u117 Z1907 117),Z3809,(R Z5819 u120 120),(R u117 Z1907 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z2609 u113 113),(R Z4825 u78 78),Z7663⟩,⟨Z1124,(R u57 Z2921 57),Z5379,Z1124⟩,⟨(R u32 Z1515 32),Z3458,(R Z5721 u120 120),(R u32 Z1515 32)⟩,⟨(R u57 Z2089 57),Z3886,(R Z5849 u120 120),(R u57 Z2089 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z2718 u120 120),Z5087,(R u79 Z639 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u57 Z3000 57),Z5453,(R (R Z1230 u96 96) u120 120)⟩,⟨(R u32 Z1562 32),Z3635,Z5758,(R u32 Z1562 32)⟩,⟨Z2254,Z4246,Z5872,Z2254⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z2361,Z4650,Z7114⟩,⟨Z917,(R u53 Z2757 53),Z5258,Z917⟩,⟨(R u32 Z1407 32),(R (R Z3208 u125 125) u128 128),(R Z5582 u120 120),(R u32 Z1407 32)⟩,⟨Z1736,Z3763,(R Z5792 u120 120),Z1736⟩⟩,⟨⟨(R u1 Z176 1),(R u111 (R u79 Z2447 79) 111),(R Z4717 u120 120),Z7502⟩,⟨(R u53 Z1043 53),(R u53 Z2818 53),(R Z5307 u120 120),(R u53 Z1043 53)⟩,⟨Z1500,(R u64 Z3281 64),Z5690,Z1500⟩,⟨Z1973,Z3837,(R Z5832 u120 120),Z1973⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z2661 u113 113) u123 123),(R Z4866 u78 78),Z7708⟩,⟨Z1141,(R u57 Z2928 57),(R Z5393 u120 120),Z1141⟩,⟨Z1520,Z3534,Z5729,Z1520⟩,⟨Z2149,(R Z4038 u78 78),(R Z5857 u120 120),Z2149⟩⟩,⟨⟨Z663,(R u53 Z2725 53),Z5164,Z663⟩,⟨(R (R Z1234 u96 96) u120 120),(R u57 Z3011 57),(R Z5503 u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u79 Z1591 79),Z3677,Z5765,(R u79 Z1591 79)⟩,⟨(R Z2316 u47 47),(R Z4298 u120 120),Z6744,(R Z2316 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z2386,Z4664,Z7123⟩,⟨Z961,(R u53 Z2761 53),Z5267,Z961⟩,⟨(R Z1443 u96 96),(R u64 Z3265 64),Z5653,(R Z1443 u96 96)⟩,⟨Z1813,Z3786,Z5799,Z1813⟩⟩,⟨⟨Z248,(R u64 Z2471 64),Z4726,Z7576⟩,⟨(R u117 Z1064 117),(R u53 Z2822 53),Z5312,(R u117 Z1064 117)⟩,⟨Z1506,Z3331,(R Z5704 u120 120),Z1506⟩,⟨(R Z2001 u47 47),Z3861,Z5837,(R Z2001 u47 47)⟩⟩,⟨⟨(R u79 Z538 79),Z2668,(R (R Z4885 u78 78) u120 120),(R u79 Z538 79)⟩,⟨Z1179,(R u122 (R u121 Z2975 121) 122),Z5400,Z1179⟩,⟨(R (R Z1549 u78 78) u96 96),Z3579,Z5736,(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2159 u58 58),Z4178,(R Z5863 u120 120),(R Z2159 u58 58)⟩⟩,⟨⟨Z675,(R u53 Z2732 53),Z5175,Z675⟩,⟨Z1288,Z3052,Z5508,Z1288⟩,⟨(R u79 Z1595 79),Z3710,Z5771,(R u79 Z1595 79)⟩,⟨(R Z2321 u47 47),(R Z4406 u120 120),Z6820,(R Z2321 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2353,(R Z4540 u120 120),Z6980⟩,⟨(R u111 (R u79 Z746 79) 111),(R u117 Z2744 117),Z5191,(R u111 (R u79 Z746 79) 111)⟩,⟨(R (R Z1389 u89 89) u123 123),(R u57 (R u53 Z3110 53) 57),Z5567,(R (R Z1389 u89 89) u123 123)⟩,⟨(R u32 Z1612 32),Z3733,Z5778,(R u32 Z1612 32)⟩⟩,⟨⟨(R u68 Z166 68),(R u111 Z2433 111),Z4682,Z7150⟩,⟨(R u68 Z1006 68),(R u117 Z2788 117),Z5282,(R u68 Z1006 68)⟩,⟨Z1471,(R u64 (R u32 Z3273 32) 64),Z5664,Z1471⟩,⟨(R u53 Z1885 53),Z3801,(R Z5813 u120 120),(R u53 Z1885 53)⟩⟩,⟨⟨Z330,(R Z2581 u58 58),(R Z4781 u78 78),Z7641⟩,⟨Z1101,Z2871,Z5365,Z1101⟩,⟨(R u32 Z1512 32),Z3353,(R Z5713 u120 120),(R u32 Z1512 32)⟩,⟨Z2038,Z3882,Z5845,Z2038⟩⟩,⟨⟨Z599,Z2694,(R (R Z4900 u78 78) u120 120),Z599⟩,⟨(R u32 Z1191 32),(R u122 (R u121 Z2980 121) 122),(R Z5414 u120 120),(R u32 Z1191 32)⟩,⟨(R u32 Z1557 32),Z3595,Z5751,(R u32 Z1557 32)⟩,⟨Z2242,Z4222,(R Z5869 u120 120),Z2242⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z2357,(R Z4606 u120 120),Z7107⟩,⟨(R (R Z859 u89 89) u113 113),(R u53 Z2754 53),Z5205,(R (R Z859 u89 89) u113 113)⟩,⟨Z1394,Z3158,(R Z5577 u120 120),Z1394⟩,⟨(R u65 Z1698 65),Z3739,(R Z5785 u120 120),(R u65 Z1698 65)⟩⟩,⟨⟨(R u68 Z170 68),(R u111 (R u79 Z2437 79) 111),(R Z4710 u120 120),Z7442⟩,⟨(R u53 Z1027 53),(R u53 Z2809 53),Z5295,(R u53 Z1027 53)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u64 (R u32 Z3277 32) 64),(R Z5683 u120 120),(R (R Z1496 u89 89) u125 125)⟩,⟨Z1945,Z3830,Z5820,Z1945⟩⟩,⟨⟨(R u68 Z379 68),Z2634,(R Z4860 u78 78),Z7665⟩,⟨Z1125,(R u57 Z2922 57),Z5381,Z1125⟩,⟨(R u32 Z1516 32),Z3527,Z5722,(R u32 Z1516 32)⟩,⟨(R u57 Z2095 57),(R Z3982 u78 78),Z5850,(R u57 Z2095 57)⟩⟩,⟨⟨(R u79 Z641 79),(R u53 Z2722 53),Z5137,(R u79 Z641 79)⟩,⟨(R Z1231 u120 120),(R u57 Z3002 57),(R Z5490 u120 120),(R Z1231 u120 120)⟩,⟨Z1568,Z3671,Z5760,Z1568⟩,⟨Z2280,Z4250,Z6453,Z2280⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z2364,Z4652,Z7116⟩,⟨Z935,(R u53 Z2758 53),Z5259,Z935⟩,⟨Z1424,Z3211,(R Z5583 u120 120),Z1424⟩,⟨Z1765,Z3778,Z5793,Z1765⟩⟩,⟨⟨(R u1 Z187 1),Z2454,(R Z4718 u120 120),Z7508⟩,⟨(R u117 Z1053 117),(R u53 Z2819 53),(R Z5308 u120 120),(R u117 Z1053 117)⟩,⟨(R u32 Z1501 32),(R u64 (R u32 Z3282 32) 64),Z5697,(R u32 Z1501 32)⟩,⟨Z1975,Z3839,(R Z5833 u120 120),Z1975⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z2665 u113 113) u123 123),(R Z4876 u78 78),Z7723⟩,⟨Z1146,(R (R u57 Z2929 57) u58 58),Z5394,Z1146⟩,⟨Z1531,Z3543,Z5731,Z1531⟩,⟨Z2151,Z4122,(R Z5859 u120 120),Z2151⟩⟩,⟨⟨Z665,(R u53 Z2728 53),Z5171,Z665⟩,⟨(R u57 Z1239 57),(R u57 Z3012 57),(R Z5504 u120 120),(R u57 Z1239 57)⟩,⟨Z1592,Z3682,Z5766,Z1592⟩,⟨(R Z2318 u47 47),Z4302,Z6782,(R Z2318 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z2388,Z4665,Z7124⟩,⟨Z964,(R u53 Z2762 53),Z5268,Z964⟩,⟨(R Z1446 u96 96),(R u64 Z3267 64),Z5654,(R Z1446 u96 96)⟩,⟨(R u4 Z1822 4),Z3789,Z5800,(R u4 Z1822 4)⟩⟩,⟨⟨(R Z275 u78 78),(R u111 Z2482 111),Z4729,Z7633⟩,⟨(R u117 Z1067 117),(R u117 Z2843 117),Z5326,(R u117 Z1067 117)⟩,⟨Z1507,Z3333,Z5707,Z1507⟩,⟨(R Z2003 u47 47),Z3873,(R Z5839 u120 120),(R Z2003 u47 47)⟩⟩,⟨⟨Z543,Z2671,(R Z4886 u78 78),Z543⟩,⟨Z1180,(R u122 (R u121 Z2976 121) 122),Z5401,Z1180⟩,⟨(R (R Z1552 u78 78) u96 96),Z3589,Z5742,(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2161 u58 58),Z4182,(R Z5864 u120 120),(R Z2161 u58 58)⟩⟩,⟨⟨Z677,(R u53 Z2735 53),(R Z5179 u120 120),Z677⟩,⟨Z1302,Z3062,Z5540,Z1302⟩,⟨(R u79 Z1596 79),Z3712,Z5772,(R u79 Z1596 79)⟩,⟨Z2348,(R Z4498 u120 120),Z6821,Z2348⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11612 ok11612)
