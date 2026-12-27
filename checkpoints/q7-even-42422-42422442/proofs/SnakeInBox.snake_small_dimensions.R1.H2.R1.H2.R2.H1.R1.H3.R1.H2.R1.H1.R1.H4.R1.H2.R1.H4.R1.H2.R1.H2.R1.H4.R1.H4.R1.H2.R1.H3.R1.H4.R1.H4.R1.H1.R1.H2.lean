import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s14609 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117015860944044096) (lf 57349) (lf 57349)) (lf 136901614297257) (lf 62129722466349) (lf 10603675678)) (node (node (lf 3422724115) (lf 1004407181917274154) (lf 3422724115) (lf 3422724115)) (lf 128107132035209) (lf 113643749955257345633878072) (lf 13422362688)) (node (node (lf 8486285992611741450374) (lf 8560036937906308562980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 103367511432038938879508502) (lf 3162411) (lf 927825091356999704)) (node (lf 131403519221927) (lf 1153045214564909264) (lf 3449251) (lf 783718702595293224))) (node (node (node (lf 1613957) (lf 1080980467258097748) (lf 1613957) (lf 1613957)) (lf 69823350956079) (lf 1080995317913600174) (lf 113260972589096)) (node (node (lf 1677893641) (lf 1153044111965552688) (lf 1677893641) (lf 1677893641)) (lf 14027432139) (lf 115457138711704186634747998) (lf 123158993305676)) (node (node (lf 57727649128485) (lf 8707908134668730171440) (lf 57727649128485) (lf 57727649128485)) (lf 6510288981) (lf 3350935) (lf 8265069170114444247064)) (node (lf 62125695672361) (lf 8929278100447367282850) (lf 3473791) (lf 123153758814252))) (node (node (node (lf 9740205152083657170950) (lf 950352989393338382) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8657575999) (lf 141303419314353) (lf 1015852)) (node (node (lf 122058542669974) (lf 1099008066416705644) (lf 122058542669974) (lf 122058542669974)) (lf 44535523156041) (lf 70926889590849) (lf 131956428636256)) (node (lf 128104984289445) (lf 15101272217) (lf 3408207) (lf 819741997492781086)) (node (lf 2007219) (lf 7047274535) (lf 16107462768) (lf 100064014319670))) (node (node (node (lf 1663115) (lf 1004403882979688484) (lf 1663115) (lf 1663115)) (lf 8412670170696942895236) (lf 16712114405) (lf 116560447045686)) (node (node (lf 1351717) (lf 6789194527430081380360) (lf 1351717) (lf 1351717)) (lf 696403) (lf 3293449) (lf 711652312464211992)) (node (lf 26941055131685) (lf 6510321749) (lf 3490145) (lf 900806795214782494)) (node (lf 1515577) (lf 136905372803241) (lf 95667712540696) (lf 1008922871206674490)))) (node (node (node (node (lf 1138823) (lf 131949717749824) (lf 1138823) (lf 1138823)) (lf 16711622809) (lf 131957302001868) (lf 113260301500446)) (node (node (lf 2080579607) (lf 1062965521945559082) (lf 2080579607) (lf 2080579607)) (lf 1663051) (lf 9187586568371679461560) (lf 15033172032)) (node (node (lf 26940786663461) (lf 8707655926492527198244) (lf 26940786663461) (lf 26940786663461)) (lf 2023641) (lf 3457327) (lf 918817891968090136)) (node (lf 105015105904783) (lf 843877) (lf 3219847) (lf 9150539916047970631720))) (node (node (node (lf 2617368583) (lf 9150666047623862812768) (lf 2617368583) (lf 2617368583)) (lf 69823216705591) (lf 111225898279995991998988336) (lf 11275305000)) (node (node (lf 101165338640520) (lf 1004407182856798264) (lf 101165338640520) (lf 101165338640520)) (lf 61028331806735) (lf 2105473) (lf 13691240524)) (node (node (lf 31339370061833) (lf 8707746012778725933118) (lf 31339370061833) (lf 31339370061833)) (lf 6510288969) (lf 3473729) (lf 954846692342661144)) (node (lf 132503030849705) (lf 7315693605) (lf 13087473688) (lf 1008901980485533742))) (node (node (node (lf 92919001325701) (lf 1153044109683851278) (lf 92919001325701) (lf 92919001325701)) (lf 11806492703664705568816) (lf 9445818464107209818288) (lf 113261375242286)) (node (node (lf 6509813785) (lf 765686706262409224) (lf 6509813785) (lf 6509813785)) (lf 62128917192783) (lf 70926621089889) (lf 136355548954736)) (node (lf 128104984289417) (lf 761939) (lf 3473749) (lf 819742002056183838)) (node (lf 2007205) (lf 15503777959) (lf 1335420) (lf 8265069186607118663734))) (node (node (node (lf 1679493) (lf 1004399485067329574) (lf 1679493) (lf 1679493)) (lf 6912811079) (lf 8523817079) (lf 12214829110)) (node (node (lf 10773348923200854310916) (lf 8707691939896383438856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1728659) (lf 3359007) (lf 900803493190008856)) (node (lf 1351139265060642858) (lf 8389369941) (lf 3211625) (lf 8855392005370522796062)) (node (lf 31339772715033) (lf 7315742763) (lf 109961363914776) (lf 131949851967546)))) (node (node (node (node (lf 1409359877) (lf 8456732736) (lf 1409359877) (lf 1409359877)) (lf 11585104751532957843482) (lf 62129856700463) (lf 136350046027806)) (node (node (lf 10671562903) (lf 1153044111562899498) (lf 10671562903) (lf 10671562903)) (lf 13893197963) (lf 8523833403) (lf 1032256)) (node (node (lf 31339370061863) (lf 7010555475006696325162) (lf 31339370061863) (lf 31339370061863)) (lf 1728663) (lf 3359031) (lf 83571205734424)) (node (lf 8781505959783715651750) (lf 106994141370981130044981282) (lf 3441021) (lf 1008901980485435436))) (node (node (node (lf 11208302727) (lf 1117015861346893920) (lf 11208302727) (lf 11208302727)) (lf 69823216672815) (lf 132507192074417) (lf 524332)) (node (node (lf 972878684850667656) (lf 1004410481794383934) (lf 972878684850667656) (lf 972878684850667656)) (lf 100949364644900102929465358) (lf 70927023841345) (lf 136353267253326)) (node (lf 92919941079177) (lf 5973286937) (lf 3195205) (lf 1080947481775046680)) (node (lf 16107577512) (lf 15638241477) (lf 1335360) (lf 95665833639982))) (node (node (node (lf 900803497552822404) (lf 122607894986772) (lf 900803497552822404) (lf 900803497552822404)) (lf 1663171) (lf 16846315699) (lf 136351119769646)) (node (node (lf 303139) (lf 8560027915313891016712) (lf 303139) (lf 303139)) (lf 132505178595533) (lf 17249009904) (lf 16644030584)) (node (lf 8560118005452542083208) (lf 1007643) (lf 3490135) (lf 1008893184392511518)) (node (lf 34638441930791) (lf 62129453998121) (lf 1008913529116033048) (lf 109955995140154))) (node (node (node (lf 96217938911371) (lf 1062972118746890278) (lf 96217938911371) (lf 96217938911371)) (lf 44535120437257) (lf 16712130743) (lf 13690830906)) (node (node (lf 88858040197222780681601030) (lf 792726996127137812) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 102762974726248130400632852) (lf 3195173) (lf 7527055291976643887128)) (node (lf 34637770711055) (lf 1040479) (lf 3375473) (lf 9150593953745941037086)) (node (lf 66524816023593) (lf 15906726059) (lf 123155503644696) (lf 1008918473160097856)))) (node (node (node (node (lf 1122437) (lf 9150539935839179931724) (lf 1122437) (lf 1122437)) (lf 35738356244511) (lf 132507192090799) (lf 100066832859176)) (node (node (lf 12282159251) (lf 1004417077924724784) (lf 12282159251) (lf 12282159251)) (lf 100344827939109294114947140) (lf 14020102025499227619436) (lf 136352864600136)) (node (node (lf 57728185999399) (lf 9445588743135569625130) (lf 57728185999399) (lf 57728185999399)) (lf 1630359) (lf 3277113) (lf 8855355973274968883224)) (node (lf 62125695688749) (lf 1892515) (lf 3359103) (lf 1008922871206674476))) (node (node (node (lf 1122313) (lf 136347898577016) (lf 1122313) (lf 1122313)) (lf 12819284142) (lf 132507057856689) (lf 14227767340)) (node (node (lf 4228112399) (lf 1071979319612260414) (lf 4228112399) (lf 4228112399)) (lf 8781650092566125297862) (lf 70927023743041) (lf 131955623329876)) (node (lf 128104984289447) (lf 16711885013) (lf 3391821) (lf 819741997224263710)) (node (lf 12282388627) (lf 16443547845) (lf 14228414548) (lf 9150593962542034059310))) (node (node (node (lf 2885804043) (lf 1004393987374891044) (lf 2885804043) (lf 2885804043)) (lf 117111747322053) (lf 68727329300565) (lf 12214337590)) (node (node (lf 1351843) (lf 6789167505832317108232) (lf 1351843) (lf 1351843)) (lf 132505178579145) (lf 141303889133792) (lf 711652307900809240)) (node (lf 32438747504683) (lf 1728715) (lf 3318163) (lf 1008893184392560670)) (node (lf 105015642841255) (lf 108807751456828358694338600) (lf 123156242071648) (lf 136347495432250))) (node (node (node (lf 113811198828687) (lf 950357389318963242) (lf 113811198828687) (lf 113811198828687)) (lf 99135754527527676485877768) (lf 113643749955258445950943320) (lf 16107044922)) (node (node (lf 88859811120685952352403462) (lf 1062950674377408532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 134154714497220) (lf 3326245) (lf 9150404799263056248856)) (node (lf 105015240155307) (lf 1826975) (lf 3252619) (lf 1116979577463177246)) (node (lf 11511308769138242289688) (lf 9224444023324234301610) (lf 10201579544) (lf 1008922871206674496))))) (node (node (node (node (node (lf 155655) (lf 123153624596544) (lf 155655) (lf 155655)) (lf 136901614297241) (lf 68726792233005) (lf 10603724830)) (node (node (lf 115460667523219) (lf 950367284923760682) (lf 115460667523219) (lf 115460667523219)) (lf 7969930299079227113608) (lf 141303956185273) (lf 13690830912)) (node (node (lf 8486322021408760414342) (lf 7010528450110397169700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1777875) (lf 3195179) (lf 1008889885857628184)) (node (lf 105015240155279) (lf 123709958062288) (lf 3473785) (lf 819747495050919976))) (node (node (node (lf 13221798021) (lf 1117009264142909524) (lf 13221798021) (lf 13221798021)) (lf 69823350956063) (lf 1080995317645164718) (lf 116559507521576)) (node (node (lf 3825410069) (lf 1004407182454145074) (lf 3825410069) (lf 3825410069)) (lf 14027432133) (lf 115457138711704186634616894) (lf 131955086458956)) (node (node (lf 31338833158153) (lf 9445804919216218685488) (lf 31338833158153) (lf 31338833158153)) (lf 5973385289) (lf 3375425) (lf 8265096191712208519192)) (node (lf 62126769446957) (lf 1876069) (lf 3506559) (lf 136347898544172))) (node (node (node (lf 9740205152083657170948) (lf 1004399483456716814) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 4362543153) (lf 141303419117745) (lf 1032236)) (node (node (lf 122058542669966) (lf 1153051261945249900) (lf 122058542669966) (lf 122058542669966)) (lf 62127843434573) (lf 70926889525345) (lf 136354475212896)) (node (lf 128104447385737) (lf 16711885001) (lf 3457359) (lf 819741997895434270)) (node (lf 16443138213) (lf 7449927719) (lf 16107724912) (lf 1008906378532094006))) (node (node (node (lf 11476787339) (lf 1004407181514620964) (lf 11476787339) (lf 11476787339)) (lf 8412670172895966150788) (lf 16712114389) (lf 123157516910646)) (node (node (lf 10773096719422698307588) (lf 8560081958509419560968) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1745107) (lf 3195157) (lf 756688304577249304)) (node (lf 59926672416811) (lf 6510321741) (lf 3514795) (lf 918821193724297246)) (node (lf 35737953558569) (lf 136904835670185) (lf 100065759117336) (lf 1117015860944044090)))) (node (node (node (node (lf 1335431) (lf 131949851967552) (lf 1335431) (lf 1335431)) (lf 11584834533905444192282) (lf 1957999) (lf 116558836432926)) (node (node (lf 3691192343) (lf 1071972721200316458) (lf 3691192343) (lf 3691192343)) (lf 5302231115) (lf 9445854497302006923448) (lf 16107044928)) (node (node (lf 31338833174565) (lf 8707718976887310499876) (lf 31338833174565) (lf 31338833174565)) (lf 1777815) (lf 3211569) (lf 954846689523925016)) (node (lf 105015105872015) (lf 876645) (lf 3375485) (lf 1008898683830009896))) (node (node (node (lf 4765048839) (lf 1080987064193646688) (lf 4765048839) (lf 4765048839)) (lf 34638576082975) (lf 111225898279995991730552880) (lf 11677319212)) (node (node (lf 118757524684936) (lf 1062972119954849848) (lf 118757524684936) (lf 118757524684936)) (lf 61028197523471) (lf 70927023841401) (lf 116562057658446)) (node (node (lf 57727649128457) (lf 8707908142365311565886) (lf 57727649128457) (lf 57727649128457)) (lf 8120967257) (lf 3506497) (lf 8855446045267516456984)) (node (lf 11879694504) (lf 7852564517) (lf 13087522846) (lf 954858784151830574))) (node (node (node (lf 110511187370117) (lf 116009885581332) (lf 110511187370117) (lf 110511187370117)) (lf 565315) (lf 9445818464106941382832) (lf 116559910174766)) (node (node (lf 6510092319) (lf 1062924286098046984) (lf 6510092319) (lf 6510092319)) (lf 53331750395977) (lf 70926620958785) (lf 16107143280)) (node (lf 6789194545579406164104) (lf 1007709) (lf 3490133) (lf 86865714036766)) (node (lf 134152768077988) (lf 1908841) (lf 1597564) (lf 9150593966940080570422))) (node (node (node (lf 13691338884) (lf 1004403883113906214) (lf 13691338884) (lf 13691338884)) (lf 13893181639) (lf 8121147447) (lf 12214845494)) (node (node (lf 1026913085091496068) (lf 8707718961494147710984) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 64327135043605) (lf 3490079) (lf 918817891967926296)) (node (lf 1433647) (lf 8389369933) (lf 3309929) (lf 954849990743326750)) (node (lf 66524279136297) (lf 16040960235) (lf 112160387203096) (lf 136347898544186)))) (node (node (node (node (lf 2483101701) (lf 9150539933640156676168) (lf 2483101701) (lf 2483101701)) (lf 1564735) (lf 69826438324271) (lf 10604216350)) (node (node (lf 10268893319) (lf 950360688256548912) (lf 10268893319) (lf 10268893319)) (lf 1679437) (lf 16846307562) (lf 116561655005256)) (node (node (lf 26940786663433) (lf 9445525692740786323498) (lf 26940786663433) (lf 26940786663433)) (lf 1827015) (lf 3408183) (lf 83571339952152)) (node (lf 8781505959783715651726) (lf 1925349) (lf 3473789) (lf 1008906378532012076))) (node (node (node (lf 11208351879) (lf 123153759043680) (lf 11208351879) (lf 11208351879)) (lf 69823216672799) (lf 141303419363505) (lf 13422362668)) (node (node (lf 118759605084296) (lf 1004417078864248894) (lf 118759605084296) (lf 118759605084296)) (lf 100949364644900102929432590) (lf 70927023808609) (lf 13825441870)) (node (lf 128104447402149) (lf 8120901657) (lf 3408201) (lf 1080947481909264408)) (node (lf 1466419) (lf 15638241445) (lf 1597504) (lf 95665967857710))) (node (node (node (lf 900812293645844612) (lf 122608297689108) (lf 900812293645844612) (lf 900812293645844612)) (lf 1613893) (lf 2007157) (lf 11677958190)) (node (node (lf 319523) (lf 6494001586253917896712) (lf 319523) (lf 319523)) (lf 123709085573321) (lf 17249009888) (lf 1032316)) (node (lf 8560118009301034123400) (lf 104576584825608356753915930) (lf 3359067) (lf 1080950779504181278)) (node (lf 93696104730989123407855638) (lf 66527500509225) (lf 123151745286179) (lf 116553870213178))) (node (node (node (lf 113810124955787) (lf 1099000915765919782) (lf 113810124955787) (lf 113810124955787)) (lf 57729259970569) (lf 2039929) (lf 13825065018)) (node (node (lf 88859811120685952419553314) (lf 828755793682972692) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 1098997070630109380) (lf 3227941) (lf 8264925054926368129048)) (node (lf 91276186993368266130636814) (lf 778271) (lf 3457393) (lf 1008893186406088734)) (node (lf 66524816023577) (lf 16846282987) (lf 131951596797976) (lf 1080976068271767616)))) (node (node (node (node (lf 11074084997) (lf 1080976069211586636) (lf 11074084997) (lf 11074084997)) (lf 69823350956091) (lf 132507192058031) (lf 11274764328)) (node (node (lf 10671546503) (lf 1044951123838697520) (lf 10671546503) (lf 10671546503)) (lf 12249052440094493458500) (lf 14020102025499227619420) (lf 13422788680)) (node (node (lf 57727112241161) (lf 8707691961886615994416) (lf 57727112241161) (lf 57727112241161)) (lf 2023575) (lf 3359035) (lf 918817895189413912)) (node (lf 35737416622121) (lf 1925315) (lf 3383707) (lf 1080987063388209196))) (node (node (node (lf 40134926082057) (lf 950352988990685192) (lf 40134926082057) (lf 40134926082057)) (lf 12819284126) (lf 141303419347153) (lf 15033172012)) (node (node (lf 86441664369572064459407374) (lf 1099000917376532542) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 8781650092566125297806) (lf 70927023611969) (lf 136353669906516)) (node (lf 128104447402121) (lf 14564368537) (lf 3457357) (lf 954849988058644510)) (node (lf 1089971177395601554) (lf 16443547813) (lf 14228676692) (lf 1008901982499110958))) (node (node (node (lf 5033517067) (lf 950352990869733412) (lf 5033517067) (lf 5033517067)) (lf 125908377247941) (lf 13724936101522781798484) (lf 109963377180726)) (node (node (lf 1368227) (lf 8560054936911655288840) (lf 1368227) (lf 1368227)) (lf 132506252353741) (lf 3252619) (lf 711652308303462424)) (node (lf 90068884478223274941366282) (lf 2056403) (lf 3375457) (lf 1080950779504230430)) (node (lf 9076653869361651925142) (lf 136905372803303) (lf 10939777148) (lf 8322023482))) (node (node (node (lf 783713206178758790) (lf 950360687853895722) (lf 783713206178758790) (lf 783713206178758790)) (lf 128107132035269) (lf 113643749955258445950943288) (lf 16643981370)) (node (node (lf 100617059377319) (lf 1062953972912341012) (lf 100617059377319) (lf 100617059377319)) (lf 729159) (lf 3162407) (lf 819738703521300504)) (node (lf 97318524510351) (lf 1843297) (lf 3375481) (lf 86869875327006)) (node (lf 12416639145) (lf 1941613) (lf 92369580261406) (lf 1117009263874179136))))) (node (node (node (node (node (lf 1106053) (lf 123153758814272) (lf 1106053) (lf 1106053)) (lf 12416524441) (lf 131957302051044) (lf 109961766567966)) (node (node (lf 1243006692703223812) (lf 950373881993625642) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 8560262138234951729288) (lf 9445854497302812360920) (lf 13825065024)) (node (node (lf 8486322024707295297670) (lf 7010555471708161441828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1827033) (lf 3244331) (lf 1080947480969297944)) (node (lf 131404458762415) (lf 140752589668568) (lf 3506553) (lf 819747499614322728))) (node (node (node (lf 1105927) (lf 1117009264277127252) (lf 1105927) (lf 1105927)) (lf 34638576148527) (lf 1974385) (lf 123156577386536)) (node (node (lf 31337759285257) (lf 1153044112099770418) (lf 31337759285257) (lf 31337759285257)) (lf 15906513101) (lf 115457138711704186097745982) (lf 136353133035596)) (node (node (lf 57728185999397) (lf 8707718987882426777656) (lf 57728185999397) (lf 57728185999397)) (lf 8120901717) (lf 3408193) (lf 8855392002071987912728)) (node (lf 62126769446953) (lf 7852597349) (lf 3539327) (lf 8456732716))) (node (node (node (lf 92919001325703) (lf 1004407180038225934) (lf 92919001325703) (lf 92919001325703)) (lf 8657575993) (lf 9445818464107210014928) (lf 11677466670)) (node (node (lf 999903581552427150) (lf 1153052361456877678) (lf 999903581552427150) (lf 999903581552427150)) (lf 53331750412361) (lf 70926889525313) (lf 15033401440)) (node (lf 101716705222793) (lf 14564270233) (lf 3391829) (lf 8264961087021922041886)) (node (lf 1515685) (lf 15638257831) (lf 16643981347) (lf 1116992771199598646))) (node (node (node (lf 13624500363) (lf 1153044111160246308) (lf 13624500363) (lf 13624500363)) (lf 1630279) (lf 16443547861) (lf 131953610063926)) (node (node (lf 10773348923201055662114) (lf 8707655911099364409352) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1728707) (lf 3277077) (lf 7822176175558769311768)) (node (lf 59926403964965) (lf 8389402717) (lf 3195235) (lf 927828392979054622)) (node (lf 35737953558553) (lf 9150666052579048063176) (lf 10201022488) (lf 123153758814266)))) (node (node (node (node (lf 1597575) (lf 136347764326464) (lf 1597575) (lf 1597575)) (lf 11585104751532957909034) (lf 69826572574799) (lf 123155906297886)) (node (node (lf 3691241495) (lf 1098994318964588586) (lf 3691241495) (lf 3691241495)) (lf 99740291179273090748661770) (lf 8523849851) (lf 16643981376)) (node (node (lf 22542605918217) (lf 8560081975002093977638) (lf 22542605918217) (lf 22542605918217)) (lf 1728711) (lf 3162419) (lf 1008889885857677336)) (node (lf 131404458746023) (lf 876647) (lf 3391869) (lf 1008898683964227624))) (node (node (node (lf 9597689991) (lf 1080987064327864416) (lf 9597689991) (lf 9597689991)) (lf 69823216705583) (lf 111225898279994892218925104) (lf 12214255660)) (node (node (lf 118759605084310) (lf 1099000916973879352) (lf 118759605084310) (lf 118759605084310)) (lf 100949364644900102929465414) (lf 70927023841393) (lf 123159127523406)) (node (lf 57728185999369) (lf 6510288921) (lf 3522881) (lf 9150593950447406153752)) (node (lf 131953275027624) (lf 6778560549) (lf 1597484) (lf 1008901980485582894))) (node (node (node (lf 110512261243017) (lf 122606955347988) (lf 110512261243017) (lf 110512261243017)) (lf 614467) (lf 7852679219) (lf 123156980039726)) (node (node (lf 6510092313) (lf 6125057697579801018376) (lf 6510092313) (lf 6510092313)) (lf 62128917192777) (lf 70926084087873) (lf 16107159664)) (node (lf 8560118009301034123428) (lf 680011) (lf 3359063) (lf 900806791725006878)) (node (lf 1499191) (lf 66528037642313) (lf 89620398735384) (lf 1008906380545622070))) (node (node (node (lf 1171471) (lf 1004407181648838694) (lf 1171471) (lf 1171471)) (lf 1646665) (lf 8523800631) (lf 524346)) (node (node (lf 1368103) (lf 8707745983091911983112) (lf 1368103) (lf 1368103)) (lf 102762974726248130400632900) (lf 3244321) (lf 1008889885857513496)) (node (lf 26941189316623) (lf 794719) (lf 3342697) (lf 954849990877544478)) (node (lf 66524279136281) (lf 16846266603) (lf 113259898847256) (lf 918844280247222336)))) (node (node (node (node (lf 2483200005) (lf 1117002667207360584) (lf 2483200005) (lf 2483200005)) (lf 35738356244535) (lf 69826438291503) (lf 10604232734)) (node (node (lf 12282175639) (lf 1004403883784994864) (lf 12282175639) (lf 12282175639)) (lf 44535388921925) (lf 70926889558125) (lf 123158724870216)) (node (node (lf 57727649128487) (lf 8560118005998136262698) (lf 57727649128487) (lf 57727649128487)) (lf 2023647) (lf 3424567) (lf 7822320290746845429784)) (node (lf 1450033) (lf 1876131) (lf 3506557) (lf 131948912001068))) (node (node (node (lf 13356032135) (lf 1117024657439916144) (lf 13356032135) (lf 13356032135)) (lf 69823216607263) (lf 141303419347177) (lf 13690830892)) (node (node (lf 3959676955) (lf 1044957721847988286) (lf 3959676955) (lf 3959676955)) (lf 100949364644899552838074382) (lf 70927023808577) (lf 13825458254)) (node (lf 101716705222823) (lf 15101272277) (lf 3424585) (lf 1116976278928293912)) (node (lf 11289920815357227327522) (lf 16443613413) (lf 13423108168) (lf 8265096203806836424750))) (node (node (node (lf 900812294652502150) (lf 129757338238996) (lf 900812294652502150) (lf 900812294652502150)) (lf 46734412161093) (lf 68727329415253) (lf 11677974574)) (node (node (lf 352291) (lf 8560036922513145774088) (lf 352291) (lf 352291)) (lf 132506252353743) (lf 17248944352) (lf 711652306961285144)) (node (lf 8560118009301034107016) (lf 1827019) (lf 3391835) (lf 1116979577060016158)) (node (lf 93696104730989123407757334) (lf 108807751488355205487820840) (lf 123156241842240) (lf 123151745286202))) (node (node (node (lf 96217938911367) (lf 1153044111294464038) (lf 96217938911367) (lf 96217938911367)) (lf 57729796874249) (lf 66528306077753) (lf 14227767354)) (node (node (lf 88859811084653856798556166) (lf 1153014971685486612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 118761551708356) (lf 3260709) (lf 7527091320773662916632)) (node (lf 91277957943850287122169870) (lf 1843423) (lf 3482023) (lf 9150666011339979096094)) (node (lf 11511056563710617518104) (lf 16846250155) (lf 136349643374616) (lf 112158508154944)))) (node (node (node (node (lf 13221568645) (lf 113258154393678) (lf 13221568645) (lf 13221568645)) (lf 35738356211743) (lf 132507191861423) (lf 11274813480)) (node (node (lf 12282224791) (lf 1071979318672736304) (lf 12282224791) (lf 12282224791)) (lf 12249124504285802504266) (lf 14020102025499227553884) (lf 13422805064)) (node (node (lf 31339370061861) (lf 8707718983484380266544) (lf 31339370061861) (lf 31339370061861)) (lf 9076798002143725928598) (lf 3391803) (lf 918817895323631640)) (node (lf 62126769446959) (lf 1925283) (lf 3408255) (lf 1117015860944044076))) (node (node (node (lf 9740061028098481635332) (lf 1004407179635572744) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12819218590) (lf 141303419347121) (lf 16107044908)) (node (node (lf 105014031999119) (lf 1153044112905076798) (lf 105014031999119) (lf 105014031999119)) (lf 8781650092016033906830) (lf 70926889590897) (lf 14228095060)) (node (lf 101716705222821) (lf 15101272265) (lf 3490125) (lf 1008893184392396830)) (node (lf 1515699) (lf 15369543845) (lf 15033720928) (lf 100059853570102))) (node (node (node (lf 1171595) (lf 950356289404665892) (lf 1171595) (lf 1171595)) (lf 7822338331541218279556) (lf 16712114419) (lf 112162400469046)) (node (node (lf 1400995) (lf 8781415865796572561416) (lf 1400995) (lf 1400995)) (lf 132506252353737) (lf 3318163) (lf 8855148807692109463576)) (node (lf 95668988559498) (lf 2056395) (lf 3408225) (lf 1116979577060065310)) (node (lf 9076626847213796245654) (lf 136905372803301) (lf 86871619387416) (lf 8456241210))) (node (node (node (lf 927837191354310794) (lf 1004403883382341674) (lf 927837191354310794) (lf 927837191354310794)) (lf 114912455598217) (lf 113643749955258445950812216) (lf 1015866)) (node (node (lf 127005875364007) (lf 1062957271447273492) (lf 127005875364007) (lf 127005875364007)) (lf 974937) (lf 3211559) (lf 83567179153432)) (node (lf 105015240155303) (lf 106390194929471084095537232) (lf 3408249) (lf 6715398561528040243240)) (node (lf 12416639129) (lf 68727060930637) (lf 10603560990) (lf 116556554731584))))) (node (node (node (node (node (lf 1138821) (lf 1117024657037197376) (lf 1138821) (lf 1138821)) (lf 16711622825) (lf 131957302051020) (lf 112160789856286)) (node (node (lf 1243039678052057092) (lf 1044951123436044330) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 8560262142083443769480) (lf 9445854497302812229816) (lf 14227767360)) (node (node (lf 1384489) (lf 8560081973902582349860) (lf 1384489) (lf 1384489)) (lf 1777863) (lf 3391789) (lf 83571339903000)) (node (lf 105015105904807) (lf 140752589668560) (lf 3187075) (lf 92367432925224))) (node (node (node (lf 2617319431) (lf 116556689277012) (lf 2617319431) (lf 2617319431)) (lf 34638576148511) (lf 62129722695761) (lf 131952670539816)) (node (node (lf 3825410057) (lf 855785089840693304) (lf 3825410057) (lf 3825410057)) (lf 15906480325) (lf 115457138711701987074490430) (lf 13691224140)) (node (node (lf 57727112224777) (lf 8707746009480191049784) (lf 57727112224777) (lf 57727112224777)) (lf 5973385241) (lf 3440961) (lf 9150539907251877609496)) (node (lf 11215908654132681343016) (lf 7047258149) (lf 10939990040) (lf 8264961095818015064110))) (node (node (node (lf 110511187370119) (lf 1071979316391034894) (lf 110511187370119) (lf 110511187370119)) (lf 8657575985) (lf 8892402629997261095088) (lf 112161863598126)) (node (node (lf 4362330137) (lf 1153055659991761012) (lf 4362330137) (lf 4362330137)) (lf 62127843434569) (lf 70926889394241) (lf 15033417824)) (node (lf 128105521225897) (lf 16711884953) (lf 3424597) (lf 9150404802561591132190)) (node (lf 2007225) (lf 16577781927) (lf 16643981379) (lf 100064014368822))) (node (node (node (lf 1679499) (lf 950352991003951142) (lf 1679499) (lf 1679499)) (lf 5302198343) (lf 2023543) (lf 136351656640566)) (node (node (lf 10773348921001831055364) (lf 7010591485112017682440) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1990867) (lf 3293461) (lf 819738698689380376)) (node (lf 59926672416805) (lf 6241820749) (lf 3228003) (lf 8265096195010743402526)) (node (lf 66524816023607) (lf 7315742795) (lf 10201071640) (lf 1117024657037197370)))) (node (node (node (node (lf 7158066364012550996100) (lf 136347898544192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11585104751532957909018) (lf 69826572574767) (lf 131951999451166)) (node (node (lf 10268893331) (lf 1153037514493132842) (lf 10268893331) (lf 10268893331)) (lf 13893214411) (lf 8389615675) (lf 1015872)) (node (node (lf 57727112241189) (lf 6789194546121779052586) (lf 57727112241189) (lf 57727112241189)) (lf 2023635) (lf 3195187) (lf 1116976278525181976)) (node (lf 131404458745999) (lf 942183) (lf 3416479) (lf 92367433465896))) (node (node (node (lf 10134560903) (lf 1117015861212676192) (lf 10134560903) (lf 10134560903)) (lf 69823216705567) (lf 132507192074449) (lf 475180)) (node (node (lf 972878684850667656) (lf 1153044112502423608) (lf 972878684850667656) (lf 972878684850667656)) (lf 100948774286038799349235726) (lf 70927023841377) (lf 131955220676686)) (node (lf 97318121824421) (lf 8120901705) (lf 3547567) (lf 1008889887871205400)) (node (lf 16107577518) (lf 15906709733) (lf 12215148598) (lf 1080959575597252654))) (node (node (node (lf 756688309476966532) (lf 122607358050324) (lf 756688309476966532) (lf 756688309476966532)) (lf 1614019) (lf 16846332147) (lf 131953073193006)) (node (node (lf 158336117096472) (lf 6493992579054663139336) (lf 158336117096472) (lf 158336117096472)) (lf 123709085573325) (lf 141303956250849) (lf 16644014200)) (node (lf 8560081976655523119240) (lf 1007691) (lf 3424599) (lf 954849988058759198)) (node (lf 31339772796967) (lf 66528037642281) (lf 107212584779800) (lf 1080963974583681078))) (node (node (node (lf 43433863667727) (lf 1044957720237375526) (lf 43433863667727) (lf 43433863667727)) (lf 57729796874311) (lf 16712130791) (lf 13422362682)) (node (node (lf 30239724216359) (lf 9445615746041636225032) (lf 30239724216359) (lf 30239724216359)) (lf 102762089264516544363790356) (lf 3178789) (lf 83571339788312)) (node (lf 25841409253391) (lf 778319) (lf 3285391) (lf 8855446048566051340318)) (node (lf 35737953443865) (lf 15906726091) (lf 116558433779736) (lf 1008916274136809536)))) (node (node (node (node (lf 4630814725) (lf 109959619510344) (lf 4630814725) (lf 4630814725)) (lf 35738356244527) (lf 69826438094895) (lf 11274649640)) (node (node (lf 10671546515) (lf 1004407182319927344) (lf 10671546515) (lf 10671546515)) (lf 59928551710789) (lf 114852675792889672658419804) (lf 131954818023496)) (node (node (lf 31338833174537) (lf 8707718980185845383210) (lf 31338833174537) (lf 31338833174537)) (lf 1826967) (lf 3227961) (lf 900803496814116888)) (node (lf 35737416622125) (lf 1925351) (lf 3539325) (lf 8456192044))) (node (node (node (lf 7305658333200028598407) (lf 131949852065904) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 105015642808479) (lf 132507057856721) (lf 13825065004)) (node (node (lf 1302559) (lf 1062972120357503038) (lf 1302559) (lf 1302559)) (lf 131405666967695) (lf 70927023743073) (lf 123159530176596)) (node (lf 97318121824393) (lf 14564368585) (lf 3244363) (lf 83571340443672)) (node (lf 11289920813158002606098) (lf 15906676933) (lf 13423370312) (lf 8855446057362144362542))) (node (node (node (lf 900812294652502148) (lf 140752454680596) (lf 900812294652502148) (lf 900812294652502148)) (lf 97926681115941660810297348) (lf 68727597867093) (lf 12214288438)) (node (node (lf 417827) (lf 6494019600652427411464) (lf 417827) (lf 417827)) (lf 123709085556937) (lf 141303889133792) (lf 6715326495137909162008)) (node (lf 1400875) (lf 2056415) (lf 3490139) (lf 86869874786334)) (node (lf 105015777091751) (lf 108807456308923179341512744) (lf 10939760704) (lf 131948912050234))) (node (node (node (lf 113810124955783) (lf 950356289807319082) (lf 113810124955783) (lf 113810124955783)) (lf 99135164195684672269221896) (lf 70926621024313) (lf 15033172026)) (node (node (lf 88859811120682653817520134) (lf 855785088431357972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 134154915848402) (lf 3309861) (lf 8264961083723387158552)) (node (lf 97318524510375) (lf 1827023) (lf 3309941) (lf 1080950780444147742)) (node (lf 11511308765289750265880) (lf 15772246187) (lf 10201563160) (lf 113258019799104)))) (node (node (node (node (lf 1351813) (lf 8855446078252865290324) (lf 1351813) (lf 1351813)) (lf 69823350956087) (lf 1080995317913796814) (lf 109962437656616)) (node (node (lf 1253401) (lf 1099000916437008432) (lf 1253401) (lf 1253401)) (lf 12249124504285601153092) (lf 14020102025498824900700) (lf 116561923440716)) (node (node (lf 26940786647049) (lf 9445588746434104508464) (lf 26940786647049) (lf 26940786647049)) (lf 1777753) (lf 3522875) (lf 7822347312344609701912)) (node (lf 35737416605737) (lf 1990851) (lf 3441023) (lf 123153624596524))) (node (node (node (lf 79791760605869319544422404) (lf 122605076119566) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 4362592313) (lf 141303419314385) (lf 16643981356)) (node (node (lf 122056462221454) (lf 1099000917779185732) (lf 122056462221454) (lf 122056462221454)) (lf 1712209) (lf 70926889590881) (lf 14228111444)) (node (lf 97318121808009) (lf 16711950553) (lf 3359055) (lf 86869874671646)) (node (lf 1466533) (lf 7449944167) (lf 15033983072) (lf 1008906378532044854))) (node (node (node (lf 1400971) (lf 1004399484933111844) (lf 1400971) (lf 1400971)) (lf 8412634141899923931268) (lf 16443662549) (lf 113261912113206)) (node (node (lf 1466531) (lf 9445498652451324379144) (lf 1466531) (lf 1466531)) (lf 1080978823360118984) (lf 3178761) (lf 9150296712871999160344)) (node (lf 128654337392778) (lf 137453853360330) (lf 3473761) (lf 86869874835486)) (node (lf 9076653869361651826838) (lf 136905372803273) (lf 10200907800) (lf 109959619084346))) (node (node (node (lf 927837191354310790) (lf 950363986388828202) (lf 927837191354310790) (lf 927837191354310790)) (lf 128106595131529) (lf 113643749955258445145505848) (lf 1032250)) (node (node (lf 6715398561535624495238) (lf 6494001601647080685604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 974919) (lf 3326247) (lf 918817891968040984)) (node (lf 97318524477583) (lf 141302345441489) (lf 3424633) (lf 783718698031890472)) (node (lf 16711622839) (lf 68727060930605) (lf 100066161770526) (lf 1080987063388209216))))))
set_option maxRecDepth 524288 in
private def p14609 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c403a800e92d30f4c4b4453588da15e213cc5350aa609e249bc3bd126d262e04880be931302440584987804224da4c2c93b0a7e123420684a105fe0aca4c1c20901512606016806900a125fe010825e92fb0bdc268496d8842125a4b2c371011611b429b85a30941252e156894b0941251e036809d017d166e25e848d08d2166a498c59f01160c02468c40f0949166e20684a083730d3c250406180c201aa04cc0990371160e24884690966128a0f6c1ed0b05104e033800e855f099c157439188260f541c885688a93007412e427988ae0f3413c453b84aa0bbc14c853b0a91163e159894b094916261a985a28b03025c007457f88d215e624684a28aeb0c2c05f41b98372020a2b7c3b904bd15b614782b88acb099c159456384ce0a2c1574559812e020a2abc49109450fd61fa80d68aab0ec412f452f85160ab21b7c53f0559095e00e82f484970d944b640ef88da03ba0dbc19f12c9044e08988d082b7046c49840f181a603c206bc0d7036d03d606980f481f3034c07c40f381a603ca06ac0d502b50396125825681a3034407242af86de0aba178c2e105e10bb617082ec86fb0db41be44a386e2128a05dc373017512961b884a489430dc425042b586de0ad2159c36f05650ab61b782ac85630dbc15840e381a2038a28fc52f0a3d0d4e2b183528a6f158c29b45178af2145a1c8c589072114c62c4853089c7162427144f18b1213c229dc5750a750c062c083008aa716042bf454f8b1e153a29cc58f0a71141e2c785068aa3166c2a8451b8b36146a290c5210ad913862ac84e08a3315bc28c44e58ade13921c8c56507210d4e2ab83528aa3154c1a9454f8aaa0d4a180c54f060114de2a88300851b14dc1464503878203de06980f6894f0db44a343e381220302148c371094d080e1018502840308041f1426186ee0a42127c24f04c1020e174808281d70364075410381b6040a082c0db0209057606e815c870f0dd41c3438386ea0e0a080c0db020103fe06d80fe85f30b8c17c42f585c60bd212ec24f04b9097e127825e85770ddc15d42b986ee0ae215ec377057906ee06f81ba8167025405940bf86f202fa16bc33d05ad0e3606e838c854f036c1534381867a0e024bdc375067a0b741c1446386860f7c2444339813a08dc062c379018903061bc80c085ef0ce4171846305ed030e1bc80c292ef0b8c4bb49798032013a4bbc45305ed25d604581d484d70ddc135831c92e712a424684d509360f7c29ec45309110b5e1ba82d68a67158c29e44218a96165213bc267084209dc299853885af0b5c1c1496d865612fc4b6497183d611ac23e496f8b1a126a4b6c95f093515f62be847892bb07f44ae492f925e09224b5c4fb049114d62c085348af711fc2bd85998b360dc42cc84a28a3b12441b8822908da128a286c50d0a3925a60f5858388d611fa177c2e105dd0e161ba83848ae711fc20685730b05152e2b1854a92cf0dd41a083848a7f166c29f4965834a18f2077c23101dd096617182588ae710ac237c5750ae50f6e23783db090903be07781d492c71684284c5750a11257e23e858d92be16324b0c5850a4925564aa847c929b0b8c4a6495f8b1e15f213cc27908f1257604a895b867602b24acc34112af02540fe80ac92ab15742be495388d213a2279c2e309e5144e0e9820f0a2625462c7851c929f0b8412a82ec926b123449a45118b3614422a6c59b0a9a0c024a6c33b05ed14b6297852c929716842a1c5750a85252619783cd08fd251e19482cd06f925161a3848712870c6c056456186ea0cfc1c2427985fe09e228ac5810a2913ee27d859888c30b8c17b42f385c60bca02bc5630ac1015602a800500ad117622e846107412506247849a927f0d1c0564503868e140a49ec34307be122a2a2c50d0a8924ee2cd859892730dc4236821f094524d61b8846d0466128a2c3c46d043e13a22c2c58f0b1914ce2c785328a8f16042a344e986e2123425884e9094615de2c6850d8b1e1672211c4230b19140e04a80ac89d7158c27545018ac2158c2c244fb8b36148a274c4b1080f123424d43c986ea101a12cc25905e90f1e1e483c706390fd626e84ee82bf03740af40e781a2039a1f8c343090d0e361f8815f80be057a1c5c05f09d10a9e0bf83c5027224d20b7c02902de03441c580f507120e3407282a707e90e2e06884fb09fa161c2c484ef0a0603941c583f580b205bc0ad43e388e20d0c1f18488854f140427740e981a203a20dac0d3039e06d2032c05f00ca057c1fa835e84c7093c153826289bb161c286445b88b6021c26e8576926f093c1314935806604021f7c58709f50fb61f683ef06bd007e06c83bb003d24ce0c181ae89cf093c01183bd04c1137626e84e68acf03641d9801f803e03aa280c5870a01143e27e85890a1d13ce19b82f689d305e40ae44db81b2008c1de80ea87ef15e4279406587ee01940af440989b6159c1c84407866a0e0a1c9c4070726102203fc59b09d101f603e800900fd24c601383c101e924be2bf85810a4d234608a810911a124b61ba833f099e0e122aec58f0a89108e2c7855c88430a2c14d429185220af21c0c37505ae0e021cbc423072e1082059c203068e02c2054c0b3061602a23aec68d0d86032c30846df8dbe1d7440080c90e1d1b7e36f8771018e1cb236fc0cd01961b7a030c06106bd) (q (ReplayFast.packedGroup 6 0x44e09f80ea821b046c08681131202047c46a418786760bd2086c11b11c6241c086890c82f30c841be417786d225b4178415f896224e20adc20d06a2082a0a1c4990696127a07fc3ff085103f601083b704c503ee20d8419074103e611e80fb03b903561e2812f076603ac002810081a70fe41d0408581a6056a02cc9bb07a900de01b883d06f200dc0af80ff010a06fc0e080fd0476073411e816b03b20c1423080df01f203544288243048a213c42b8871071623fc41f884d10aa0fa40b2805881f32184121824510be270c43240d582d600540a180e709de13d41f784e50a3205e407c80d501e503e61ba886b0486091405181f710d221d4239847509ae110443740d5802a05ac07883c3000600a407c80d5030e091c121816702ee10d4455418781aa22740c7884282f305ac4568873048603c4079889f00520f0c06a414387460eb41d583a9117e2304010826281fb22a4121823f1386225a042c0ff02be00dc1ba80fd1152214c451823f0102090c05184d309aa225c2398425138623fc2208433039222dc45a88b910c60ea41df801507aa0214271856881fb0c5c07f8037062a0dd41bc8833047a08ec0e681dd01f6061c30b814302ee134c0bc8895109e028c07e4179848621f40b0816310c21e3c4554177915e090c450411180be057207fc15f006e0c5418280ff02ee06fc0e084870912270c088885903b20fdc44b417782be00dc1ba837902ee22a44198895033e1b520bbc24503c607bc01b80ff01fb057c01b831506ea0c5c1bc824302ee135407e81db0dae032c37b40fd86ee0d5c1aa831506ea0c5c1bc8305106608f411d88d303ba210c06d818701fa063444e81790e42174415488990f1a10fc1fc845d091105e606585dc82ef22f441988a081ff0dd41bc80ff09a61e7c457415f806e20f40af4037806e211c0fe815f86ea057c0bb80cb04461cba0bbc3790db2086c370415f86ea0de406680c70ea2086c3b9403786ea0de401b815f047607f436a415f806e071c0de81c510c6214c45188bb002a02041d580e909ea139407cc37506f2021406680c70e7900de07c81c510c605e444b81c7062a0c1412088bd01fe081c2428037106e22da01bc1c510c605e444b81c711760eac0de88a3089a214c0408015062e020c1828461062612540b2845b11020bac06e805f02be22c40ae839b004200740bd8177006e003a120c0f9038a218c0bc889706ee0dd426984d5040e120c45a843311fe270445c88b711660594440805f02ba05ec0bb884510da0aa4087862082f3059c0b088b7071a220207cc1c506ea0de411e823b03fe05e41c680f901fe134c432889102c2228207cc379047a08ec0eb81ff02f207340b581c7037a21c40c288ff01fe215c45288c710ea21244628081089a00a41e180d70a1e03e20bcc1c5048203fc43288c302ce05944508179112109061ba84d2847f08fc4548245117908fe11f8241115d1e7e0f886de8dab1e7c36a80cd0e791e7e06380cb0dd91e3e0e48435862a0dd418284d309aa10d4244478b8f3e12ec3d241438f1612ec263878e82770ecc0a1801b01d5040e09d810290670c5418b83791065270e18a8375060a134c26a8441091127061ba89bf8886135247fc375087b10f426a4837887206c2415c837097620aa41ec317060a02b21fbc8a9023a218a088c10706f208ec44b88a9022204a441e40ff86ea0fdc07f84c7096220c2423c37911fe26fc3a5875f908e1d7a4dfc8ff06f21d0c3e387bd845e1ef242cc859112a217c085886890b326fc42c811d10d526fe088810910c120f6436883d02070f14018810281ff0dd407f83f7107212ec41740ff86ea204440184b3101900ce01980fe937b00c4080478d913210ec450478b86ea1e34258878a91ff0de447f89998446087c10d874091ff0de447f87c104321d2247fc379042a08743ab48d386f208f418a831706f208ec0c581dc8e9708cc114874a90e30de40c1823c908f089c3ee4833847a08ec0be81dc8a0b133425c84c51065132e01380f687ef0dd425a816f8996130441940d5830a060c423405980b205bc06a88710a0a0ea41fb80d089ff148427f48cf868e122a2bfc417094909fe255857e803b09fc1d8801d049d233619482c506f91bee248899882570ca416685988237046c09081150256233208dc11b024e043c469411b919e046c47f46f9866a0e122abc6fb0df10d8e2348556866f0d8c1be407380e6003a156c34f0559096619b825891e3235c05088f09377148427c49b986160c64142490382ce240a04bc097018115ae270856a8b03026c2c049b7864a0cbc38a49b5891e0ff424e49b3844a056448c49b18806127237cc46d0df116662cc837c935711a44d549af84aa0bba4d6c421080d24a62018255125120661b4836b103126ae235866a8df711a423586fa93530b6c1c345998b32156a4d3c45708f904161e28104934b001c028453b864614ea204c40f05210a36204828c9347124411684a2934303b40a942d1883a0aee16882ba933f00c44bc499d84a20d7a4cdc3070571266611688d087d70fac1d0498580e602fa062c40d091a24ec4c284a500da084c0624551891e15424cbc08d126a0c0623683010b3d147e107851f0b2d265610280a89327008417a4093808a024c0554991804209724c7c3b9049d2636133852e80e3) (ReplayFast.packedGroup 6 0xafc1fc829705ae0ddc240849908d6079c04680930492148c29385110aa6074c0d98115029a25242da85b7008905362e085c3008904560f382490a4e154c23581150c4e252430f4115822a127c0f3824905f6149c22b8553043a1a4a08ac6b90cf20da422b811481270d041bb82d7032a06dc10283e901260be40a6808f0826170c0d185ac893318b4332865b0cc2068c1ff83cd08ae08fc0a1448186820e0c1518186852f197433882970d3e0c941b484570b1211ee2c68940852f061c14b894c843b0cbc4b440838832119406580b70086198c2df85bd0d4211ac0f3821d011a19dc31d80b5091e144c0d980450c4a067c12485270aa6020c20f832508f5020e4a6825908a61a541978970808b081405482f9008a020c209447b88ae1622232c41912b2032c363435588a6115c1aa85ee8833031c2fc435786820d5a1e7c1970ca50be602480a883b7115c4a040f981f2076a12dc46504b60be21d0c20f0366072a1bbc2db070506de0db84810c4d06b60c081ac86e70b044c6435792ce0bf41c1433b87921be417ec2db09a10bee49782fc85570b3c1ab856c85270b3c1c14247834603fa11ec46f0b25010e123833b00860d04149818705560e0a021c0430d0e091c19d834107060a4c11e81870557118414bc25f04fa071c054423d848e0cec4ac80430556091c19d83410706010c4ac823d052e198423586bd0d2619d44a4858d06250a5e14b82ab83ce198214bc6b9016e0b5411d8661043a1afc35e86930d5619d41b5832f05160ddc3a588a7040a188a11ec24706762564021866103ce010c19d824712f61ae41fb86bd083219d2021c24706760d041c1896708e6010c4ac84d108f60b5434882330cda0dcc05a84910946167414b82fb05161fda119c2330f79010e021833b048e0d041c1896708e61344111836705c20b541d0875680870cec12389590086079c33540438676091c4ac8043064a19ac235823d0da5010e123833b12b20d041c182bf12f60fdc10582ab008607c40f3861880870d9c19282e10932010c1bb872f05160f3c31040438ce6186c14581a5079e010a24cc6af0cf20a2c1bb42ab848e0cec1fb8959055607c40f3878485570cec12389590932082c4bd832505c21b34335846b011a1ad433f82ab0c85117612a845c847b08f434e445d864a0d9c176411588d607c44a0858b0b22165c28885530a5a075417e811504910aae05a82c306e60e340d185230a5201fc2a6846f01760aac22e47a5843209223cfc96104911e6e15484fb071915160cf862486771a2419d86c50d8e0e8435b433b848e1a2419d846108a61b14363836b07450e561b589b0862b258c0ba4247848e0c521bbc373016a0e5214ec1a308b9091e12385f70f36091c14e85ef074217e214ec545048e1e7c2f6837712f617cc2f282c307fa0a2c1b5829d12811e7e10585448f23088c13f454586d61e6c1238791055a17bc2fc85e904aa115c111827f0a8a0bb23cdc2470bcd1e46149836e853b1654299829c8f1f06bc48d45d187fa17421b7c33513261c82123c0c70d1e0dbc3c6866d0d22091c343436f852607641aa8465066a11cc1b7897e848f0a5c117859d048d1e36246848f0fb9162623581e708f90c562c483150e19157e1b5855e8ee71dcc0ce81a30f211dce3db81970f35162606386888733115c24d439589221624154425184a21f5411187e484a308641178804831b0e7c1cd8251031905361ca839901b603641f2814c80f7017403d429786e602d4247829680f700b403d475786e619f43ab86b28047008c49b4757816a12441458589048d1d2e33a869307a61cbe2348491045e15ea390c33508c215bc0ec45d1880219022aac6d90ba108fe11f859284f709ec2aa444f889e124a2a8c46b0aa11b6605180a711950ee61dc89868dab123c24687e88ba323e405088e888370dcc20d4573845a16622afc48f1361157611783628aa311a43e74497868a255a14bc5850aba0dac192845705da0bec14b84968a1f114c4a644e382b2084226bc58d05f9127e1e683cf0c3d126610e82190f810d2e4cc834b0ead121e002800700f512060d281a30c2d037619981f308fd017e06e805f001d11ee23584690f8d1176200842888b70c0c18880aa8107023c041443f86060c4405644358612250a216c0df01b607721a5c2190695014e016801900a5097e0c3833b04bd10ae0658612883f182c06586b686df0e141c182dd09a10bee17083670a9d010e206804308560bec1b78570808711a42b940418082000402142fd88f60bf4240441b816a154208dc3250235106610c83130b2e14b4124838d034a185a1fcc219043a195a12fc4610772264c12f43f7809a26521f4c20501590e2e10d838a874711a411184e88743088c1c5438d834609221c5c46906ce115c274423d86d6095411e437788a60d521abc30707050d5619a8460846f027411b80c086a30d9c4d741918732036c06e839d083e06421a5c21504361d2218bc5dd062b032c2f8431386d626d2032c0dd00c90bd610f874a83db0ccc0f642a9896a0aa20bcc36102f1057e246815e85a704dc4cf42ad866626da154c4910436091a131c40d055a1292123c4690945090625382cd0abe08fe237842c847b115c4aa82ec841b11a44af840684170cf4169838283b30cd417a418d89260d7a08dc45702ed))) (q (q (ReplayFast.packedGroup 6 0x5bc25d84b5096220ba29dc6cf09621b4222ec45708b91326104894489730cd42a642b189720ac213cc4bd04f1091e262824684831324120452f86ce14ea1abc4af06ad08ce11182328a1b029401f435f86f20d7c18880c089c7018c0614083898a08840414291882e0884148449b9276057a249c4690656124425985728747076c2c68114873f03342d4439b893616142be41e38b660e7c1cd85be834b078c0d28248873f0dd40c6c2e503190e6e1cd80cb0b550e6e1cf839b07450d2603683488747124c1d1430181160c0428e44bf8922103425242178f76085c3f2416f82de07a441842cb84321fa20b7c16f102212fc402427584ea0102146c2a3059509a61338269051904160a5810502a90b26164840d03710b4603c82d084ef0d9c13b42a186be0a8403042c387d2138a102c2c307fa081227fc97b066512de31984b7067a0e0c15f820b05ae18c425086410c6a174431b836b0c860816246840d040a162c28944b792f618f20bdc17b00c503be04580ee894312a425b8561094112de25b863089c7024405f8053015509de12a8276896f1e2c26384b10f41128631f8631096a190a228c44f092611440e5427b854609ea23cc08108f103d61e080f48227006c089442387b215ac01f4051803201421aac49d0aee12921a4c4170b1d06e60dc817882030d3c0804339867e134219bc58100e202fa199c4d112cd09ae1a1826a86530d0c14340f581ea13fc1ea41b786d2115c4a9408f811e15ea0d0c1b70c6218740d0868a85ff180c02186828597097c12e42a5854a0e4a15ac443035d0876234821d0ab9039600883a504e60bac072835507b1081629f893b0a5e0bfc250415d896e11a40ae407380e61a1a0f8c585057502b611680ad0a1a268a0f6c3290596157c2118336815b123c2714083891a2342039c6bd010619d405686b70d7e0d9426380cb0c1602740f6864b044216ec2dc80cd0bde02fc10286bb0552168c2d280570a5a02640fe8957015216d41a2802d04921a4c0f888cd0c461aac17c8072840b1af40418675015a1adc06682030bdd07b6041841f01061adc35e84c7046e0812080c2ff0569020e04184a9020215a430540838d7a19d4080860b010607b435d833f018e255c2f741ed820214e4305410182021aec0f686bd09820816041867483db040435d809d046e030432582130d7e19d415484b50b4a14b44ac85ef03e616d412441018cea07b435e4035806a04020f6c6bf0962081404e821b067e158426786b903da16742d085850a86128c34f80bf070608dc16b806d057e0b3c32586930d56103c2b241ed8922129437d840d0c960ce435540838cc2081435d80ad042a1afc29a85a10106150c30581ed0bde02444b385ad017e134415f82db05aa01b44bd869f0d56158c34941ed8cc2085410286bb03ce14d42d2852d04920654041860b0b3e154c2ce85850b460dc423580ad01160ccc0f683cb0c72068c0cb855f0d72192c34f897b06ee0b6c349830b018202fc0c78079088e1aac1fd82670a260d2429b4205815a198410a86bf0a6a169429682050bde079449686b9071a18e2102c661042a1afc29a85a108de16742c280ad12ce16b426782bf0d72128c34f82cf0d5610341238638815b081435b83650cc20854247841f019a17bc04883e3015a02fc18f83450d26156c11c45b5832e18e22adc0790d7e1aac1628408840b1adc0f08661019a17bc10482050c46131c10a85b50492069435c855b0d7d16d6291893b0a3a1afa28fc48f0a3e126a2d6c34107051626048857b841224fa2adc6b7083e03342f78091017e0f8c330821f09760d9424686bb09a60cac0f3840905e60afc1e582390897060c0c7844a837306e42ad44fb89f614722b4c967018e17ba2a6c2570e41106604e80c081a70b94173835906b6034a1d8c4190ffe20142568802849f0ec412745398982020a003c009000e013a298c3ab002a039a1d3c3a701cd11e60e784788a53042c073451389621192131c93b0a7e10340dc80b904c50ce603c8338853714e414d45118bbe140606385fc890318c4066863a862f0c5c2f3447987de1374265838f01ad057619583cd094e140423c406380c6057214dc2550535053e0e2814e87470de41d141b98a7e24ec0dc447d866607cc23e440988da12ec2cc42b1844210220dcc2b305620bfc0dc41e983d2131c24043f986ca130c15d434b87f20d2a251c4c506250d461918350818b12b40624279864609e2095c4b70255127e1b8899684ef0b0413b44998976176a240c80d097620e2232c48d0939098e14882ff04c5106620c88110986202a20cc4b7095e20220f4c80f095e2032077c1e901dd0ede49e834312e50ed611a827e87470b944ce42cd8d020b34345435786ca101a15dc48f07fe1272147c28f05750b4614782d086ab14c42b44241879a090217cc20505f10cee00983a901cd0bee0f381f30ded0bce234857a852f0edc1da82f2843b167c2a9847883a7110426c414d805a003a049c1b301da0772041c093019611cc021808306820d5c4ac82970705020e06580430126020c06384730bd60d5419d85ef06d20e8a08ac325134d024e04187910b4a14b42ce8951091a088c06380cb016e0c5c2df85bd00861a8433b863b016a083c0d980450c4a07c40cf87a481071064041834108ca032c23980430706) (ReplayFast.packedGroup 6 0xd9c2ad408583c603ea038c071018501660ac822d1221010602080588103020405080a311b1020646480a711e501ee284817280c7018c05f4059920a24740b28910808301044858161122d01060b18902807f00fc3be877f04521e0201fc03f045a08943c2403f8f0608c43c3403d87060ce41c3403185120ae2014c21f0811009e04880aa804b0da424684b103e611a422b896f0229007e18b801f019a008e063860c803f1a240648602803b0d744cd838280370cac1908822802b114c2c3401387fa08fc25140118312018a001c27d0a910006000885b000604ec000885b03922234008888305c6212c17580728023221c000885b0006006c187831106060ef407581c9038a06fc098888d091221ec43c81dd10ce11d40e786668007000442d8003038a21ea001c003110e20ec000885b03c2212c0528303062202bc171830f0392223424484750e4e0bac441801309cd000e000885b1076000c43b81290ace04cc0df884b10ce21e400880a508f2009c26f803c80270b8c1868303050a0a1c15180228007000442d8003003e004c41d800110b6000c4258011020e04bc09e814110ce21ec44380270782005444182730a1a137c1f780f7039e070c43c4015804e000442d884b00220b8c273826d03861434259887880072234000885b000621ec09e80150ace221a00ac84b0002216c001887b027a136c44182eb00260c4418180ab061a0c0c00983cb050a20ec441827305c6028438a4003802620ec42580110002216c17183110606078405280af0006041c097814110ce221c01383c1074a11d4072888309ce09b42114003802620ec052800110b603641ac82e3061a136c44182eb0dca045c0968867110e0ecc06a82a7078a0604001888b057a1ca4392840d0e3d004e425801310f6000442d813f05c60c3c18181130276136c1dd88871106223424482eb08ea1e2408c8867087e0b4a009c001038a216a001c4390862034a000c001020e004c00a8003060600940d8400180f60054001800110f600744438029036206bc0a2813502d620ec433808509fa13c41d34029802600540018303004b110c1c1401d828e11040d84013802a000443d8003003a221c018803f110a134c2398889084e00a40098025021e049c433883b04120b4a012c3ab004900fe00a89bf0005009602c80248063000c21e801480530f041df8867111604d421981ac804b14c4425401d8906074a00ac01308a6000c000887b061e0c0c4478015002e121400e8147036100762298303061e223c00b848507b610e41ee8889092a10c406985d70932176200bc16f0a9a07a4400401586060e12009c88d0002071c43d4003800221ec00181c71119000e43b800110f600540b388890006041c0908109023e221c433883b01b60f1408189bd029a004c0eb819280070b8c07e888300060eac000887b01ce13d427281bd10f2212c04082eb010d005643b86410756000443d8017003a06f40908109023e21e4425888710ce20ec22680150102040c07481cd07e900761d5800110f6034427a84e51096005400e81bd10f100764258081010e115c31f4017800221ec250888f0906221c09082070c2d004e17382e5075e0faa001c2e3002e03f4441400183c200044338003087e212c05182d31076048c0098015061e0c0c0d58139110e0e9c27b84e104ea221415a888f0916091423b870e80270c440bf817d108202fc43f80b90bb9000e43b8243023a07841888303000620ec05880a70dc620ec0098877023a078407081550052222419d816709ee00742708025007900a60008867078a004c17180fd075e220c1d680e709ea13dc28c84e103f20104239826d04e20f9421b8884803b04740f080e101c613d427885190a1607d40d381cd02d60412001c00110ce00c40f08003087e25e2001c8770486000c2f380a31095000e188830307d1000617181b50002073c43c82e7039a06ea000c171003a13bc26e83ef0002042c07681e101c200fc0e880031076009c26580f10786222c014884102da035a014c02901af158c43b4029832a052c01482b7085e0e5a014c83b11060c341818885050609c430f4003830a21dc0ef80f301e20e3c001802901ae210443c80df0299077e187831102da21040a6842d0b5d07460b580f301e20f0c014888b031e21020c2c149035605ac0c280f30786222a01fc30f0622221c1e08503099603cc014883b02d621040a6842d0471007627c852109ee138408582e30042077c44281d1110e0074127883b04da004c01380a7007d077e01082e304f60a8c44383b904ba0f04446826d08ea0f620e8c2e301fa222401083c1084e0f5c1ea826d08ea263c446417182e20b8c0da400185c600040dac3ad0752220c07e88888003000427e84f102e314a403dc0151095000643f81d102160b8c03d84dd09de000428180f7110e0e2429480170026220c00e883a8003042c1718001004e14a41d3883b075a221c00e888280f721fc0e8810b06b60d640da80f3099605ac0b8883b10820d7c03d41b590fe074418781e1062203b40ef810b06b60d641c782e910f2035c0da800301e208b4115835f0e910ba618781e1062203b40ef82e703770ba40dd4563886206ba0a6c01905ca0ba402e814c896711e426f4177864e05da0b7c47302de153425984ab1005156e191894e8a9b)) (q (ReplayFast.packedGroup 6 0x27411b8641035e018c07d865281cf1bec28e80e682f7086c1c6864082a7081c0d84151803a1b2a08ec1590239051e063860e8273086c3cd412f803a1342072c0c70c29035616d83c8803b133c00e868d003a1a44254801d01ca04bc4bd863102721a043418403029616542a5845d01a904e600e868e825f0b6c0d683c90227084c08340fb82b2235a072c01d09520dec17f801d0c060b6c00e84a90792041c032c22f0cd9009e0a3812e803b133c01386d100ca009c26784a912f600742d682db05aa16b415f8031891a1a6435886a50c7e0a2c1b5839508061654299829904a609540c38072803b04e44bd8065004e133c2fa801d057e0b6c16a86a50d321ac401880d586de01ca018c28b04ce0cc41708113029e15043338373046e105c328401d804e0f242678065003a20640d68213036a01b41c1830712f6123425480730d4a1a6412a863f072a100c2c585950a7e24ec29980fb094a0a7c01886b0803b06d40d68383079225ec0328027003a133c039869905c218fc008867b01ca194406a815911e1039618f8307046e039433386b104ce053e1b8846d1262057a09cc027020b133c0d34031881600c2032c027099e1b3a013c065004e01944bd84a9029e054408286a906de04e4075c1f301d601cc33f84191356042a09cc7070e2e1bbc39481390abd041616d83c9035a17e40f980eb80e6041433f80eb021608dc4d54151829e01944bd815105b60dbc0a9802500e5054e03985e5071617aa0a8c3c9035a084c0b6414f8da601944bd801d0952053c15f82db05aa0dfc23485f70d3619f435386b305520a2c2ce859f0226154c039897708f9053e32083c9036a06b415680ed842617dc33e81c303e612440cf819705e618a432983cb0316053c0a940e78cd208dc329406592f6007407385ad0682255c16d843b0152116c11d834b04be071403280410c8214e439d81b70e7d01961ba806481cf066c29c8615017b12a40cd84690a72040c3008025055201cc2cf833508c2154c229847c80f7010c353406f864a115c1b480da803b133c073868d01ce01bc2218441095200742d683c9035a084c0978383061202f40c1806d032a06ac318807b0f661f740bd823902b207ec040407b8c62084c11c81fb02a203b403d827f091a16742d085850a1206ec3d587d302b205ca03dc7b10fb60d8c0ac807b0b41041e347810700e504be38987110e16041e246807d84fe15dc0dd401d888601bc2198375020e01f424382ab070600741818060820f110c07384cf095206a409740e780de10cc2218441099e12a40d286d1038e10940d68183037e1b3c1c1831f079206ac08380e7030619442e385c50c7e01cc1b4867b02f6028c053815901b6237446d845508b210541c840e7830601b43678213032a092429285850a4624ec29f848d0ca218fc07383950d620aac35241bf8b5a17d20a8c1dd037e05420e3c5ad034d069622184a9034a16b41e481ad032a071c3698105842617e403981f3049214942c281050cfd071e2d683c9035a084c0ca81c380e606dc2fb81f30492148c49d82a90cf9069622181a4835b03041858382834b16b41e481a48337184c06385f680df110c21984cf0952066c0d481ad00dd06ee1b4839880df1a340da85ad06f61a3c348806f0bcd06d62ba838280df1914301804301120ed411a86830b460a3c275806f017602d433641ad888616b426781ac8337110c267819b0b5a06b61e48383061602fc0d281a78bea031c30841a5820601cc063819d8c2a0094309419b888612a4267812f92f60f24097416182c217720c9c36908ae0c94106412f8c3a1a34347869100e61a04234848d06460da40974189824e1872004c009134905f60be81858a76130425a86d2830326e416f417f8b0202fa0bec6910d1e12ac34640f9863203e20b8c1b70d3905be2a2863a82db06dc039416787f61192078c0f10fca08543e6406f8c061914037868482cb181c03982550c0905862fa80430bd503f63f180fd0f71055622b84d6829b086c300414b86d611920a3c22f0df905160a381450596202a0a3c75b0eee086c3a94145844608bc3eb414187fe100c40d413f8fa61f6422b87da81e70a5c079413d827a1cc42018718827b0ffc200871a8273108422e413585261a12099c13307fe10043fa41339012100c3f94131858e02be198846d081a099c057412f88ae0f4c1cd412d847a1272094c1970c99048e326819b0c4904860f3810a823f0674158822112d504760ce82b1081e0c5208cc0210519042e1b4810a82130dac084410586d2041208bc0d70761044e1b3829a821f0934134410b89820e8a084c4b1040903a60748216820b13040ed41038bee14e42ee4101929a071c4ad40fb851603ea07ec1590f3903ee16082ae81ef11c40ff848881e70fb420240e5883a0392078c21f04361efa075c643032e1952074c22104361ea2073c221082e0a44080857e806b00d40ee40e5859e15b201ac31d078e00d2071c4fb0349038610a81a481bf126c2c540db935a0bc206bc5051056131c258882c81ab19440cb863e81a7146c0ad40d187a207da03bc98500ee003a064c1f10b3902e619584cd06ca123c12485250a4e14ac2c2855300ae127423f842706f902c618d830b040e0f8424440af92960d344b240ab845e12fa013c341004d00fe086803e810f) (ReplayFast.packedGroup 6 0x12dc0d8831b00be02cc244408780660034041c1e3006313442d6800f0af6023c1048311005e0dd400c82a1082603641ce8450801b00cc2d682bf001a12a4267897b05b60b5401886ce80f700cc03d858909a101ee26780088067020c019807b0336134419f8383057e051c25482f70a22068c04382930bda03fc2ee4087867e021c1c14083818e00cc03d819b091a134419f8383028e003c25482f70a2201cc1ff8369064e033c24e8293041616541c9800300aa05942a58207124e028c177407b80f600ce073800f000a25ec268820b05ae09b425482f7096e041409e80330b1624ec2f980830351041613684b705ee0cf41c182bf04160b5c4bd807306d202bc0eb40e7801e001419e8383057e25ec10582d709521b2c33e86a70d66039c20685a108de0a74320407b801a0412028c5ad0682003c4a6818704ae09f417e856e801b01442d68341001a11cc00780390952256426884ff06960ddc16a825f02da0dec03d876b0ec21d8c3b280bd864a09da028c0bd001b11cc004400b88e6003c002897b09a10016002800d00a10026007837509a206344bd800506820244161400580a20024002800b005a05fa06ac0d50792003c16e84b8821f24ec29a410d84fa0f22079c45908aa0b84191810f093d031613c848f0b2206ea037c193014601ba059c1c90081025e1b583510a5e151c1a78591093900fe1ff80aa8067119400ec36900e5004e347866d0296162c49d86fb0a3a191411b8658801f00cc0078013003a0e4c318813303c202a436c85e6806704bc009801d09520cfc14982d7006600fc345407586e20c0201fc98305ee18c401e82bf0bce1a3c039866d0d221a04342878d06d204c415d86590b16027406240338d160bdc318803d0d1e049c09a8690804305540dd400f801e0074009868a801f0074059812f012e120c0098153007a0a941ba81ff040e06f40e28631031a1564010800f022208e4019803f008100860d0863102a22484484818911c9003e01e800f0316043430e400f80f201d402e80c10322003c0348021030102ce04b801d09a207fc00e8013007a18c4093809709a20a9424180b301a2260c10381c501e5039630186910d1e1964039893506d20392093c3ff0d1d03ce475892b11f6242c05081270dc502ce0ff823a812f02cc04b8013003a12a4268833f131200f4109863101e61a3c2f383ff0aa903ce19f837507f60e4c07982cf0d221a3c0398685091a0da4206835482a304cc1ff806900ce175c0bf414d85fe1a32059c0b300261a42059c097047600742688013095200f4347863105ee02cc1ff8135072615542f34135859e02ae301866d00e61a141b480ab01cb15dc232409781ca06b41f18013003a025c40887130c620ffc1528554812f10640d68631012e19b4114865881a303443af87c6825b0194348409791ce0a9405488f7012e2492079c2e301e50396072801d12f90196032860281a308cc06840e58026007425484d1007a0cfc15f86310d1e1a4430180730cda1e341ff8369045e1274492858b0726098c09a409781420ffc3884071812e01c2068c2f50e8503262358974802700742688151003a12a400980d105ee0cfc4c1803d0526039409680730bf217942ef83690192020a096c03d057e0bdc0398369015e190c33f86b503460ffc15d85930b2e11bc29684290822195411b866b03ca08541c640af891a04b4041859d0b4216142a182bb096e18dc133840d015e0acc4a3862c8107086c2468083127212fc32f82370c9104b624686730c5e10341ff812d048d039615f898301ca17e42ef85dd0bda068c07f40e585ee01cc1b480e5019f033c0d285010576162c063893b097e1822084c369057503460098151003a12a417b833f13060b5c14985f3007a0afc36a81470d9a01cc34b86790d5e0b84193821b04ce053c332809d046e02fc1a4864e8027054400e84a90026074a067c2230299004e17b847306f6260c01e82bf036a021c05b81cf0bf217942ef80cf091a052c084821b034613b42c585970bda004c28b893b0a5a082c49c824901a217a20e7c71d0dd61bfc039848d07fe0da424e858b12761bec49c86f1046e1bd2043c2bf067e17ac28881a300e617e42f285dd0296042410c80130b1616542cb85ed079624ec2a5852d041615e41c685e908ce078429e8086836b0e4c17b81db03be0ff403981d10db2037e25b81a307fa0e4c0f4820b01be07fc11b878e81bf037c33f81cf0cd5037e0a580df036907a6337869d0946086c4b0838c83a309b412a899103a1077e0ed82f700e60da435486350ce2123415d858b12761bec49c8647046e19720edc98305ee076c28880c701ca18040a5810900e6086c2ca85970c12152c296820b071a1814051835083b7031c30341d382a2007425489830be6260c17b814703a609b410584b703af1b5435183950b1624ec33c86cd0d5e086c2bf89390c9e08dc33241d387262644351869700e618f412a840303a323b405088fc839f0c4c10a879e839b02742168077017d071e07285f8837f057c10f81e512d503fe20682630ae203fa0a5c3fd029506d632f81090cb906a638081090dfd06960638600828f06940a386dc834b031c2f9417b8e820aa43a3415182a200744c1833282a3066c2fb8151003a12a407dc6d30cfa039c2d2852d02f6079405382430cd2)))) (q (q (ReplayFast.packedGroup 6 0x1f6409f815d0fa101be4ab834512ba080c257836500de086c03d83f9010705b431f407b8436162c2ca893b00ae0aa4253800f102501be1b2863107f2165402b84a70d0101ae03580130cd901ae257800300f601ac0668083055201bc36f40838b3a16141fc85de80f712bc001847103fe01ac066807b003e01be11b806e80f712bc1b2859d0b46161402b840707f2129c22983f10dd101be37d85e080d712bc001863107f2162c49d801f0df608dc322404b8d9a011c348804b040601ea025c36500961e5c3f583ff0346090406687df092e1c1a025c4c306ca03342fc8957068a190c1fc859500ae129c34e404786ca000c03780d709aa011c035848d0106199406689390b0e087c2d284530a5a1e54382804b0492079c26487e68107195c2468365127216742c2851307fe18ba035c67f008f000c03784d501ae0d9403580cb008e1994066858708a6020c04384c90db9021e2c485f2810719941b2858708a6033410d85f3129a01fe0b686c8808f01bc00180d700d6032c26a807f019a020c0438739008e1b5a043c5890bc5020e06683650a3a161c2ce84530b0a0fe426485de80ff032c043807f02f6020c39c4087843601fc0668087012204040b68666810f155c3738579010715dc1fc407f84360d9424780cd08da1474071812b0b3a16141fc86170bbe0fdc319406b80d601fc06687330b12032c3bb407f80fe0334065873f0dc2011e023898280ff162403dc0cd0bf101ae247806b0cca20d42a880cd03ce042c399824b0a1e2082035c07b069601ac1fc81a30b2e032c29687790492079c3a4407b8cd601ec04881010da226ac090807280f7033410a87350dde079c23581a3017101be3368003022e18c4348868b07f201962c5893b0a3a1962030c0030ced017e3cc81590f69014600180510cc61314001863b06d20aec2cb852d01c21892028c2f70006107a026c48f00061204331804d00e60ffc10a81e506d21e7c24e404d834618ea025c1a30cf1011e263836507f216542cb80570a5a129c02385fb01c217fa023c04d0c0901162c481970bc100fe1a3805d015100f624086ec8073000c39e403189b206bc489402f80061b0a013c2e106d2153a010c50f083d006600c866d00e619642d885b3091e253423584530382092c0f5861d07ee011412f40198c06115c170832b06ca0db433686590b6216cc2478941016a089c235808d04960e6c2ca83530a3e14dc0f081eb00ae152c0d980a90c3a0df4176804d008a09bc14a87ec802703342f2400d88a6115c4a687f8801705643d340038006158400680030016004c4b381a70d19004e4b38387070a0afc19a833d0d9e2644352817d0bea18fc03980050d32100c12a8097014223ba006c01900061be4001896700160dec009817d001a058200cc0030df20064001838506160304109896700e6004c0be81b701d617e200cc01902fa000c1c2864106160c7c19e80c1017e1b4c109868f000a070c0ca80ec8033000c4b3400b8006259c001856100161a342f3868f00060e0431889a9070e1be434582bf07fe1a0434583cd097a19b4247807300720084052811a80271a34348817d002604b437c810680270e14185833502260302005c0030ac2002c2fa8103001617d42fb8003070a0c2c19a80c100e6084c0db85f88017002c00186f9001b01cc063819d0c21002e001838705b6002c1c28335059e0afc006818501f601cc1b480af01d61b42007c69b02e21a62005c003070a0cd403986cd0d920094365400988ae0da423d81148007002c2d683410026003c1ba8009099e000c00c82de8007003c0018013001616b400484cf009a012c140858903c6011c13689590476034402f401d84fe14d43e240098026000c254837b00120532005c00b0006179a009c0130006002c0f180310bcd004e001800b0952133c16d80090b5a1c3c36d871301aa009a005c03f001e002c0ec810d0971002e005802f000600fc3188133013e003c254803d0f1a007424e858b00fe146c49d8013016e0224345869100e619b4072806501560b8405a841b08e207fc10784a501760a240d9840b00da082c15e80f900a9004e00184a9005e00fc34586910d06004c301403f801e027c006802f0016000c2548631007a0cfc17b82930d1600fc348403d805e134201cc68b0cda1a040628072805f03540058003099e12a4348868d00de01ca006c2d70009002e34780038006003c268800b0b5a16244ac80610af60d2c11d81e3005e003416f826d009a012c140805e801b000c041800b8016000c268800d001e12a40e3803d05ee0cfc002826d05ae0a0425b81410d9a17e433f86a901be079424780a30cd603dc229817700e5002e00686d28007133c006800b06820ddc354800f00a216b4001843b05aa13fc01c800912b201ec11d8087104a14e43b640878696021c3d189291029021e29c861480f720e440b8827017a2072005c00f001625ec002406b8f4614e439f400b8016133c00686150a72069a005c4cf001a20e439b80c700161dea019c49104210036019800d00f601861ba800f0682134414980198af6082418883190636006202ec1c9010d006600c806b00c2017413083f3089e1144043c13b091101ee01985ad001e003404382df0502011c025804d04da078c268807b04060d2c11d805f868215ec04782090726) (q (ReplayFast.packedGroup 6 0x400480910b120f8c08080868013001c0008012800f19b4000c0070002190a003c0070012032c00085fc800f002410d800700020244007801480330afc1e5844a802b0404041400f8b12001a004c0010c61001e00080030902177a000c003002a005c0008007001e00fc04881010d221b44039866b03ce26ac004400f807e07f404a8435085a255c1a28305015202644c5802d00a60be402086a903da1a72003c003002a00041b2800f000e006410d80cb0bfe18442c381b700410066001801700321d72003c00f0006005426980170002123c1b2800b13160f8c0488213047204040c1818f003a01cc19081b70cce147401480070b3900761b2801d0b3a168c2c2805708ca0fec22482bf06fa05e419587fa801f000c00a80170002257400780450436032c03981b70c210116301822f0089003e00081fd012a10d42168957068a0c14054895d0132000c00a801713160f8c016821300a60be4020804500e606dc00781ed0d490116083868c8083063420940158002162400a803f8c2a032c34840158002082421a803f0b120d1c4ab823b001600542ff80cb0cb100562578209086a0d1c1b282290a3a16744a8858506ae119422983fb099212240e581b302b611040ab8040800f0afc2c28167089100060008007019a1a42003c5f90003012c003832d008a0004257848f06ca002c066806506ae11942af845307f616c42d986590d0611b4114851d05a201a42cc85a30d0a01c415f8057119a1a0412c810700e61a3417083df00ea011c13280bf0652026c058804e800f011400084af06ca002c00a835708ca157c22983fb0bce086c1cf85e30b4e17ac0af82d100d2168c2f6807100ae23342f482d904b201cc0db85f507be011c05f817f063202c40038328808f060c0c78446802b12bc2c5893b002901160008045047212bc0058003019a030427186450cb214744d9859d0b3e134c2c2851506ae03bc22980b10c3901160008239095e002c00180c109c600542ce858506ae157c22980470b9e1c240348044808f08e42f085e31366065c2698059016206aa022c0c10b9a019c2c040158a3a178a000c04b046e005404e84af0016000c05f80c100c6084c066864502b2000402284d30d1a160c083859d0b0a23d41ab855f0142114c34188df09e62602022c5b10b6602740608213017e01b404c84af091e0bdc23881ff00e60114342807700d21a0c0f6826b0d01011625783650006105c2bf81b90b3a0b142c283b70d01005611b8015013a02fc060806300da084c00184d3095e0d942f385f50bc2065c23482a902b2070c48984e90b3a16840d5845312a2142423081fb02b605cc1848092802b07fc04e8471085a02640608213017e01b403184af091e179c2f0804502b2000400a85ed0063105c18a857e802b16a405f807700d217ac0f6826b0bd1002e00180470d8a011c00580030d8d002e023800300161354018876f0ffe005429c8828802b000c17b881f06d2031c3958203099200543324031808e00c4030403980061f52018c04d008e002c0018117006200e402885390eb9014600188010c6200342ae83ff0aee050a01cc047000618ec0268209008e002c00184d5022e00c411780390346080c4c18435047601444678149123d00e6026800305ee011c08b820300f500c6001875900be086c01c80310ee206dc09c876703ce25743a2403185ee1d9c1b482bb0b1624ec101803080f3000c381405f80061d42026c00b0097000c00f40318a3a1d12005c0470006002c04880310ffe16241f181011052084c0db881e8063002c04880470b12262c1f181010426012c018823700f201340394031808e002c2c4809102020f8c109804b13160044018404b80061f543f081b70fc500c625680470006012c3b9803101fa06dc02f404d86d212b4246800300fe16742c2804c80ff12b428e87cb0b361f22026c2bb07321e72005c04700061b0400180470cee000c08b8047001601340018689046e00f400181a300fe1cb40df87ca80ff0bec09c404d8016000c08b84d5008e012c10d808d011208e406184e300da2464026807f01f9023600186ed0c561e7423481f3023d022604e80bf00da012c001804d0d8601fe0f98138809b086c39686f308d20472025c0030c621eb41ff815903321bec2ce850702d1002e17b8003022e011c025800b046e013403dc07b0f86162c114810e8017011c001811705ee012c26a807f0472138c0448773043606fc48c800b0f25022631887ad13661f0a03fc0470006045c17b804b013a030405f821300da01bc37d840f0b3a16842c2850900f61dcc0ba8159090101ee31881090ff101be001864c8097000c37687230e1a0ffc1b484650b1624ec0af86fb0dee08dc37940478096011c215868e8097011c36980470d96011c33e8003022e1354023806f0122262c1f18641020201b4008893300fe05ac03c818f00f6068c491840d009501fe34781a312260564329407b8ffa0b243fb406f808e01ae2fb80cd0d1d012e32980790d65011e023804b00d601bc101895712ba0d1403d81450d16032c3ba81b70ed101ee1b283e3046e084c03f87d7100e1ebc166849280df01ac34580cd0be501ae02580470006135403583650406255c4ae834500de01ec06580890eaa1d3c3a6845702b902261f18087842601cc0db867a80f7) (ReplayFast.packedGroup 4 0x1c005801f09621a2200fc209086a0d1c4c1805d05ee007c2468003083e0da401080b50cc614742c3859d08a625441d040218006183200fc48d06e2000c31885d30f861d643fc851d016a0da42ce89510b0a009c019855f093a101c1db83e700b603cc3f7401d8406003a008c589001f008400780010016000c00a80f1003a12040b582f7096211cc212800300e6007c33182e106d20c9c236815f03ca022c0df8587029e16742cf8545033e114c22c85850a2a0f8410380b10a26075406080bf02c600ac00880f51229008e03481bd0ab2019c19b40218002003c00a8003003a1204004c4b1000619340048662802b000400a401f8006008a007c00f000608dc00f400f8002000c33b80010016000c00a80e90026003c00f4013800600f2007c003025211c40ff82f7001e007403780730026000c2df8159013a12c404c848d00c602fc03680310d5a073403480810d4204dc1ca81dd0b1606cc06940138962004a007c09d035600740018123006e07fc31281ef001e1a5402a803b11c1007600185f0802b000c3444013813a0c9c1b4815900c6243c05180a701b6235c22982010009003e0ff847107be0d0c23181c1039200d444d885d024a224a004c197037d001e128821b0eb1000600380090002032c30040098012000433f4009800e))) (q (q (ReplayFast.packedGroup 3 0x11a40068007008602d42ae80090fe202b42ce8187129a096c12c87ad0b0a117c3f78143010a0cbc1fd821d07960464222401180960016001800f002e0004002809107c60404109800902da0004007802e80131234001880100fa1fe2002c3790006003c00b848d000200540178469003a004417d80f1031a09fc009859d0b3e16942c285530a2a14b41ca8249032a05bc2de85f10d42198c00480dd04b2032401183cb000a2682008c2370021007600e821b02d900760018079004a1f82008c001001e000c00b8015005e03a4009827f0b4a14b400185f1000607cc0948248801f000400186770022007400780030002) (ReplayFast.packedGroup 2 0x12441b081e700520064179400987c6084c4c5806d012212ec11c83cf03fa02644ab80a9068a19f42e585c90ca6014c24881590062012403b86b2800f0004347400580d60006002800300021b1a002c0030002003c00280070eba14e4306400780220014001800f09a6005c000800b0baa200431880390eb2)) (q (ReplayFast.packedGroup 1 0x1400086c4800b001400086d2800b0004003842b000e000432080050016000c2c4809113160f8c2698101001208dc00d8213097619f403986cf0cd2) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14609 : (runProg 6 (evenMask 217) (s14609,get4 s14609 0) p14609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h78 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14609 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5780 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1448,Z2750,(R (R (R Z4773 u8 8) u72 72) u93 93)⟩,⟨⟨(R u1 Z414 1),Z6420,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1882,Z3078,(R (R (R Z4859 u8 8) u72 72) u96 96)⟩,⟨⟨Z985,Z7406,Z985,Z985⟩,(R u43 Z2225 43),Z3517,(R Z5005 u93 93)⟩,⟨Z1181,(R Z2482 u110 110),Z3861,(R Z5339 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z5859 u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1581,(R Z2837 u127 127),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R u16 Z576 16),Z6492,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u70 Z1973 70),Z3232,(R (R Z4878 u8 8) u72 72)⟩,⟨⟨Z1002,Z7678,Z1002,Z1002⟩,(R u43 Z2243 43),Z3613,Z5037⟩,⟨Z1214,(R u113 Z2521 113),Z3884,(R (R Z5502 u86 86) u127 127)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6118,(R Z166 u8 8),(R Z166 u8 8)⟩,(R u16 Z1635 16),Z2884,(R (R (R (R Z4811 u8 8) u72 72) u86 86) u126 126)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z6696,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z2050,Z3277,(R (R Z4894 u8 8) u72 72)⟩,⟨Z1028,(R u107 Z2275 107),Z3682,(R Z5247 u93 93)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R u49 Z2579 49),(R (R Z4034 u8 8) u72 72),(R (R Z5662 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z6312,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1781,(R u90 Z2987 90),(R (R Z4843 u8 8) u72 72)⟩,⟨⟨Z883,Z6819,Z883,Z883⟩,(R u45 (R u43 Z2103 43) 45),Z3357,(R Z4936 u127 127)⟩,⟨Z1096,(R u45 Z2330 45),Z3762,(R Z5283 u126 126)⟩,⟨Z1413,Z2672,(R (R Z4737 u8 8) u72 72),(R Z5738 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5784 u96 96) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u90 Z1455 90),(R (R Z2786 u86 86) u126 126),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u43 Z519 43),Z6434,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1890,Z3102,(R (R (R Z4863 u8 8) u72 72) u96 96)⟩,⟨⟨Z990,Z7430,Z990,Z990⟩,(R u107 Z2229 107),Z3540,(R Z5013 u96 96)⟩,⟨Z1188,(R u49 Z2490 49),Z3868,Z5405⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5863,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1585,Z2864,(R (R (R Z4797 u8 8) u72 72) u126 126)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z6540,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,Z2006,Z3264,(R (R (R Z4882 u8 8) u72 72) u127 127)⟩,⟨⟨Z1006,Z7799,Z1006,Z1006⟩,(R u43 Z2247 43),Z3617,(R Z5046 u127 127)⟩,⟨Z1234,(R u49 Z2529 49),(R (R Z3976 u8 8) u72 72),(R Z5537 u93 93)⟩⟩,⟨⟨⟨Z181,Z6168,Z181,Z181⟩,(R Z1647 u30 30),Z2890,(R (R Z4819 u8 8) u72 72)⟩,⟨⟨(R u16 Z784 16),(R Z6751 u74 74),(R u16 Z784 16),(R u16 Z784 16)⟩,Z2057,Z3281,(R (R Z4898 u8 8) u72 72)⟩,⟨Z1034,(R u45 Z2298 45),Z3712,(R Z5257 u127 127)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R u113 Z2617 113),(R (R (R Z4042 u8 8) u72 72) u126 126),Z5688⟩⟩,⟨⟨⟨(R u78 (R u70 Z291 70) 78),Z6356,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,(R u43 Z1792 43),(R u43 Z3005 43),(R (R (R Z4847 u8 8) u72 72) u126 126)⟩,⟨⟨(R Z908 u26 26),Z6844,(R Z908 u26 26),(R Z908 u26 26)⟩,(R u109 (R u107 Z2141 107) 109),Z3460,(R Z4957 u86 86)⟩,⟨(R (R Z1119 u6 6) u30 30),(R u45 Z2335 45),Z3794,Z5299⟩,⟨Z1421,(R u49 Z2688 49),(R (R Z4742 u8 8) u72 72),(R (R Z5749 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5788 u96 96) u126 126) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1490 u30 30),Z2797,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u107 Z545 107),Z6448,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u109 Z1931 109),(R u45 Z3121 45),(R (R (R (R Z4867 u8 8) u72 72) u96 96) u127 127)⟩,⟨⟨Z994,Z7570,Z994,Z994⟩,(R u107 Z2234 107),Z3572,(R (R Z5019 u96 96) u126 126)⟩,⟨Z1196,(R u49 Z2505 49),Z3876,(R Z5426 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5867 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1590,Z2873,(R (R (R (R Z4803 u8 8) u72 72) u86 86) u96 96)⟩,⟨⟨(R Z616 u80 80),Z6604,(R Z616 u80 80),(R Z616 u80 80)⟩,Z2020,Z3268,(R (R Z4886 u8 8) u72 72)⟩,⟨Z1018,(R u43 Z2251 43),Z3633,(R Z5052 u126 126)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u96 96),(R u113 Z2551 113),(R (R (R Z4010 u8 8) u72 72) u96 96),(R (R Z5549 u96 96) u126 126)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6196 u74 74),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2937 113),(R (R Z4823 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6788,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2078,(R (R (R Z3312 u96 96) u126 126) u127 127),(R (R (R Z4902 u8 8) u72 72) u127 127)⟩,⟨Z1039,(R u45 Z2311 45),Z3722,(R Z5263 u93 93)⟩,⟨Z1365,Z2647,Z4104,(R (R Z5708 u93 93) u96 96)⟩⟩,⟨⟨⟨Z340,Z6388,Z340,Z340⟩,Z1850,(R u107 Z3035 107),(R (R (R Z4851 u8 8) u72 72) u93 93)⟩,⟨⟨Z957,(R Z7215 u74 74),Z957,Z957⟩,Z2178,Z3489,Z4971⟩,⟨Z1165,(R u45 (R u43 Z2394 43) 45),Z3826,Z5304⟩,⟨Z1431,(R u113 Z2714 113),(R (R Z4746 u8 8) u72 72),(R Z5763 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z5825,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1575,Z2817,(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R u107 Z554 107),Z6472,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1964,(R Z3180 u30 30),(R (R Z4873 u8 8) u72 72)⟩,⟨⟨Z998,Z7611,Z998,Z998⟩,(R u107 Z2239 107),Z3585,Z5032⟩,⟨Z1205,(R u113 Z2514 113),Z3880,(R Z5494 u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5872 u126 126) u127 127),Z141,Z141⟩,(R (R (R Z1620 u93 93) u96 96) u127 127),Z2879,(R (R (R Z4807 u8 8) u72 72) u86 86)⟩,⟨⟨(R u16 Z732 16),Z6620,(R u16 Z732 16),(R u16 Z732 16)⟩,Z2043,Z3273,(R (R Z4890 u8 8) u72 72)⟩,⟨Z1022,(R u107 Z2271 107),Z3672,(R Z5210 u86 86)⟩,⟨(R u90 Z1283 90),(R u113 Z2556 113),(R (R Z4026 u8 8) u72 72),Z5578⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6296,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1768,Z2963,(R (R (R Z4839 u8 8) u72 72) u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6808,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2087,(R (R Z3316 u96 96) u126 126),(R Z4926 u93 93)⟩,⟨Z1044,(R u109 Z2322 109),Z3756,(R Z5272 u96 96)⟩,⟨Z1397,Z2652,(R Z4702 u126 126),(R (R Z5714 u93 93) u96 96)⟩⟩,⟨⟨⟨Z346,Z6406,Z346,Z346⟩,Z1862,Z3073,(R (R (R Z4855 u8 8) u72 72) u93 93)⟩,⟨⟨Z962,(R Z7253 u74 74),Z962,Z962⟩,(R (R Z2206 u74 74) u110 110),Z3496,Z4999⟩,⟨Z1176,(R u109 (R u107 Z2421 107) 109),Z3854,(R Z5311 u127 127)⟩,⟨(R Z1439 u26 26),Z2731,(R (R (R Z4750 u8 8) u72 72) u127 127),(R Z5774 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5781 u96 96) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1449,Z2754,(R (R (R Z4774 u8 8) u72 72) u96 96)⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z6422,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,Z1885,Z3096,(R (R (R Z4860 u8 8) u72 72) u96 96)⟩,⟨⟨Z986,Z7415,Z986,Z986⟩,(R u107 Z2226 107),Z3519,(R Z5007 u93 93)⟩,⟨Z1182,(R (R Z2483 u80 80) u110 110),Z3862,(R Z5352 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5860 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1582,(R Z2838 u127 127),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R u16 Z577 16),Z6504,(R u16 Z577 16),(R u16 Z577 16)⟩,(R u70 Z1982 70),Z3234,(R (R Z4879 u8 8) u72 72)⟩,⟨⟨Z1003,Z7686,Z1003,Z1003⟩,(R u43 Z2244 43),Z3614,Z5042⟩,⟨Z1216,Z2522,Z3885,(R (R Z5507 u86 86) u127 127)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6124,(R Z167 u8 8),(R Z167 u8 8)⟩,(R u16 Z1642 16),Z2886,(R (R (R (R Z4812 u8 8) u72 72) u86 86) u127 127)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z6700,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z2052,Z3278,(R (R Z4895 u8 8) u72 72)⟩,⟨Z1031,(R u107 Z2276 107),Z3684,(R Z5248 u96 96)⟩,⟨(R u90 Z1342 90),(R u49 Z2588 49),(R (R Z4036 u8 8) u72 72),(R Z5667 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6320,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1782,(R u90 Z2988 90),(R (R Z4844 u8 8) u72 72)⟩,⟨⟨(R Z904 u26 26),Z6824,(R Z904 u26 26),(R Z904 u26 26)⟩,(R u109 (R u107 Z2129 107) 109),Z3413,(R Z4942 u96 96)⟩,⟨Z1099,(R u45 Z2331 45),Z3763,(R Z5290 u126 126)⟩,⟨Z1418,Z2674,(R (R Z4739 u8 8) u72 72),(R Z5744 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5785 u96 96) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1487 u30 30),Z2787,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R u43 Z522 43),Z6438,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u45 Z1892 45),Z3103,(R (R (R Z4864 u8 8) u72 72) u96 96)⟩,⟨⟨Z991,Z7464,Z991,Z991⟩,(R u107 Z2230 107),Z3546,(R Z5015 u96 96)⟩,⟨Z1191,(R u49 Z2491 49),Z3873,(R Z5410 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5864 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1586,Z2865,(R (R (R Z4799 u8 8) u72 72) u86 86)⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z6556,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z2015,Z3265,(R (R Z4883 u8 8) u72 72)⟩,⟨⟨Z1008,Z7808,Z1008,Z1008⟩,(R u43 Z2248 43),Z3618,Z5047⟩,⟨(R (R (R Z1248 u72 72) u86 86) u96 96),(R u49 Z2531 49),(R (R Z3984 u8 8) u72 72),(R Z5545 u96 96)⟩⟩,⟨⟨⟨Z182,(R Z6182 u74 74),Z182,Z182⟩,(R u49 (R u1 Z1688 1) 49),Z2891,(R (R Z4820 u8 8) u72 72)⟩,⟨⟨(R u16 Z787 16),(R Z6760 u74 74),(R u16 Z787 16),(R u16 Z787 16)⟩,Z2060,Z3283,(R (R (R Z4899 u8 8) u72 72) u126 126)⟩,⟨Z1036,(R u45 Z2300 45),Z3713,(R (R Z5258 u93 93) u96 96)⟩,⟨(R u90 (R Z1357 u74 74) 90),Z2628,(R (R (R Z4044 u8 8) u72 72) u126 126),Z5699⟩⟩,⟨⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z6364,(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,(R u107 Z1815 107),(R u43 Z3009 43),(R (R (R Z4848 u8 8) u72 72) u127 127)⟩,⟨⟨(R Z932 u86 86),Z6859,(R Z932 u86 86),(R Z932 u86 86)⟩,Z2175,Z3465,(R Z4958 u86 86)⟩,⟨Z1148,(R u45 Z2337 45),Z3799,(R Z5301 u126 126)⟩,⟨Z1422,(R u113 Z2708 113),(R (R Z4743 u8 8) u72 72),(R (R Z5751 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5804,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1572,Z2802,(R (R (R Z4782 u8 8) u72 72) u126 126)⟩,⟨⟨(R u107 Z547 107),Z6454,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1943,(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R Z4870 u8 8) u72 72)⟩,⟨⟨Z995,Z7577,Z995,Z995⟩,(R u107 Z2235 107),Z3574,(R (R Z5020 u96 96) u127 127)⟩,⟨Z1198,(R u113 Z2507 113),Z3877,(R Z5449 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5868 u126 126) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1591,Z2875,(R (R (R Z4804 u8 8) u72 72) u86 86)⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z6608,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,Z2021,Z3270,(R (R (R Z4887 u8 8) u72 72) u126 126)⟩,⟨Z1019,(R u43 Z2252 43),Z3653,(R Z5053 u127 127)⟩,⟨Z1254,(R u113 Z2552 113),(R (R (R Z4012 u8 8) u72 72) u96 96),(R (R Z5550 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z6204 u74 74),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1731,Z2946,(R (R (R Z4824 u8 8) u72 72) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6794,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2080,(R (R (R Z3313 u96 96) u126 126) u127 127),(R (R (R (R Z4903 u8 8) u72 72) u126 126) u127 127)⟩,⟨Z1040,(R u45 Z2312 45),Z3733,(R Z5264 u93 93)⟩,⟨Z1383,Z2648,(R Z4569 u96 96),(R (R Z5711 u93 93) u96 96)⟩⟩,⟨⟨⟨Z341,Z6396,Z341,Z341⟩,Z1853,Z3052,(R (R (R Z4852 u8 8) u72 72) u93 93)⟩,⟨⟨Z958,(R Z7217 u74 74),Z958,Z958⟩,(R Z2202 u110 110),Z3491,Z4974⟩,⟨Z1169,(R u45 (R u43 Z2395 43) 45),Z3829,(R Z5306 u127 127)⟩,⟨Z1432,(R u113 Z2718 113),(R (R Z4747 u8 8) u72 72),(R Z5764 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5834 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1576,Z2820,(R (R (R Z4788 u8 8) u72 72) u93 93)⟩,⟨⟨(R u107 Z556 107),Z6474,(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z1965 u6 6),(R Z3181 u30 30),(R (R (R Z4874 u8 8) u72 72) u126 126)⟩,⟨⟨Z999,Z7648,Z999,Z999⟩,(R u107 Z2240 107),Z3589,(R Z5034 u126 126)⟩,⟨Z1206,(R u113 Z2516 113),Z3881,(R Z5499 u86 86)⟩⟩,⟨⟨⟨Z161,Z5978,Z161,Z161⟩,(R (R (R Z1621 u93 93) u96 96) u127 127),Z2880,(R (R (R Z4808 u8 8) u72 72) u86 86)⟩,⟨⟨Z750,Z6624,Z750,Z750⟩,Z2046,Z3274,(R (R Z4891 u8 8) u72 72)⟩,⟨Z1025,(R u107 Z2272 107),Z3675,(R Z5216 u86 86)⟩,⟨(R Z1306 u93 93),(R u113 Z2557 113),(R (R Z4028 u8 8) u72 72),(R Z5580 u127 127)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6298,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1774,(R Z2971 u26 26),(R (R Z4840 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6813,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2089,Z3322,(R Z4927 u96 96)⟩,⟨Z1065,(R u109 Z2323 109),Z3758,(R Z5273 u96 96)⟩,⟨Z1409,Z2659,(R (R Z4730 u126 126) u127 127),(R (R (R Z5715 u93 93) u96 96) u126 126)⟩⟩,⟨⟨⟨(R Z347 u72 72),Z6410,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1875,Z3074,(R (R (R Z4856 u8 8) u72 72) u93 93)⟩,⟨⟨Z967,(R Z7268 u74 74),Z967,Z967⟩,(R u43 Z2212 43),Z3498,(R Z5001 u127 127)⟩,⟨Z1177,Z2435,Z3858,(R (R Z5312 u126 126) u127 127)⟩,⟨(R u90 Z1441 90),Z2734,(R (R Z4768 u8 8) u72 72),(R Z5776 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5782 u96 96) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u90 Z1453 90),(R (R Z2782 u86 86) u126 126),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z6426,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1887,Z3099,(R (R (R Z4861 u8 8) u72 72) u96 96)⟩,⟨⟨Z988,Z7426,Z988,Z988⟩,(R u107 Z2227 107),Z3521,(R Z5008 u93 93)⟩,⟨Z1183,(R (R Z2484 u80 80) u110 110),Z3863,(R Z5362 u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5861 u127 127),Z88,Z88⟩,Z1583,Z2840,(R (R Z4794 u8 8) u72 72)⟩,⟨⟨Z579,Z6532,Z579,Z579⟩,(R u70 Z1985 70),Z3235,(R (R Z4880 u8 8) u72 72)⟩,⟨⟨Z1004,Z7744,Z1004,Z1004⟩,(R u43 Z2245 43),Z3615,Z5043⟩,⟨Z1219,(R u49 Z2524 49),Z3886,(R (R (R Z5508 u86 86) u126 126) u127 127)⟩⟩,⟨⟨⟨Z175,Z6140,Z175,Z175⟩,(R u16 Z1644 16),Z2887,(R (R (R Z4816 u8 8) u72 72) u96 96)⟩,⟨⟨(R Z776 u77 77),Z6708,(R Z776 u77 77),(R Z776 u77 77)⟩,Z2054,Z3279,(R (R (R Z4896 u8 8) u72 72) u126 126)⟩,⟨Z1032,(R u107 Z2277 107),Z3708,Z5253⟩,⟨(R u94 (R u90 Z1344 90) 94),(R u113 Z2605 113),(R (R Z4037 u8 8) u72 72),(R Z5669 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6348,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1784,(R u90 Z2992 90),(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R Z905 u26 26),Z6825,(R Z905 u26 26),(R Z905 u26 26)⟩,(R u109 (R u107 Z2139 107) 109),Z3417,Z4946⟩,⟨Z1102,(R u45 Z2332 45),Z3767,(R Z5296 u126 126)⟩,⟨Z1419,Z2675,(R (R (R Z4740 u8 8) u72 72) u93 93),(R (R Z5746 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5786 u96 96) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1488 u30 30),Z2795,(R (R Z4779 u8 8) u72 72)⟩,⟨⟨(R u43 Z531 43),Z6442,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1913,(R u45 Z3108 45),(R (R (R Z4865 u8 8) u72 72) u96 96)⟩,⟨⟨Z992,Z7507,Z992,Z992⟩,(R u107 Z2232 107),Z3553,(R Z5016 u96 96)⟩,⟨Z1192,(R u49 Z2495 49),Z3874,(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5865 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1587,Z2866,(R (R (R Z4801 u8 8) u72 72) u86 86)⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z6564,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z2017,Z3266,(R (R Z4884 u8 8) u72 72)⟩,⟨Z1009,(R u43 Z2249 43),Z3619,Z5048⟩,⟨(R (R Z1249 u86 86) u96 96),(R u49 Z2532 49),(R (R (R Z3992 u8 8) u72 72) u86 86),(R Z5546 u96 96)⟩⟩,⟨⟨⟨Z187,(R Z6184 u74 74),Z187,Z187⟩,(R u49 (R u1 Z1697 1) 49),(R u49 Z2902 49),(R (R Z4821 u8 8) u72 72)⟩,⟨⟨(R u16 Z796 16),Z6779,(R u16 Z796 16),(R u16 Z796 16)⟩,Z2066,Z3284,(R (R (R Z4900 u8 8) u72 72) u127 127)⟩,⟨Z1037,(R u45 Z2306 45),Z3716,(R Z5259 u93 93)⟩,⟨Z1360,Z2645,(R Z4082 u96 96),(R Z5701 u127 127)⟩⟩,⟨⟨⟨Z300,Z6372,Z300,Z300⟩,Z1837,(R u43 Z3018 43),(R (R (R (R Z4849 u8 8) u72 72) u93 93) u96 96)⟩,⟨⟨Z936,Z6865,Z936,Z936⟩,Z2176,Z3471,(R Z4961 u86 86)⟩,⟨Z1154,(R u45 (R u43 Z2383 43) 45),Z3800,(R Z5302 u127 127)⟩,⟨Z1423,(R u113 Z2712 113),(R (R Z4744 u8 8) u72 72),(R Z5753 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5815 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1573,Z2805,(R (R (R Z4783 u8 8) u72 72) u127 127)⟩,⟨⟨(R u107 Z548 107),Z6456,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1944,Z3169,(R (R Z4871 u8 8) u72 72)⟩,⟨⟨Z996,Z7592,Z996,Z996⟩,(R u107 Z2236 107),Z3575,Z5023⟩,⟨Z1201,(R u113 Z2510 113),Z3878,(R (R Z5460 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5870 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1592,Z2877,(R (R (R Z4805 u8 8) u72 72) u86 86)⟩,⟨⟨(R u45 Z634 45),Z6612,(R u45 Z634 45),(R u45 Z634 45)⟩,Z2022,Z3271,(R (R (R Z4888 u8 8) u72 72) u127 127)⟩,⟨Z1020,(R u107 Z2269 107),Z3654,(R Z5055 u127 127)⟩,⟨(R Z1276 u26 26),(R u113 Z2553 113),(R (R Z4014 u8 8) u72 72),Z5572⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z6220 u74 74),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1742,Z2952,(R (R (R Z4825 u8 8) u72 72) u127 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6801,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2083,(R (R (R Z3314 u96 96) u126 126) u127 127),(R Z4922 u86 86)⟩,⟨Z1041,(R u109 Z2319 109),Z3735,(R Z5265 u93 93)⟩,⟨Z1385,Z2650,(R Z4570 u96 96),(R (R Z5712 u93 93) u96 96)⟩⟩,⟨⟨⟨Z343,Z6400,Z343,Z343⟩,Z1856,Z3067,(R (R (R Z4853 u8 8) u72 72) u93 93)⟩,⟨⟨Z959,(R Z7226 u74 74),Z959,Z959⟩,(R (R Z2203 u74 74) u110 110),Z3493,Z4994⟩,⟨Z1172,(R u109 (R u107 Z2409 107) 109),Z3830,Z5307⟩,⟨(R Z1434 u26 26),(R u113 Z2725 113),(R (R Z4748 u8 8) u72 72),(R (R Z5766 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z5852 u126 126) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1578,Z2823,(R (R (R Z4789 u8 8) u72 72) u96 96)⟩,⟨⟨(R u107 Z557 107),Z6484,(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z1967 u6 6),(R Z3182 u30 30),(R (R (R Z4875 u8 8) u72 72) u127 127)⟩,⟨⟨Z1000,Z7663,Z1000,Z1000⟩,(R u107 Z2241 107),Z3591,(R Z5035 u127 127)⟩,⟨Z1210,(R u113 Z2517 113),Z3882,(R Z5500 u86 86)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6000,(R Z162 u8 8),(R Z162 u8 8)⟩,(R (R (R Z1622 u93 93) u96 96) u127 127),Z2881,(R (R (R Z4809 u8 8) u72 72) u86 86)⟩,⟨⟨Z767,Z6628,Z767,Z767⟩,Z2048,Z3275,(R (R (R Z4892 u8 8) u72 72) u126 126)⟩,⟨Z1026,(R u107 Z2273 107),Z3677,(R Z5217 u86 86)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R u113 Z2558 113),(R (R Z4030 u8 8) u72 72),(R (R Z5653 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z6302,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1779,(R u90 Z2976 90),(R (R Z4841 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6815,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2092,Z3326,Z4933⟩,⟨(R (R Z1089 u86 86) u93 93),(R u109 Z2325 109),Z3759,(R Z5274 u96 96)⟩,⟨Z1410,Z2665,(R (R Z4734 u8 8) u72 72),(R (R (R Z5716 u93 93) u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z350 u72 72),Z6412,(R Z350 u72 72),(R Z350 u72 72)⟩,Z1876,Z3075,(R (R (R (R Z4857 u8 8) u72 72) u93 93) u126 126)⟩,⟨⟨Z980,(R Z7274 u74 74),Z980,Z980⟩,(R u43 Z2213 43),Z3500,(R (R Z5002 u93 93) u96 96)⟩,⟨Z1179,Z2456,Z3859,Z5328⟩,⟨(R u90 Z1442 90),Z2748,(R (R (R Z4769 u8 8) u72 72) u86 86),(R (R Z5777 u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5783 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u90 Z1454 90),(R (R Z2784 u86 86) u126 126),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z6430,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,Z1888,Z3101,(R (R (R Z4862 u8 8) u72 72) u96 96)⟩,⟨⟨Z989,Z7429,Z989,Z989⟩,(R u107 Z2228 107),Z3528,(R (R Z5011 u93 93) u127 127)⟩,⟨Z1185,(R (R Z2485 u80 80) u110 110),Z3866,(R (R Z5372 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5862 u126 126) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1584,Z2852,(R (R Z4795 u8 8) u72 72)⟩,⟨⟨(R u16 Z582 16),Z6537,(R u16 Z582 16),(R u16 Z582 16)⟩,(R u70 Z1988 70),Z3236,(R (R (R Z4881 u8 8) u72 72) u126 126)⟩,⟨⟨Z1005,Z7750,Z1005,Z1005⟩,(R u43 Z2246 43),Z3616,Z5044⟩,⟨(R Z1222 u8 8),(R u49 Z2526 49),(R (R Z3974 u8 8) u72 72),Z5527⟩⟩,⟨⟨⟨Z176,Z6160,Z176,Z176⟩,(R u16 Z1645 16),Z2889,(R (R Z4818 u8 8) u72 72)⟩,⟨⟨(R u16 Z783 16),Z6712,(R u16 Z783 16),(R u16 Z783 16)⟩,Z2055,Z3280,(R (R (R Z4897 u8 8) u72 72) u127 127)⟩,⟨Z1033,(R u107 Z2278 107),Z3710,Z5255⟩,⟨(R u94 (R u90 Z1346 90) 94),(R u113 Z2616 113),(R (R Z4039 u8 8) u72 72),(R (R Z5671 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z6350,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,(R u43 Z1789 43),Z2999,(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R Z907 u26 26),Z6840,(R Z907 u26 26),(R Z907 u26 26)⟩,(R u109 (R u107 Z2140 107) 109),Z3418,(R Z4954 u86 86)⟩,⟨Z1108,(R u45 Z2334 45),Z3769,Z5298⟩,⟨Z1420,(R u49 Z2687 49),(R (R (R Z4741 u8 8) u72 72) u96 96),(R Z5747 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5787 u96 96) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1489 u30 30),Z2796,(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R u107 Z542 107),Z6446,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u109 Z1918 109),(R u45 Z3115 45),(R (R (R (R Z4866 u8 8) u72 72) u96 96) u126 126)⟩,⟨⟨Z993,Z7568,Z993,Z993⟩,(R u107 Z2233 107),Z3555,(R Z5018 u96 96)⟩,⟨Z1194,(R u49 Z2496 49),Z3875,(R (R Z5417 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5866 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1588,Z2872,(R (R (R (R Z4802 u8 8) u72 72) u86 86) u93 93)⟩,⟨⟨(R Z615 u74 74),Z6568,(R Z615 u74 74),(R Z615 u74 74)⟩,Z2018,Z3267,(R (R Z4885 u8 8) u72 72)⟩,⟨Z1016,(R u43 Z2250 43),Z3620,(R Z5050 u127 127)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u96 96),(R u113 Z2549 113),(R (R Z4002 u8 8) u72 72),(R Z5547 u96 96)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6188 u74 74),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2924 113),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z6781,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,Z2077,Z3307,(R (R (R Z4901 u8 8) u72 72) u126 126)⟩,⟨Z1038,(R u45 Z2309 45),Z3719,(R Z5262 u93 93)⟩,⟨Z1362,Z2646,(R Z4084 u96 96),(R Z5704 u127 127)⟩⟩,⟨⟨⟨Z320,Z6384,Z320,Z320⟩,Z1843,(R u107 Z3033 107),(R (R (R Z4850 u8 8) u72 72) u93 93)⟩,⟨⟨Z941,Z6868,Z941,Z941⟩,Z2177,Z3488,(R (R Z4965 u86 86) u127 127)⟩,⟨Z1160,(R u45 (R u43 Z2393 43) 45),Z3823,Z5303⟩,⟨Z1430,(R u113 Z2713 113),(R (R Z4745 u8 8) u72 72),(R Z5756 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5816 u126 126) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1574,Z2807,(R (R (R Z4784 u8 8) u72 72) u86 86)⟩,⟨⟨(R u107 Z551 107),Z6464,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1949,Z3179,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨Z997,Z7608,Z997,Z997⟩,(R u107 Z2237 107),Z3583,(R Z5028 u127 127)⟩,⟨Z1203,(R u113 Z2511 113),Z3879,(R (R (R Z5463 u86 86) u93 93) u127 127)⟩⟩,⟨⟨⟨Z139,(R (R Z5871 u126 126) u127 127),Z139,Z139⟩,Z1615,Z2878,(R (R (R Z4806 u8 8) u72 72) u86 86)⟩,⟨⟨Z724,Z6616,Z724,Z724⟩,Z2032,Z3272,(R (R Z4889 u8 8) u72 72)⟩,⟨Z1021,(R u107 Z2270 107),Z3665,(R (R Z5056 u126 126) u127 127)⟩,⟨(R Z1278 u26 26),(R u113 Z2554 113),(R (R Z4016 u8 8) u72 72),Z5577⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6232 u74 74),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1755,Z2958,(R (R (R Z4838 u8 8) u72 72) u93 93)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6806,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2086,(R (R Z3315 u96 96) u127 127),Z4925⟩,⟨Z1042,(R u109 Z2320 109),Z3739,(R (R Z5267 u93 93) u127 127)⟩,⟨Z1391,Z2651,(R (R Z4582 u96 96) u126 126),(R (R Z5713 u93 93) u96 96)⟩⟩,⟨⟨⟨Z344,Z6402,Z344,Z344⟩,Z1859,Z3070,(R (R (R Z4854 u8 8) u72 72) u93 93)⟩,⟨⟨Z960,(R Z7249 u74 74),Z960,Z960⟩,(R (R Z2204 u74 74) u110 110),Z3495,Z4997⟩,⟨Z1175,(R u109 (R u107 Z2419 107) 109),Z3848,(R Z5309 u127 127)⟩,⟨(R Z1437 u26 26),(R u113 Z2726 113),(R (R (R Z4749 u8 8) u72 72) u126 126),(R (R Z5772 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5853,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1579,(R Z2834 u127 127),(R (R Z4790 u8 8) u72 72)⟩,⟨⟨Z565,Z6488,Z565,Z565⟩,(R Z1968 u6 6),(R Z3184 u30 30),(R (R Z4877 u8 8) u72 72)⟩,⟨⟨Z1001,Z7666,Z1001,Z1001⟩,Z2242,Z3596,Z5036⟩,⟨Z1212,(R u113 Z2518 113),Z3883,(R (R Z5501 u86 86) u126 126)⟩⟩,⟨⟨⟨Z165,(R Z6104 u74 74),Z165,Z165⟩,(R u16 Z1631 16),Z2883,(R (R (R Z4810 u8 8) u72 72) u86 86)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z6648,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z2049,Z3276,(R (R (R Z4893 u8 8) u72 72) u127 127)⟩,⟨Z1027,(R u107 Z2274 107),Z3680,(R (R Z5221 u86 86) u127 127)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R u49 Z2576 49),(R (R Z4032 u8 8) u72 72),(R Z5658 u93 93)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z6304,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1780,(R u90 Z2982 90),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6817,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2098 u72 72),Z3351,Z4934⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3761,(R (R Z5276 u96 96) u127 127)⟩,⟨Z1411,Z2671,(R (R (R Z4736 u8 8) u72 72) u86 86),(R (R Z5724 u93 93) u127 127)⟩⟩,⟨⟨⟨(R Z351 u72 72),Z6418,(R Z351 u72 72),(R Z351 u72 72)⟩,Z1879,Z3077,(R (R (R (R Z4858 u8 8) u72 72) u93 93) u127 127)⟩,⟨⟨Z983,Z7399,Z983,Z983⟩,(R u43 Z2222 43),Z3506,(R Z5004 u93 93)⟩,⟨Z1180,Z2478,Z3860,(R Z5329 u93 93)⟩,⟨(R u90 Z1443 90),Z2749,(R (R Z4772 u8 8) u72 72),(R Z5779 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14609 ok14609)
