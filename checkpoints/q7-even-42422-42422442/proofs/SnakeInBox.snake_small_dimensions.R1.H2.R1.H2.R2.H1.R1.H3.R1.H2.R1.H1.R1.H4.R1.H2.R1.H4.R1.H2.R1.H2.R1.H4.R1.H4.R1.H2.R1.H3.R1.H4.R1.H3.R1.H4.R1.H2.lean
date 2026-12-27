import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s24899 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 128104984289447) (lf 7379535382582227583000) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691372719) (lf 7600977398250670227520) (lf 106115691372719) (lf 106115691372719)) (node (lf 1990887) (lf 936830091722719252) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3195253) (lf 2885787659) (lf 2885787659)) (node (lf 129754184655018) (lf 7527055295275178770462) (lf 129754184655018) (lf 129754184655018)) (node (lf 99135754527527676485877768) (lf 950360688256548912) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943819) (lf 8707800042780114944038) (lf 16040943819) (lf 16040943819))) (node (node (lf 1745045) (lf 1135014319756378152) (lf 1745045) (lf 1745045)) (node (lf 12953460909) (lf 6863008542915004121128) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573325) (lf 7674647250169005228040) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056519836713138) (lf 936849882932019256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 352291) (lf 1135023667417153620) (lf 352291) (lf 352291)) (node (lf 12416639129) (lf 9150404811357684154414) (lf 12416639129) (lf 12416639129)) (node (lf 9150593986187708924056) (lf 882802288551657484) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 14020088509751603462204))) (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 7600959361861928157208) (lf 32438747504683) (lf 32438747504683)) (node (lf 9371810785588751548574) (lf 9371864833728054919240) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7315693605) (lf 8707628904894762926116) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124955787) (lf 3506557) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026049810471) (lf 9371783745845017919518) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 1062924286097981448) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 7674674290458467172394) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677893641) (lf 1116999921649516590) (lf 1677893641) (lf 1677893641)) (node (lf 16443187379) (lf 9371810772940340330536) (lf 16443187379) (lf 16443187379)) (node (lf 102762974726248130400632900) (lf 7674728314962298044424) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 936856480001851452) (lf 2023543) (lf 2023543))) (node (node (lf 11611185285) (lf 7822131139562495524888) (lf 11611185285) (lf 11611185285)) (node (lf 34638710399019) (lf 7600977388355065577518) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728667) (lf 107756703416332) (lf 1728667) (lf 1728667)) (lf 2089153))) (node (node (node (lf 13221798021) (lf 3490133) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 9371900836136794882072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12953575601) (lf 9371954912317672259668) (lf 12953575601) (lf 12953575601)) (node (lf 7047274535) (lf 1098968476816998436) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288457225) (lf 878304192119652376) (lf 3288457225) (lf 3288457225)) (node (lf 105015240155279) (lf 9150503881753393463326) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114897932) (lf 6789140484234552836104) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 8707908131370195288106) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671579283) (lf 1116999922454822970) (lf 10671579283) (lf 10671579283)) (node (lf 34638441930791) (lf 7084369473998944649260) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777875) (lf 1071934784021839884) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466164280) (lf 8560226106682844512324) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 127004935774343) (lf 6420241640352802766872) (lf 127004935774343) (lf 127004935774343)) (node (lf 68723839311931) (lf 8265006136212335362102) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832804045) (lf 6125057700878335901710) (lf 14832804045) (lf 14832804045)) (lf 3318163))) (node (node (node (lf 4899282953) (lf 3178857) (lf 4899282953) (lf 4899282953)) (node (lf 59926672416805) (lf 9371702681051725103134) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 14160461836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 8560081975002093977638) (lf 15638257865) (lf 15638257865))) (node (node (lf 10134659219) (lf 878301993499017246) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 6715389554328785485864) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 9002758780282980319240) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906709681) (lf 7231979457584931782704) (lf 15906709681) (lf 15906709681))) (node (node (lf 999903581552459926) (lf 1117002671837872200) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9076653869361651826838) (lf 8265006130714777223212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 1044926379994693644) (lf 6510288969) (lf 6510288969)) (lf 8523833403)) (node (node (lf 57728185999399) (lf 7527055291976643887128) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823350956063) (lf 9371810782835944980538) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272273) (lf 7010555459613533536270) (lf 15101272273) (lf 15101272273)) (lf 3227943)))) (node (node (node (node (lf 548875) (lf 3244349) (lf 548875) (lf 548875)) (node (lf 97318121808009) (lf 9150422813661565763608) (lf 97318121808009) (lf 97318121808009)) (node (lf 105015911309487) (lf 9298077853035035983936) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925283) (lf 6494001601647080685604) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 9297942726354516951070) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035269) (lf 129757338239036) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 9003074048749571244070) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671562903) (lf 864785697394393132) (lf 10671562903) (lf 10671562903)) (node (lf 11289668611578869858322) (lf 9150404808059149271080) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15101206735) (lf 8560117987306438590472) (lf 15101206735) (lf 15101206735)) (node (lf 13724936103172250681444) (lf 1098979471933276216) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1400995) (lf 1144037463741677664) (lf 1400995) (lf 1400995)) (node (lf 136901614297257) (lf 7822257252446690033710) (lf 136901614297257) (lf 136901614297257)) (node (lf 614427) (lf 1071953475719790604) (lf 614427) (lf 614427)) (lf 2089087))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 9371846792941266337816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1581121) (lf 9371954905720602493000) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 7674638258362913259556) (lf 15906709733) (lf 15906709733))) (node (node (lf 113811198828687) (lf 3441023) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637770711055) (lf 7822284265248361283614) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772246155) (lf 6493893499862860808200) (lf 15772246155) (lf 15772246155)) (node (lf 15906480301) (lf 9002839863767970807850) (lf 15906480301) (lf 15906480301))) (node (node (lf 101715094462601) (lf 918841538581725238) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416491669) (lf 9371864816135868874792) (lf 12416491669) (lf 12416491669)) (node (lf 119311307415701) (lf 8781587002582412951560) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130803) (lf 1044949469739221052) (lf 16712130803) (lf 16712130803))) (node (node (lf 1368103) (lf 9371657641756916432920) (lf 1368103) (lf 1368103)) (node (lf 105015911276715) (lf 9150512897748741242926) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956932425629850) (lf 130849266171916) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072801))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131685) (lf 9298275989428408090648) (lf 26941055131685) (lf 26941055131685)) (node (lf 1614019) (lf 9372081019704308629600) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 8707800041680603316260) (lf 16040911015) (lf 16040911015))) (node (node (lf 5436219407) (lf 927848735823216664) (lf 5436219407) (lf 5436219407)) (node (lf 96218744414351) (lf 8265069173412979130398) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062963875027697860) (lf 8560027915313891016712) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203773255855) (lf 9003083058147849257002) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12550627467) (lf 918841539252813888) (lf 12550627467) (lf 12550627467)) (node (lf 93696104730989123407855638) (lf 9150404810258172526636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777815) (lf 792723697592205324) (lf 1777815) (lf 1777815)) (lf 16712130805)) (node (node (lf 8486285992611741450374) (lf 7379472332187444281368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11658900736126696767532) (lf 8265042165009354391606) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1810637) (lf 738668408241160206) (lf 1810637) (lf 1810637)) (lf 3293453))) (node (node (node (lf 92919001325701) (lf 3178861) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538124849165) (lf 7084324430306089467934) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893181639) (lf 950349690858405902) (lf 13893181639) (lf 13893181639)) (node (lf 15638241449) (lf 7674674288259443916838) (lf 15638241449) (lf 15638241449))) (node (node (lf 1243006692703223812) (lf 927848736225869854) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3288703017) (lf 7527046293573482151976) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 7674611221371986198536) (lf 1712209) (lf 1712209)) (node (lf 1908913) (lf 9002866888664269963312) (lf 1908913) (lf 1908913))) (node (node (lf 253977) (lf 1008918479804039244) (lf 253977) (lf 253977)) (node (lf 35737953558553) (lf 7600977387255553949740) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 828755793682972684) (lf 5973286937) (lf 5973286937)) (lf 17114816747)) (node (node (lf 57727649128485) (lf 9150368770466037219352) (lf 57727649128485) (lf 57727649128485)) (node (lf 34638576082975) (lf 9298086856935755857978) (lf 34638576082975) (lf 34638576082975)) (node (lf 942181) (lf 8707691943194918322190) (lf 942181) (lf 942181)) (lf 3195179)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 101716705222793) (lf 7527136356769936703512) (lf 101716705222793) (lf 101716705222793)) (node (lf 140200551866543) (lf 9298086860234290741312) (lf 140200551866543) (lf 140200551866543)) (node (lf 8929278100447367282850) (lf 8560036937906308562980) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167751181) (lf 3506553) (lf 5167751181) (lf 5167751181)) (node (lf 34637904994343) (lf 7527091324072197799966) (lf 34637904994343) (lf 34637904994343)) (node (lf 7969930299079227113608) (lf 765686706262343688) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788191944845590604) (lf 7674638261661448142890) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12282159251) (lf 954870334929666092) (lf 12282159251) (lf 12282159251)) (node (lf 12550856883) (lf 7822257249148155150376) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322191048) (lf 882780298319200264) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712114419) (lf 8560226100085774745656) (lf 16712114419) (lf 16712114419))) (node (node (lf 10773096719422698307588) (lf 6346391613663047041048) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16711688377) (lf 9371783754641110941742) (lf 16711688377) (lf 16711688377)) (node (lf 1810635) (lf 855785088431357964) (lf 1810635) (lf 1810635)) (lf 14093884494345342271550))) (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 129204361732267) (lf 9150503878454858579992) (lf 129204361732267) (lf 129204361732267)) (node (lf 35738356228145) (lf 9298113888429124780108) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443613413) (lf 7010591500505180471332) (lf 16443613413) (lf 16443613413))) (node (node (lf 927837191354310794) (lf 878288798956634136) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 91277957943850287122137102) (lf 9371810767442782191646) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928820162629) (lf 8559928836122088685576) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538450182222) (lf 1044928579018129450) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7969822186296669536392) (lf 1135014320695902262) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101167016476820) (lf 9298167911833444024360) (lf 101167016476820) (lf 101167016476820)) (node (lf 9003002018649834406036) (lf 738668406630367244) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880247) (lf 1099005860212703292) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811084653856798556166) (lf 6862945483724127797272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102816351084699) (lf 9298167915131978907694) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389402717) (lf 936856480001851404) (lf 8389402717) (lf 8389402717)) (lf 2040001))) (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (node (lf 33538124898341) (lf 6420223629252828135454) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734412161093) (lf 1004403881100640264) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 6494019617145101828134) (lf 1908841) (lf 1908841))) (node (node (lf 401421) (lf 1116999920173121560) (lf 401421) (lf 401421)) (node (lf 105015105872015) (lf 9150539910550412492830) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 6494001586253917896712) (lf 1695823) (lf 1695823)) (node (lf 16040960177) (lf 8707691961886615994416) (lf 16040960177) (lf 16040960177))) (node (node (lf 1802394) (lf 1008913531800387648) (lf 1802394) (lf 1802394)) (node (lf 105015777091751) (lf 7527109346167288709164) (lf 105015777091751) (lf 105015777091751)) (node (lf 1630359) (lf 936838887815544844) (lf 1630359) (lf 1630359)) (lf 16712114361)) (node (node (lf 26940786663461) (lf 8264916047727113371672) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356244527) (lf 8265096208204882935862) (lf 35738356244527) (lf 35738356244527)) (node (lf 1040479) (lf 8707610878401625505806) (lf 1040479) (lf 1040479)) (lf 3178789))) (node (node (node (lf 756688309476966532) (lf 3309933) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 90673421238059478307651596) (lf 7822194193255813709854) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893165191) (lf 122606552842276) (lf 13893165191) (lf 13893165191)) (node (lf 15638012073) (lf 882796790993616934) (lf 15638012073) (lf 15638012073))) (node (node (lf 1220755) (lf 1116999920575774750) (lf 1220755) (lf 1220755)) (node (lf 97318524526761) (lf 9150359772062875484200) (lf 97318524526761) (lf 97318524526761)) (node (lf 53331750412361) (lf 792708305234821128) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 8560226095687728234544) (lf 1990771) (lf 1990771))) (node (node (lf 794655) (lf 954876383787122766) (lf 794655) (lf 794655)) (node (lf 66524279136281) (lf 9371864818334892130348) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885013) (lf 936842186350477324) (lf 16711885013) (lf 16711885013)) (lf 9372081034555501134010)) (node (node (lf 31339370061833) (lf 7084369463003828371480) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216672815) (lf 9372080998813587701818) (lf 69823216672815) (lf 69823216672815)) (node (lf 942147) (lf 1071934784022216718) (lf 942147) (lf 942147)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 9150449835259330035736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 140200551833759) (lf 9298167925027583557696) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258181) (lf 6789167521225479897124) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301854223) (lf 3391869) (lf 5301854223) (lf 5301854223)) (node (lf 61027123601455) (lf 7084387480700872769566) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443753096) (lf 855758700151930888) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980484331) (lf 9002803834970951778346) (lf 16980484331) (lf 16980484331))) (node (node (lf 1253401) (lf 918841538044854318) (lf 1253401) (lf 1253401)) (node (lf 16308986035) (lf 7527136365566029725736) (lf 16308986035) (lf 16308986035)) (node (lf 1990867) (lf 7231979435594699227144) (lf 1990867) (lf 1990867)) (node (lf 16712114389) (lf 882809985133166652) (lf 16712114389) (lf 16712114389))) (node (node (lf 11611218085) (lf 7084261376612771282968) (lf 11611218085) (lf 11611218085)) (node (lf 136901614182553) (lf 9150449847353957941294) (lf 136901614182553) (lf 136901614182553)) (node (lf 2056415) (lf 1062950674377408524) (lf 2056415) (lf 2056415)) (lf 2089209))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 129205167055019) (lf 9371873814539030609944) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362575921) (lf 9372062994310682837068) (lf 4362575921) (lf 4362575921)) (node (lf 16443547813) (lf 936838887815741476) (lf 16443547813) (lf 16443547813))) (node (node (lf 122893) (lf 783715955561054232) (lf 122893) (lf 122893)) (node (lf 131403519221931) (lf 9150485867354883948574) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947140) (lf 6125057697579801018376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943823) (lf 8560145027595900534826) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302683) (lf 927848738104918074) (lf 1302683) (lf 1302683)) (node (lf 134152767963284) (lf 6862972516317008347180) (lf 134152767963284) (lf 134152767963284)) (node (lf 974937) (lf 78069352218636) (lf 974937) (lf 974937)) (node (lf 9372063017957968363702) (lf 8560172060188781084734) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 96218610196615) (lf 8264898033328603856920) (lf 96218610196615) (lf 96218610196615)) (node (lf 1126004372998078618) (lf 8264979114614571089974) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305045) (lf 1062963868517138444) (lf 15101305045) (lf 15101305045)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723179) (lf 7600815249972386922526) (lf 59927477723179) (lf 59927477723179)) (node (lf 125907840344261) (lf 122606552645644) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282196222757368004648) (lf 9002776811174164250662) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 663561) (lf 774708756708950046) (lf 663561) (lf 663561)) (node (lf 8781505959783715651750) (lf 9298167906335885885470) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 7674593206973476683784) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958065) (lf 1044931877553012784) (lf 1958065) (lf 1958065))) (node (node (lf 4228112407) (lf 918844288233209928) (lf 4228112407) (lf 4228112407)) (node (lf 7010591510958326464662) (lf 7379562415175108132908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 792724797103849484) (lf 6510288981) (lf 6510288981)) (lf 9187586568371679461560)) (node (node (lf 31339370061863) (lf 6715398552731947221016) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356211743) (lf 9298167919530025418806) (lf 35738356211743) (lf 35738356211743)) (node (lf 2089183) (lf 8707628892800135020558) (lf 2089183) (lf 2089183)) (lf 3309861))) (node (node (node (lf 900812294652502148) (lf 3285391) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304007577765) (lf 9371720695450234617886) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 1071972720797663268) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 1071947978161750054) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876933) (lf 819747502097350696) (lf 10268876933) (lf 10268876933)) (node (lf 11879702697) (lf 6862972514117985091624) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 8560081958509419560968) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 828760191998033970) (lf 16846332147) (lf 16846332147))) (node (node (lf 6510092313) (lf 1135020368882270286) (lf 6510092313) (lf 6510092313)) (node (lf 66524279021593) (lf 9371954890327439704108) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272217) (lf 1098971775351734284) (lf 15101272217) (lf 15101272217)) (lf 14020088513050675347548)) (node (node (lf 97318121824421) (lf 9150404799263056248856) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691405495) (lf 8265042170506912530496) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990885) (lf 792714902304587796) (lf 1990885) (lf 1990885)) (lf 3227955))))) (node (node (node (node (node (lf 90119) (lf 3211577) (lf 90119) (lf 90119)) (node (lf 128105521160359) (lf 7527109335172172431384) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691372703) (lf 7822338327135587500096) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892547) (lf 1044916484390223892) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3277173) (lf 5033271307) (lf 5033271307)) (node (lf 129753983303844) (lf 7822203200455068467230) (lf 129753983303844) (lf 129753983303844)) (node (lf 99135754527527676485861384) (lf 116010288382000) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943787) (lf 8707908129171172032550) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 1144006675268616232) (lf 1237015) (lf 1237015)) (node (lf 12953460905) (lf 7084369471799921393704) (lf 12953460905) (lf 12953460905)) (node (lf 14027448525) (lf 828737102253850632) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 1044936275599523896) (lf 2007157) (lf 2007157))) (node (node (lf 417827) (lf 1144030866671910996) (lf 417827) (lf 417827)) (node (lf 16711622839) (lf 9297978763947629002798) (lf 16711622839) (lf 16711622839)) (node (lf 761931) (lf 936845484885409804) (lf 761931) (lf 761931)) (lf 16980599021))) (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 7822320290746845429784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9371810785588751483038) (lf 8265096218100487585864) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7852564549) (lf 8781415881189735350308) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (node (lf 34637770743823) (lf 7379562407478526738462) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758980235) (lf 1071931485486940168) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 8560118005998136262698) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410069) (lf 1135014320159031342) (lf 3825410069) (lf 3825410069)) (node (lf 12013838485) (lf 7822320299542938452008) (lf 12013838485) (lf 12013838485)) (node (lf 102762089264516544363790356) (lf 8707745983091911983112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523817079) (lf 1044942872669356092) (lf 8523817079) (lf 8523817079))) (node (node (lf 15369347237) (lf 8264852997332330070040) (lf 15369347237) (lf 15369347237)) (node (lf 33539064487979) (lf 8265060175009817395246) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056395) (lf 114354578489356) (lf 2056395) (lf 2056395)) (lf 17114603713))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 9150593950447406153752) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12953526449) (lf 9298276022413756923988) (lf 12953526449) (lf 12953526449)) (node (lf 7449927719) (lf 8560145024297365651492) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435940873) (lf 864780748853870616) (lf 5435940873) (lf 5435940873)) (node (lf 131404458762415) (lf 9298077834343338311710) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323589) (lf 738665109706276872) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718415) (lf 8781695107665167712298) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671579275) (lf 1135014320964337722) (lf 10671579275) (lf 10671579275)) (node (lf 34638307680295) (lf 7527091331768779194412) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827033) (lf 81367887151116) (lf 1827033) (lf 1827033)) (node (lf 13872496543863466033208) (lf 8707908152260916215888) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 127005875364007) (lf 6715389545532692463640) (lf 127005875364007) (lf 127005875364007)) (node (lf 68723570860077) (lf 9150449851752004452406) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353237) (lf 6272631653468280750094) (lf 16980353237) (lf 16980353237)) (lf 3350935))) (node (node (node (lf 92919001325703) (lf 3211625) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538393350157) (lf 6420241643651337650206) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412670172895966150788) (lf 14965768204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257833) (lf 8707655927592038826022) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013707411) (lf 878304192522305566) (lf 12013707411) (lf 12013707411)) (node (lf 3288719405) (lf 6862963506918730334248) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 6494019600652427411464) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941713) (lf 8560145030894435418160) (lf 1941713) (lf 1941713))) (node (node (lf 999903581552459918) (lf 1135017070347386952) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9076653868811560468630) (lf 9150449846254446313516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 1062940778772611084) (lf 8120967257) (lf 8120967257)) (lf 17114833147)) (node (node (lf 57727112241161) (lf 7600842268271616311320) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638576148527) (lf 8265042167208377647162) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013431976714764496) (lf 7674638246268285353998) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260711)))) (node (node (node (node (lf 548883) (lf 3277117) (lf 548883) (lf 548883)) (node (lf 128104984289445) (lf 9297996766251510611992) (lf 128104984289445) (lf 128104984289445)) (node (lf 105015911309471) (lf 9371864829330008408128) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 747687702123823140) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994347) (lf 9371729702649489375262) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912455598217) (lf 639585914816921608) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 792726996932493354) (lf 1941613) (lf 1941613))) (node (node (lf 10268893319) (lf 878307491996762156) (lf 10268893319) (lf 10268893319)) (node (lf 11289920815357227327522) (lf 9371765736944066543656) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14027432137) (lf 8707691939896383438856) (lf 14027432137) (lf 14027432137)) (node (lf 13724918087124272316500) (lf 8707718987882426777656) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1466531) (lf 1135043458626453624) (lf 1466531) (lf 1466531)) (node (lf 136901614297241) (lf 8264979110216524578862) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608356753915930) (lf 1098975073886666764) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544902529118))) (node (node (node (lf 4630585349) (lf 3375437) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 7600977376260437671960) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 35738356260921) (lf 9298086866831360507980) (lf 35738356260921) (lf 35738356260921)) (node (lf 16443580645) (lf 8560081973902582349860) (lf 16443580645) (lf 16443580645))) (node (node (lf 783713206178758790) (lf 3473791) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61027123585063) (lf 8265006123018195828766) (lf 61027123585063) (lf 61027123585063)) (node (lf 8634004080183119200394) (lf 6789041405042750504968) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298226494919463764140) (lf 855777391849996330) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 828746454143238280) (lf 927848737836482614) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16443187365) (lf 9371873823335123632168) (lf 16443187365) (lf 16443187365)) (node (lf 134705007206549) (lf 9002947931467330224136) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 1062963868517138492) (lf 16712130791) (lf 16712130791))) (node (node (lf 30239724216359) (lf 6346436649659320827928) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911276699) (lf 9298086850338686091310) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 134148203708428) (lf 1810525) (lf 1810525)) (lf 2072769))) (node (node (node (lf 10134560903) (lf 3440987) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350187) (lf 9372062965723380514840) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630403) (lf 828737103797354504) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 8707908128071660404772) (lf 16577781927) (lf 16577781927))) (node (node (lf 106505) (lf 954870333587488792) (lf 106505) (lf 106505)) (node (lf 105015105904783) (lf 9150512888952648220702) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062970472298815690) (lf 8707601867903835865096) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9372022478413690945710) (lf 828759092486406192) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1261716) (lf 927848738507571264) (lf 1261716) (lf 1261716)) (node (lf 93696104703966975552176150) (lf 9371765739143089799212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728711) (lf 828752495148040204) (lf 1728711) (lf 1728711)) (lf 16712130793)) (node (node (lf 8486322021408760414342) (lf 7527046284777389129752) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1423205656064114732) (lf 7822338321638029361206) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2072797) (lf 8707601871202370748430) (lf 2072797) (lf 2072797)) (lf 3178773))) (node (node (node (lf 110511187370117) (lf 3195245) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723173) (lf 7379472335485979164702) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503794375) (lf 950356289404665892) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899561) (lf 8560118003799113007142) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1243039678052057092) (lf 954870333990141982) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362477613) (lf 7600833269868454576168) (lf 4362477613) (lf 4362477613)) (node (lf 44535523156041) (lf 8707628889501600137224) (lf 44535523156041) (lf 44535523156041)) (node (lf 15638077617) (lf 7674728336952530599984) (lf 15638077617) (lf 15638077617))) (node (node (lf 4362330137) (lf 1117004870861127756) (lf 4362330137) (lf 4362330137)) (node (lf 66524816023607) (lf 7822338316140471222316) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901657) (lf 93462515236876) (lf 8120901657) (lf 8120901657)) (lf 17114816699)) (node (node (lf 31338833158153) (lf 9297942723055982067736) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216705583) (lf 9150593969139103825978) (lf 69823216705583) (lf 69823216705583)) (node (lf 876647) (lf 936826793187835918) (lf 876647) (lf 876647)) (lf 3244331)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 7600923333064909127704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 140200551866527) (lf 8265096213702441074752) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 8707610890496253411364) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3187075) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 8264961087021922041886) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 792708304429219848) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845590572) (lf 8560081977201117233194) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671546503) (lf 1008913530458210348) (lf 10671546503) (lf 10671546503)) (node (lf 12282388627) (lf 8264979106917989695528) (lf 12282388627) (lf 12282388627)) (node (lf 696403) (lf 936823494652952584) (lf 696403) (lf 696403)) (node (lf 16980549875) (lf 8707800052675719594040) (lf 16980549875) (lf 16980549875))) (node (node (lf 10773348923201055662114) (lf 6420178589958019465240) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12416524441) (lf 7527136368864564609070) (lf 12416524441) (lf 12416524441)) (node (lf 2056413) (lf 882806686598234124) (lf 2056413) (lf 2056413)) (lf 115457101795695841518534718))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431499) (lf 9298077831044803428376) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362592313) (lf 9371900864724097204300) (lf 4362592313) (lf 4362592313)) (node (lf 15906676933) (lf 8707691955289546227748) (lf 15906676933) (lf 15906676933))) (node (node (lf 927837191354310790) (lf 878294296514854936) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318524510375) (lf 7527172388865490616350) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 8707502788712033533960) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538450182190) (lf 1062942977796046890) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 972878684850667656) (lf 1144021519950659638) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 134152768077988) (lf 9371954888128416448552) (lf 134152768077988) (lf 134152768077988)) (node (lf 9002984002601856041108) (lf 747675606019325964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 1071986461069115452) (lf 17114783975) (lf 17114783975))) (node (node (lf 88859811120682653817520134) (lf 7084306412609045069848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138001260109995) (lf 9371954891426951331886) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 1044942872669356044) (lf 6241820749) (lf 6241820749)) (lf 1843393))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 6715371534432717832222) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681079912863791333380) (lf 950373879711924232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 6789167522324991524902) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 663565) (lf 1135014318682636312) (lf 663565) (lf 663565)) (node (lf 131404458746023) (lf 9298113863140357341214) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806735) (lf 6789149491433807593480) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958121) (lf 855780690384879664) (lf 1958121) (lf 1958121))) (node (node (lf 14765211796) (lf 1116999922857476160) (lf 14765211796) (lf 14765211796)) (node (lf 105015642841255) (lf 7600896322462261133356) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 1044925280483049484) (lf 2023575) (lf 2023575)) (lf 16712016057)) (node (node (lf 31338833174565) (lf 9150359763266782461976) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356244511) (lf 9298113876334496874550) (lf 35738356244511) (lf 35738356244511)) (node (lf 778271) (lf 6494019603950962294798) (lf 778271) (lf 778271)) (lf 3195173))) (node (node (node (lf 900803497552822404) (lf 3342701) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292645) (lf 8264916051025648255006) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 950373881590972452) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 936839987327369254) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10268876933) (lf 1134996726899245086) (lf 10268876933) (lf 10268876933)) (node (lf 106114751783085) (lf 9297933724652820332584) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465225) (lf 7010555456314998652936) (lf 5436465225) (lf 5436465225)) (node (lf 7852679219) (lf 8707800048277673082928) (lf 7852679219) (lf 7852679219))) (node (node (lf 6510092319) (lf 1008919579315667022) (lf 6510092319) (lf 6510092319)) (node (lf 35737953443865) (lf 8265096202707324796972) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368537) (lf 1044928579017981964) (lf 14564368537) (lf 14564368537)) (lf 2072701)) (node (node (lf 57728186064937) (lf 7527091320773662916632) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823216672799) (lf 7527172407557188288576) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 7674728318260832927758) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211569)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123400) (lf 9298023787849274884120) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200551768223) (lf 9371954901322555981888) (lf 140200551768223) (lf 140200551768223)) (node (lf 7047258149) (lf 765702100633337892) (lf 7047258149) (lf 7047258149))) (node (node (lf 5301985295) (lf 3416479) (lf 5301985295) (lf 5301985295)) (node (lf 61026184060943) (lf 7527109338470707314718) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 882780298318807048) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 828755793951522858) (lf 15906726093) (lf 15906726093))) (node (node (lf 1677910037) (lf 927848737299611694) (lf 1677910037) (lf 1677910037)) (node (lf 8929061901273685835922) (lf 7600923341861002149928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728659) (lf 7674701293364533772296) (lf 1728659) (lf 1728659)) (node (lf 16980549861) (lf 1044939574134423612) (lf 16980549861) (lf 16980549861))) (node (node (lf 95119098552453) (lf 7379409281792660979736) (lf 95119098552453) (lf 95119098552453)) (node (lf 9150449853405433495704) (lf 9371810776238875213870) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1826971) (lf 1071957873766367244) (lf 1826971) (lf 1826971)) (lf 17114800353))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022219) (lf 8265096191712208519192) (lf 129205167022219) (lf 129205167022219)) (node (lf 4362543153) (lf 9372081008709192351820) (lf 4362543153) (lf 4362543153)) (node (lf 15369543845) (lf 1044925280483246116) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288457229) (lf 878297595049787416) (lf 3288457229) (lf 3288457229)) (node (lf 105015240155303) (lf 9371846796239801221150) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 6272631650169745866760) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943791) (lf 8707718980185845383210) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269907) (lf 954870335869190202) (lf 1269907) (lf 1269907)) (node (lf 1499191) (lf 7084333445201925619756) (lf 1499191) (lf 1499191)) (node (lf 974919) (lf 855761998686830604) (lf 974919) (lf 974919)) (node (lf 2039929) (lf 8560226103384309628990) (lf 2039929) (lf 2039929))) (node (node (lf 127005338443943) (lf 9150341748868272947224) (lf 127005338443943) (lf 127005338443943)) (node (lf 1126004372998013082) (lf 9297996782744185028662) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305037) (lf 1062977062656868364) (lf 15101305037) (lf 15101305037)) (lf 3195139))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 7822176178857304195102) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670172896167502018) (lf 122606955347980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282128667113555558440) (lf 6789194543922755797030) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5436219401) (lf 878296495940796446) (lf 5436219401) (lf 5436219401)) (node (lf 8781442908838841073806) (lf 9371954882630858309662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 8560036922513145774088) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040730801) (lf 1062946276330930224) (lf 16040730801) (lf 16040730801))) (node (node (lf 105014032031887) (lf 927851487487967304) (lf 105014032031887) (lf 105014032031887)) (node (lf 9076653869361651925158) (lf 7527136367765052981292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 828753594659684364) (lf 5973385289) (lf 5973385289)) (lf 2056315)) (node (node (lf 26940786663433) (lf 6862972505321892069400) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823350956087) (lf 9371954895824997842998) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826975) (lf 9002776797980024717326) (lf 1826975) (lf 1826975)) (lf 3326245))) (node (node (node (lf 1138699) (lf 3342703) (lf 1138699) (lf 1138699)) (node (lf 96768634470564) (lf 6715398556030482104350) (lf 96768634470564) (lf 96768634470564)) (node (lf 57729259970569) (lf 1098994318561935396) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 1098969576328626214) (lf 7449960491) (lf 7449960491))) (node (node (lf 14295441557) (lf 878301994170105896) (lf 14295441557) (lf 14295441557)) (node (lf 12953460911) (lf 7084333443002902364200) (lf 12953460911) (lf 12953460911)) (node (lf 6510223437) (lf 8707655911099364409352) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 1044932977064640562) (lf 16443662515) (lf 16443662515))) (node (node (lf 794689) (lf 1144027568137027662) (lf 794689) (lf 794689)) (node (lf 11511056563710617518104) (lf 6863008546213539004462) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16711885001) (lf 828759092217905164) (lf 16711885001) (lf 16711885001)) (lf 14020088513050675347516)) (node (node (lf 101716168335525) (lf 9297978751853001097240) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691405487) (lf 9150485886046581620800) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876163) (lf 7010555462912068419604) (lf 1876163) (lf 1876163)) (lf 3277107))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 128104447402121) (lf 7822257240352062128152) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691307167) (lf 8265060184905422045248) (lf 106115691307167) (lf 106115691307167)) (node (lf 1990891) (lf 1062930883168141332) (lf 1990891) (lf 1990891))) (node (node (lf 2885804043) (lf 3309941) (lf 2885804043) (lf 2885804043)) (node (lf 129754184655012) (lf 8264925058224903012382) (lf 129754184655012) (lf 129754184655012)) (node (lf 128106595147973) (lf 122607358148656) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 8781695105466144456742) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691192343) (lf 819749701120606252) (lf 3691192343) (lf 3691192343)) (node (lf 864788446912544936) (lf 7600878305864728363048) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709085573321) (lf 7231952413996934955016) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727597867123) (lf 1062950674377441336) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1351843) (lf 1117015865977405536) (lf 1351843) (lf 1351843)) (node (lf 106115288719513) (lf 7084387489496965791790) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 1044931877552914444) (lf 1007709) (lf 1007709)) (lf 16980549869))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267570048622626) (lf 8265042148516679974936) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 9371810785588483047582) (lf 9150593976835685220424) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564517) (lf 792723698397610020) (lf 7852564517) (lf 7852564517))) (node (node (lf 113810124955783) (lf 3383707) (lf 113810124955783) (lf 113810124955783)) (node (lf 61027123585067) (lf 7527136360068471586846) (lf 61027123585067) (lf 61027123585067)) (node (lf 15772278987) (lf 6051171642093026263048) (lf 15772278987) (lf 15772278987)) (node (lf 16980484301) (lf 8707691958588081111082) (lf 16980484301) (lf 16980484301))) (node (node (lf 31337759285257) (lf 1144021519413788718) (lf 31337759285257) (lf 31337759285257)) (node (lf 16443138213) (lf 9371846801737359360040) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632852) (lf 8560226073697495678984) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 1062957271447273532) (lf 8121147447) (lf 8121147447))) (node (node (lf 15369281669) (lf 9150296712871999160344) (lf 15369281669) (lf 15369281669)) (node (lf 34638576115755) (lf 9150503890549486485550) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 127550328635404) (lf 1663131) (lf 1663131)) (lf 2072825))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 9298167903037351002136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106115624272048) (lf 9298276029010826690656) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040927463) (lf 8707718976887310499876) (lf 16040927463) (lf 16040927463))) (node (node (lf 401423) (lf 878307490654584856) (lf 401423) (lf 401423)) (node (lf 131403519221903) (lf 9371864810638310735902) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 7010501413119470108680) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 9003056036550084984874) (lf 17114718383) (lf 17114718383))) (node (node (lf 12550660251) (lf 1144021520219095098) (lf 12550660251) (lf 12550660251)) (node (lf 93694038668630720082395158) (lf 7600878308063751618604) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777863) (lf 747687700647411724) (lf 1777863) (lf 1777863)) (lf 13872496543862660726840)) (node (node (lf 6715398561535624495238) (lf 6862963498122637312024) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 68723839311917) (lf 9371810780636921724982) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810645) (lf 6493992582353198022670) (lf 1810645) (lf 1810645)) (lf 3178765))) (node (node (node (lf 110511187370119) (lf 3309929) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477755949) (lf 6715389548831227346974) (lf 59927477755949) (lf 59927477755949)) (node (lf 1630279) (lf 129756532932620) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 8781442903887011250214) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719401) (lf 7084324435803647606824) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125265038) (lf 6789167505832317108232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941681) (lf 8707718983484380266544) (lf 1941681) (lf 1941681))) (node (node (lf 999903581552427150) (lf 927853686511222860) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1515577) (lf 9298023798844391161900) (lf 1515577) (lf 1515577)) (node (lf 6510288921) (lf 1071947978161569804) (lf 6510288921) (lf 6510288921)) (lf 16980598971)) (node (node (lf 31339370061861) (lf 7822203197156533583896) (lf 31339370061861) (lf 31339370061861)) (node (lf 34638576148511) (lf 7822338323837052616762) (lf 34638576148511) (lf 34638576148511)) (node (lf 843877) (lf 8707655914397899292686) (lf 843877) (lf 843877)) (lf 3326247)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162431) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 9371783742546483036184) (lf 101716168319113) (lf 101716168319113)) (node (lf 140200551866551) (lf 8265069192104676802624) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990819) (lf 7010510435711887654948) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349391) (lf 6863008537417445982238) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906181) (lf 738665108095467528) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792429613) (lf 7010555475006696325162) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12282175639) (lf 918828887084204067) (lf 12282175639) (lf 12282175639)) (node (lf 11289920813158002606098) (lf 7084387486198430908456) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101206733) (lf 8781478916191355863048) (lf 15101206733) (lf 15101206733)) (node (lf 13724936101522781798484) (lf 7674728341350577111096) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 12953526441) (lf 9150422825756193669166) (lf 12953526441) (lf 12953526441)) (node (lf 1827037) (lf 97860561813516) (lf 1827037) (lf 1827037)) (lf 14093884496544902398014))) (node (node (node (lf 1409392645) (lf 3391821) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 7822338305145354944536) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738356260913) (lf 8265096220299510841420) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241477) (lf 8707655926492527198244) (lf 15638241477) (lf 15638241477))) (node (node (lf 927828394254614662) (lf 3506559) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 61026049777679) (lf 9150449838557864919070) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 639585917903945736) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 882798990016872490) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 954870335600754742) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16443187349) (lf 8265096200508301541416) (lf 16443187349) (lf 16443187349)) (node (lf 134704470204565) (lf 8781695088973470040072) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 1098992666072973372) (lf 16712130743) (lf 16712130743))) (node (node (lf 88858040197222780681601030) (lf 6420223625954293252120) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911211163) (lf 8265096203806836424750) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 1062953972912341004) (lf 6510321749) (lf 6510321749)) (lf 16980385985))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131661) (lf 9372080980121890029592) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663171) (lf 950360685572194312) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 8781695104366632828964) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288440841) (lf 1008895936929988632) (lf 3288440841) (lf 3288440841)) (node (lf 131404458746027) (lf 9371873817837565493278) (lf 131404458746027) (lf 131404458746027)) (node (lf 1062970472097464516) (lf 8781388844198808289288) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960233) (lf 7010591507102250238000) (lf 16040960233) (lf 16040960233))) (node (node (lf 14765211796) (lf 954870336271843392) (lf 14765211796) (lf 14765211796)) (node (lf 93696104730989123407757334) (lf 7084387488397454164012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827015) (lf 90163980304396) (lf 1827015) (lf 1827015)) (lf 16712130745)) (node (node (lf 8486322024707295297670) (lf 7600833261072361553944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 9298077847537477845046) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 6494001589552452780046) (lf 794719) (lf 794719)) (lf 3277077))) (node (node (node (lf 110512261111941) (lf 3244397) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403915789) (lf 7527046288075924013086) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512007) (lf 1004399484933111844) (lf 13490512007) (lf 13490512007)) (node (lf 16712016073) (lf 8707691956389057855526) (lf 16712016073) (lf 16712016073))) (node (node (lf 1243039678253408260) (lf 1008895937332641822) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 4362477609) (lf 7822194198753371848744) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412365) (lf 6567833598545164107784) (lf 53331750412365) (lf 53331750412365)) (node (lf 1712305) (lf 8560172052492199690288) (lf 1712305) (lf 1712305))) (node (node (lf 6509813785) (lf 1135019269370642508) (lf 6509813785) (lf 6509813785)) (node (lf 31339772715033) (lf 8265060173910305767468) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272277) (lf 855777391849848844) (lf 15101272277) (lf 15101272277)) (lf 16846315707)) (node (node (lf 57728185999397) (lf 9371729699350954491928) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823216705567) (lf 9298167921729048674362) (lf 69823216705567) (lf 69823216705567)) (node (lf 942183) (lf 1044913185855340558) (lf 942183) (lf 942183)) (lf 3260715)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123428) (lf 7822284261949826400280) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 105015642808479) (lf 9150539929242110165056) (lf 105015642808479) (lf 105015642808479)) (node (lf 7315726437) (lf 8781397866791225835556) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 9150404802561591132190) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 828737101985054728) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429720636300764741676) (lf 8707655929791062081578) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282224791) (lf 878307492130979886) (lf 12282224791) (lf 12282224791)) (node (lf 16308953267) (lf 9371783751342576058408) (lf 16308953267) (lf 16308953267)) (node (lf 1745107) (lf 1044909887320457224) (lf 1745107) (lf 1745107)) (node (lf 16443662549) (lf 8781713129760258621496) (lf 16443662549) (lf 16443662549))) (node (node (lf 10773348921001831055364) (lf 6715326495137909162008) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16711622825) (lf 7600923345159537033262) (lf 16711622825) (lf 16711622825)) (node (lf 1810587) (lf 936849882931986444) (lf 1810587) (lf 1810587)) (lf 9408965512754617893054))) (node (node (node (lf 4630683653) (lf 3440975) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 9371864807339775852568) (lf 129205167038635) (lf 129205167038635)) (node (lf 4362592305) (lf 9298167931624653324364) (lf 4362592305) (lf 4362592305)) (node (lf 15906676901) (lf 855774093315112996) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600842271574514024582) (lf 774708756306296856) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155307) (lf 7822320294045380313118) (lf 105015240155307) (lf 105015240155307)) (node (lf 59928820162573) (lf 6789068426640514777096) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503516619794991923246) (lf 1071950177185005610) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 972878684850651272) (lf 878307492936286266) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 134152768077972) (lf 9372062974519473537064) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002017000365523092) (lf 792711602964119564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 1099008059235991612) (lf 17114783927) (lf 17114783927))) (node (node (lf 88859811120685952352403462) (lf 7527028270378879615000) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 855786745484361882) (lf 9372062977818008420398) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389369941) (lf 1062957271447273484) (lf 8389369941) (lf 8389369941)) (lf 1144052860462039232))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 6862945487022662680606) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115941660810297348) (lf 1004417075240370184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 765703200144965670) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5436219405) (lf 1144003925751349272) (lf 5436219405) (lf 5436219405)) (node (lf 131403384938639) (lf 9371900839435329765406) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 747672308961034248) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040927409) (lf 882802288551755824) (lf 16040927409) (lf 16040927409))) (node (node (lf 1802388) (lf 1135014321366990912) (lf 1802388) (lf 1802388)) (node (lf 105015642841239) (lf 8264979109117012951084) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002143725928598) (lf 1062939679260966924) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16711884985)) (node (node (lf 22542605918217) (lf 9297933715856727310360) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956091) (lf 9371900852629469298742) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843423) (lf 6789167509130851991566) (lf 1843423) (lf 1843423)) (lf 3227941))) (node (node (node (lf 900812293645844612) (lf 3162479) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304007577771) (lf 9150359766565317345310) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 1062965521542905892) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 1044926379994873894) (lf 1925227) (lf 1925227))) (node (node (lf 1253525) (lf 1135014319085289502) (lf 1253525) (lf 1253525)) (node (lf 11879702701) (lf 9371720700947792756776) (lf 11879702701) (lf 11879702701)) (node (lf 6510223439) (lf 7231916385199915925512) (lf 6510223439) (lf 6510223439)) (node (lf 8255332403) (lf 8707908134668730171440) (lf 8255332403) (lf 8255332403))) (node (node (lf 532505) (lf 1117005970372755534) (lf 532505) (lf 532505)) (node (lf 66524816023593) (lf 9150593961442522431532) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272265) (lf 1062942977795899404) (lf 15101272265) (lf 15101272265)) (lf 68727329366077)) (node (node (lf 57727649128457) (lf 7822239225953552613400) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216607263) (lf 7600959383852160712768) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892581) (lf 8781713106670514438158) (lf 1892581) (lf 1892581)) (lf 3162419)))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034107016) (lf 9371810764144247308312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7084410014100092207262) (lf 9372062987713613070400) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7852630117) (lf 7674611236765148987428) (lf 7852630117) (lf 7852630117))) (node (node (lf 43433863667727) (lf 3441021) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770743847) (lf 8264979101420431556638) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302231115) (lf 936823494652559368) (lf 5302231115) (lf 5302231115)) (node (lf 15906726061) (lf 7010591503803715354666) (lf 15906726061) (lf 15906726061))) (node (node (lf 31337759301653) (lf 954870335063883822) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416606373) (lf 8265006128515753967656) (lf 12416606373) (lf 12416606373)) (node (lf 1744981) (lf 8560145008904202862600) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 1062953972912341052) (lf 16980549845) (lf 16980549845))) (node (node (lf 11342749829) (lf 7526983234382605828120) (lf 11342749829) (lf 11342749829)) (node (lf 1531963) (lf 9150485876150976970798) (lf 1531963) (lf 1531963)) (node (lf 1728715) (lf 1098979471933243404) (lf 1728715) (lf 1728715)) (lf 17114800321))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 9150539907251877609496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 11806208975238779568176) (lf 8265096221399022469198) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892455) (lf 1062939679261163556) (lf 1892455) (lf 1892455))) (node (node (lf 5435940877) (lf 878301993096364056) (lf 5435940877) (lf 5435940877)) (node (lf 97318524477583) (lf 7822338308443889827870) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827885064449117683724) (lf 6493992579054663139336) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718439) (lf 9002866885365735079978) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269899) (lf 1008908582051905594) (lf 1269899) (lf 1269899)) (node (lf 34638441930803) (lf 7527055302971760164908) (lf 34638441930803) (lf 34638441930803)) (node (lf 974871) (lf 936826793187459084) (lf 974871) (lf 974871)) (node (lf 66528306077753) (lf 8707908142365311565886) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 100616656707719) (lf 9297915701458217795608) (lf 100616656707719) (lf 100616656707719)) (node (lf 1126002723126591642) (lf 9371783759039157452854) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980386013) (lf 1071986461069115404) (lf 16980386013) (lf 16980386013)) (lf 3219847))) (node (node (node (lf 2751668233) (lf 3228003) (lf 2751668233) (lf 2751668233)) (node (lf 33538393350181) (lf 8264898036627138740254) (lf 33538393350181) (lf 33538393350181)) (node (lf 7822338331541218279556) (lf 116010288283660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751456828358694338600) (lf 792724797909237798) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1204243) (lf 878297595452440606) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651726) (lf 9372080983420424912926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405532717199) (lf 8707610875103090622472) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941737) (lf 1071953475719888944) (lf 1941737) (lf 1941737))) (node (node (lf 105014031999119) (lf 954873085252239432) (lf 105014031999119) (lf 105014031999119)) (node (lf 9076653869361651925142) (lf 7600923344060025405484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 91263491948556) (lf 8120901717) (lf 8120901717)) (lf 8523849851)) (node (node (lf 57727649128487) (lf 7084333434206809341976) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356146207) (lf 9372080996614564446262) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843297) (lf 6789194530728616263694) (lf 1843297) (lf 1843297)) (lf 3162407))) (node (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907620) (lf 6862972508620426952734) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 57729796874249) (lf 1004399485335765034) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 8707718977986822127654) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220741) (lf 900827139132686376) (lf 1220741) (lf 1220741)) (node (lf 106114751766697) (lf 8264925063722461151272) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223433) (lf 9002803816279254106120) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 855785088431390776) (lf 16577880243) (lf 16577880243))) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 12953526455) (lf 7084369475098456277038) (lf 12953526455) (lf 12953526455)) (node (lf 14564270233) (lf 96761050169356) (lf 14564270233) (lf 14564270233)) (lf 14020088513050675216444)) (node (node (lf 92919941079177) (lf 9371765728147973521432) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691405471) (lf 9298059838636526469184) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876131) (lf 828743699323617300) (lf 1876131) (lf 1876131)) (lf 3359031))))) (node (node (node (node (node (lf 155659) (lf 3178813) (lf 155659) (lf 155659)) (node (lf 101716705222821) (lf 8264979098121896673304) (lf 101716705222821) (lf 101716705222821)) (node (lf 140200686117023) (lf 9150503900445091135552) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925315) (lf 6272640672762163413028) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 9150368773764572102686) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 129756532932668) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 8781713119864653971494) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691241495) (lf 878301994438541356) (lf 3691241495) (lf 3691241495)) (node (lf 1466419) (lf 7822239234749645635624) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 7674674271766769500168) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 1071957873766400056) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368227) (lf 1135030264486920288) (lf 1368227) (lf 1368227)) (node (lf 101717107875993) (lf 7379535394676855488558) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007691) (lf 1062946276330831884) (lf 1007691) (lf 1007691)) (lf 1139548161054703836))) (node (node (node (lf 1089541) (lf 3424585) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 9150485864056349065240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9371806279240076607646) (lf 9298167929425630068808) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6778560549) (lf 7010555471708161441828) (lf 6778560549) (lf 6778560549))) (node (node (lf 113811198697607) (lf 3408255) (lf 113811198697607) (lf 113811198697607)) (node (lf 61026049810447) (lf 7600923336363444011038) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893197963) (lf 6272532570977943535624) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 8781478934883053535274) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410057) (lf 878304194132918326) (lf 3825410057) (lf 3825410057)) (node (lf 16443138197) (lf 9298077839840896450600) (lf 16443138197) (lf 16443138197)) (node (lf 134704738771141) (lf 8707800026287440527368) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 1098986069003108412) (lf 8523800631) (lf 8523800631))) (node (node (lf 8412490009117514285188) (lf 9297870665461944008728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 94905178124558541550600218) (lf 9298077843139431333934) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056347) (lf 129749620326412) (lf 2056347) (lf 2056347)) (lf 16980582625))) (node (node (node (lf 2617368583) (lf 3490135) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 9371954879332323426328) (lf 1417261) (lf 1417261)) (node (lf 565315) (lf 9372063005305799114848) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 8560226089090658467876) (lf 15638257831) (lf 15638257831))) (node (node (lf 663567) (lf 918841536568459288) (lf 663567) (lf 663567)) (node (lf 105015105904807) (lf 7822347315643144585246) (lf 105015105904807) (lf 105015105904807)) (node (lf 990906280989769924) (lf 7674584199774221926408) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040714415) (lf 9003074050948594499626) (lf 16040714415) (lf 16040714415))) (node (node (lf 12550627475) (lf 900827140743299136) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407855654) (lf 8264961094718503436332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023641) (lf 765702099425329164) (lf 2023641) (lf 2023641)) (lf 13872496542763149099064)) (node (node (lf 8486322024707362447522) (lf 7084324427007554584600) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1423172670715281452) (lf 7822320307239519846454) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 16980353229) (lf 6789140487533087719438) (lf 16980353229) (lf 16980353229)) (lf 3244301))) (node (node (node (lf 110512261111943) (lf 3342697) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926672416781) (lf 6862963501421172195358) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302198343) (lf 129757338238988) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 828753594928267302) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220629) (lf 918841536971112478) (lf 1220629) (lf 1220629)) (node (lf 4362477615) (lf 7379472340983537303592) (lf 4362477615) (lf 4362477615)) (node (lf 8781650092016033906830) (lf 765686707470549000) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1908945) (lf 8781505959779352690736) (lf 1908945) (lf 1908945))) (node (node (lf 8191210140077751713934) (lf 954875284275494988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737953558569) (lf 9371810775139363586092) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901705) (lf 792726996127137804) (lf 8120901705) (lf 8120901705)) (lf 17114816755)) (node (node (lf 26940786647049) (lf 8264925054926368129048) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216705591) (lf 9371864826031473524794) (lf 69823216705591) (lf 69823216705591)) (node (lf 876645) (lf 828740400788733966) (lf 876645) (lf 876645)) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 7379562404179991855128) (lf 128104447385737) (lf 128104447385737)) (node (lf 105015911243935) (lf 9150512907644345892928) (lf 105015911243935) (lf 105015911243935)) (node (lf 1597603) (lf 7674593222366639472676) (lf 1597603) (lf 1597603))) (node (node (lf 909820593553129611) (lf 3449251) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 61026184060971) (lf 7084369466302363254814) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443769540) (lf 747672307484426248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792233005) (lf 7231916403891613597738) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671546515) (lf 918828892922937388) (lf 10671546515) (lf 10671546515)) (node (lf 11289920815357025861650) (lf 7379535391378320605224) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15101206729) (lf 9002839845076273135624) (lf 15101206729) (lf 15101206729)) (node (lf 13724936103172250566740) (lf 8707746009480191049784) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 55528088969221) (lf 6198817661073102192664) (lf 55528088969221) (lf 55528088969221)) (node (lf 12953526425) (lf 9297996778346138517550) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 101159096745996) (lf 1810643) (lf 1810643)) (lf 14093884496544365527102))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 96218878664843) (lf 8265060162915189489688) (lf 96218878664843) (lf 96218878664843)) (node (lf 4362592317) (lf 9150539935839179931724) (lf 4362592317) (lf 4362592317)) (node (lf 15638241445) (lf 828752495416639524) (lf 15638241445) (lf 15638241445))) (node (node (lf 927837190347636870) (lf 3539327) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 61027123585039) (lf 9298023791147809767454) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928551710789) (lf 7674485120582419595272) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438094895) (lf 936842186350624810) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 972878684850667668) (lf 1008913531129298998) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16443023509) (lf 9150593959243499175976) (lf 16443023509) (lf 16443023509)) (node (lf 8117540287063797563540) (lf 8781713103371979554824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783987) (lf 1062977062656868412) (lf 17114783987) (lf 17114783987))) (node (node (lf 88859811120685952419553314) (lf 6715371531134182948888) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 138001528610987) (lf 9150593962542034059310) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321741) (lf 1071961172301299724) (lf 6510321741) (lf 6510321741)) (lf 2040033))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416811) (lf 6346436652957855711262) (lf 59926672416811) (lf 59926672416811)) (node (lf 1613893) (lf 828737104602660872) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 8781713118765142343716) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435924489) (lf 1008913529116033048) (lf 5435924489) (lf 5435924489)) (node (lf 131403384971407) (lf 8265096195010743402526) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472298815684) (lf 9002749773083725561864) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1958125) (lf 8560118009296671146032) (lf 1958125) (lf 1958125))) (node (node (lf 14765211796) (lf 1008911880586788928) (lf 14765211796) (lf 14765211796)) (node (lf 101717107957927) (lf 7379535393577343860780) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023623) (lf 855774093314916364) (lf 2023623) (lf 2023623)) (lf 16712114409)) (node (node (lf 1384489) (lf 7822194189957278826520) (lf 1384489) (lf 1384489)) (node (lf 35738356244535) (lf 9371864823832450269238) (lf 35738356244535) (lf 35738356244535)) (node (lf 778319) (lf 747675607495917582) (lf 778319) (lf 778319)) (lf 3293461))) (node (node (node (lf 110512261243017) (lf 3260781) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723149) (lf 7600833264370896437278) (lf 59927477723149) (lf 59927477723149)) (node (lf 15503843527) (lf 116009483075620) (lf 15503843527) (lf 15503843527)) (node (lf 16712016041) (lf 855775192826740774) (lf 16712016041) (lf 16712016041))) (node (node (lf 10268876947) (lf 1008913529518686238) (lf 10268876947) (lf 10268876947)) (node (lf 11215908654132681343016) (lf 8264916056523206393896) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5436465229) (lf 6789194527430081380360) (lf 5436465229) (lf 5436465229)) (node (lf 1071986469257216176) (lf 9002893910262034235440) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 532511) (lf 1144026468625399884) (lf 532511) (lf 532511)) (node (lf 66524279136297) (lf 9150503889449974857772) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564368585) (lf 882798990016725004) (lf 14564368585) (lf 14564368585)) (lf 16846250171)) (node (node (lf 57727112224777) (lf 6863008534118911098904) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638307647519) (lf 9371954898024021098554) (lf 34638307647519) (lf 34638307647519)) (node (lf 942187) (lf 1062927584633257998) (lf 942187) (lf 942187)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 8560081976655523119240) (lf 8265006119719660945432) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140200551833775) (lf 9150593972437638709312) (lf 140200551833775) (lf 140200551833775)) (node (lf 7852597349) (lf 6494019616045590200356) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154370575) (lf 3375485) (lf 3154370575) (lf 3154370575)) (node (lf 34637904994319) (lf 9371765731446508404766) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443769480) (lf 74770817318920) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 110016824868412175078228012) (lf 8781442906086034505770) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282159239) (lf 900827139535339566) (lf 12282159239) (lf 12282159239)) (node (lf 12550824083) (lf 7379562412976084877352) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 1062924286098374664) (lf 1728707) (lf 1728707)) (node (lf 16712114405) (lf 9003074058645175894072) (lf 16712114405) (lf 16712114405))) (node (node (lf 10773348923200854310916) (lf 6862900447727854010392) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16711622809) (lf 8265006131814288850990) (lf 16711622809) (lf 16711622809)) (node (lf 1827019) (lf 1044936275599491084) (lf 1827019) (lf 1827019)) (lf 2089213))) (node (node (node (lf 10000343173) (lf 3457359) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498123) (lf 8265069170114444247064) (lf 129204227498123) (lf 129204227498123)) (node (lf 4362575929) (lf 9371954907919625748556) (lf 4362575929) (lf 4362575929)) (node (lf 16443547845) (lf 882795691481989156) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739465) (lf 878296495538143256) (lf 1006739465) (lf 1006739465)) (node (lf 97318524510351) (lf 8265042151815214858270) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 7674512142180183867400) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 1098971775351881770) (lf 17114718443) (lf 17114718443))) (node (node (lf 3959676955) (lf 900827140340645946) (lf 3959676955) (lf 3959676955)) (node (lf 134152365310100) (lf 6715398563727063498796) (lf 134152365310100) (lf 134152365310100)) (node (lf 729159) (lf 828740400519954444) (lf 729159) (lf 729159)) (node (lf 16577781943) (lf 7674728344649111994430) (lf 16577781943) (lf 16577781943))) (node (node (lf 100617059377319) (lf 7822176175558769311768) (lf 100617059377319) (lf 100617059377319)) (node (lf 1126004372998078634) (lf 7084387493895012302902) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369933) (lf 1044949469739221004) (lf 8389369933) (lf 8389369933)) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898317) (lf 7084306415907579953182) (lf 33538124898317) (lf 33538124898317)) (node (lf 97926681115943859833552900) (lf 116009482878988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757368004680) (lf 8707628905994274553894) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 401417) (lf 1144021517937393688) (lf 401417) (lf 401417)) (node (lf 131404458745999) (lf 9150593953745941037086) (lf 131404458745999) (lf 131404458745999)) (node (lf 100948774286038799349235726) (lf 7010510420318724866056) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958097) (lf 936845484885508144) (lf 1958097) (lf 1958097))) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 100617327796375) (lf 9371783753541599313964) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 1071946878649925644) (lf 1777753) (lf 1777753)) (lf 136904835801273)) (node (node (lf 57727112241189) (lf 9371720692151699734552) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356211759) (lf 9150593966940080570422) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827023) (lf 765690006005432334) (lf 1827023) (lf 1827023)) (lf 3260709))) (node (node (node (lf 900812294652502150) (lf 3244399) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130303739125925) (lf 9297933719155262193694) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 1062972118612672548) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 1062940778772791334) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295441557) (lf 1144021518340046878) (lf 14295441557) (lf 14295441557)) (node (lf 106114751783081) (lf 6715398561528040243240) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750395977) (lf 7674638242969750470664) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 8781713125362212110384) (lf 16577896691) (lf 16577896691))) (node (node (lf 794649) (lf 1135020364117164099) (lf 794649) (lf 794649)) (node (lf 66524816023577) (lf 9298167914032467279916) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711950553) (lf 1071950177184858124) (lf 16711950553) (lf 16711950553)) (lf 68726792364093)) (node (node (lf 57728185999369) (lf 8264961083723387158552) (lf 57728185999369) (lf 57728185999369)) (node (lf 96111964126363120197550110) (lf 7822320312737077985344) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1925349) (lf 765693304540315668) (lf 1925349) (lf 1925349)) (lf 3195187)))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 7527172385566955733016) (lf 1400875) (lf 1400875)) (node (lf 9371810785588751548590) (lf 7822338331533634011208) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7315693637) (lf 8560054952304818077732) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911371) (lf 3473789) (lf 96217938911371) (lf 96217938911371)) (node (lf 25841409253391) (lf 9297996769550045495326) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893214411) (lf 1044909887320064008) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 7231952432688632627242) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825410071) (lf 1008913530592428078) (lf 3825410071) (lf 3825410071)) (node (lf 12416606357) (lf 9150449844055423057960) (lf 12416606357) (lf 12416606357)) (node (lf 64327135043605) (lf 8707718961494147710984) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 1098982770468175932) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15369314469) (lf 7600770210677578252312) (lf 15369314469) (lf 15369314469)) (node (lf 34638710399027) (lf 9298059828740921819182) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056403) (lf 104457765879820) (lf 2056403) (lf 2056403)) (lf 2089185))) (node (node (node (lf 13221666949) (lf 3473749) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695816810658) (lf 9298113859841822457880) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12953575609) (lf 9150593983432754987092) (lf 12953575609) (lf 12953575609)) (node (lf 7449944167) (lf 1071946878650122276) (lf 7449944167) (lf 7449944167))) (node (node (lf 122889) (lf 837759151089598488) (lf 122889) (lf 122889)) (node (lf 131403519221927) (lf 8265060166213724373022) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 6567779555349635563528) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911055) (lf 8707800044979138199594) (lf 16040911055) (lf 16040911055))) (node (node (lf 1532059) (lf 1008913531397734458) (lf 1532059) (lf 1532059)) (node (lf 31339772796967) (lf 6863008545114027376684) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038938879508502) (lf 1062927584632881164) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496543863466164312) (lf 9003074061943710777406) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 127005875314855) (lf 9371702677753190219800) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738222026797) (lf 7600923349557583544374) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843421) (lf 1099008059235991564) (lf 1843421) (lf 1843421)) (lf 3252619))) (node (node (node (lf 4899151881) (lf 3342691) (lf 4899151881) (lf 4899151881)) (node (lf 26941055082509) (lf 9150341752166807830558) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 122607358050316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016103) (lf 7010555472807673069606) (lf 16712016103) (lf 16712016103))) (node (node (lf 3422724115) (lf 819744752982736926) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715618958) (lf 6420241649148895789096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297862) (lf 8781397851398063046664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906709713) (lf 1098975073886765104) (lf 15906709713) (lf 15906709713))) (node (node (lf 999886538786652302) (lf 1008916280780783688) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9076626847213796245654) (lf 7822284272944942678060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385241) (lf 855775192826560524) (lf 5973385241) (lf 5973385241)) (lf 8389615675)) (node (node (lf 31338833174537) (lf 7379481339386699038744) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823350956079) (lf 8265006138411358617658) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738600517712) (lf 792711603769704462) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211559))) (node (node (node (lf 1812045835) (lf 3178869) (lf 1812045835) (lf 1812045835)) (node (lf 1062946280693907620) (lf 7084333437505344225310) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99135164195684672269221896) (lf 122606955495466) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846282987) (lf 8560226090190170095654) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295408773) (lf 1008913530189774888) (lf 14295408773) (lf 14295408773)) (node (lf 11879686313) (lf 9371729708147047514152) (lf 11879686313) (lf 11879686313)) (node (lf 114912858317001) (lf 6789203534629336137736) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315699) (lf 882806686598266936) (lf 16846315699) (lf 16846315699))) (node (node (lf 319523) (lf 1117009268907638868) (lf 319523) (lf 319523)) (node (lf 12416639145) (lf 8264961095818015064110) (lf 12416639145) (lf 12416639145)) (node (lf 16711884953) (lf 855780690384781324) (lf 16711884953) (lf 16711884953)) (lf 14020088513050138345532)) (node (node (lf 97318121824393) (lf 7084387477402337886232) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200686117051) (lf 9371846814931498893376) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925351) (lf 855765297222090772) (lf 1925351) (lf 1925351)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p24899 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1c13782571a4e33a433e82b3048102d605a8d12861b037c18442a9853a0aa467440b5816a346c32e8d2b061a0e7c34b430d830a068466c80b51a360c3467482a910d2341c21583410cba34ac0bf8c9d0be21eec15c82b71a5232bc3218047036a1f743dc8807078e09bc7ce45f199b206844348d07016a346c1a0865d1a5618e40bf8b69196e06140088087034e32bc0e7820b064a011c6928d010932037c2f847bb830a08f47be8325027e0ee2154c28705560aa47c7430d834221a468380b51a3610ac66c817f053a0e841868c9c8be32dbc184430d8102095c1e382231f42201a05ac65d1a561b946898d27016a33a412c867919b205fc5b48cb7034221a468383251a02037c19f83a306121fe43df87eb04770d4411440b58cba34ac3728d130c7233640bf8b69196e06844348d07030a0ad411d81a7039e082c1928d251a02037c19f80b500f6021c6578c9d008e00b424c87df0f7a1eec3fb800d0be20c3205accb71a02037c320817f18a63154120823d0c0e1a1c341839d075a34a418487f70f7a1f7c0d78499055a010c657802501ca15440ae84df016908ee6938185002201041208c9d1a42132434184b704de08ec694470f9e8e03a234bc3251a01197666c8b69196e06843818d130cba349410586b11a42147c3708b6a8cbb344c32e87751f3919760d088691a0e1cf430b8b69196e078432086970cba11cc435870f110a1f043e788809f4b1124020863b08bd22060d0886916d232dc64e802d1e8e03b2435c51d0a3e3484384c449008218ec2304697834221a4683873d0c2e2da465b88630f7a21ac440870f0e12147428f85ef1a421124020863b08c612b468986e51a4e1a5c1378c9c9f471f743dc88610cb12dae64e8d2118a6349c26484b704de2dac2e285349f43224c3f34f9f8dd234925b4cb691f3b1b946934b6f8fbe22543fb4b69993a2da4674803d034221a46838323065e344c6808d2b04de1dd40c186f30c3a2dbc35881cf03f2082c66c8d25067e1cf4384887f0f721f743fa8499000a0c325b7cd2b1a021a2c0d088691a0e061469084c9096e3e740d381f904163364692833f0e7a2d0c5b7872d06be15243ac4f9d834221a468381850bea17dc317819f1a4a2ba40f08cd905663e6e0e48f99802e09025b4c08104b62da468944cf8a920d82264c4cf0b2213227c8c57d092d2cf67b9815283432cf4690863b04f2349c6898c9d04e633a40d080810cf2091c5b48cb70f9634041928d2b0c3a34ac3ba8cb7005a020433c824718a63e447c9c697012621c43e4c84d0f913e4622484ad08be118c5b8c56f16db171429847cb805a112404081810746037c11487e70f721f143e5809301d612b428e846296d319e40c0832906460cbc6838d011a560e8c30e87750de608a43f387eb0f721efc403887f0ff20f24384836b06152cf664e827319d2020413c8d270cf2060468982470c3e12dc0188b3d1a020e8c114890f921e1f9a59ec031088e0c8c1928cb71a56147c04984570f8e2076443881c921f1ee47c94869840e06143588d2110d20044013803d196e0c741958d011a56344c0c180df0de6147c07587cb0f721fd4187839d07460e7c6748d1b056a08f2486c08104b6024a434c2070d6234840c281a706520c7419585f70c2618d465b8d011a56344c69380df0a3e060c37987750e1a21fc3dc87f5061e0e741d1839f19d2346c15a823e8d630614020863b034d0d460408c9c84772cf448782a1055a33a4657823b010e08f211dc6831a5219f469386870d0a19d46298c5504722cf411d8cd91f220aac67b8d1b07520eb468085a90d620d445a146b1921a0cfc0d58d0715d2081c66386210d2a064c268c86d110e1f521a8c3f908162d6c53681730b7e2db211dc6830d0e08e459e8b69047634a433e8d270cea17fc4878053039a07241a88d1b053233dc0fc8201198e3494310863f0d2a21a418187b9015e2d6c43a84d107be1ac21a8c35107f2344c683843716b52da66948c55195e138c1578b691a361abc04e8b71082629b27cbc6210066065a7cac687011a090a7c9c7c501253e4666c890f05c22cf41448293052a3e3e6578d29010e1a0c1204f8d8d2a1f9c44988689f17327405d8cae816716e42b685e2816302c400b80b2935f0dd41b58377135d3e261b7837913e10116022864103613e1e0d080fd06713e1604685a88c571bec315871e9f07021c33e8244905321f4414428999b233dc1448ce8999307740e88cc89f031754280849f09c13d7609c815e891b175c7ae4485891a12142aa4f7f87520c6c30282449efb1a141204f7b877a3de63b7876d0c213d4e7a981671eef050c01244998c8206ca249c4990a8a124a7bac4490a5a18dc2314681850e025c7ba467f8d0219fc2d44f759326026c4cf4f73827604f40124f718afa04ca7b7c8511edb226c41d4f6b8286023a7b4c49d09753d9e25384e69ecb0e4c07d81309ec7175c234849f09fe13827b0c7651ebf08b41dd4f5d88d213927adc49f09893d666688cef03c233e27abc68304890ede39a8422826b08f4120813f0d0a1a1c2d4412b826a152409543b5876e169c1da4f558cf21a4a7a9c10f0282059a7a8c2d503993d3e0a281609e9b15ac1b887429e973d2c0bd816f15ad3d2e5568171182d3d2609c81609e8f32dc0918d069e8b060415283a10449) (q (ReplayFast.packedGroup 6 0xf24693420382fa092404282230fd6221c3ea8196801333dc1488009073a080c14387e119d20a347a8800d198e19243238d291a4a186c7eb47e199ee0a440048203050e3f62101c39d069e062c0068cc7051a07140e682030c923494694861b1fae33a41d48d131a36097414c87e09faf0034663817d04920a3c7e7c67b1f8f2204112428d873a00346638053195e344c7e787d10faa224c44387e710123f1c674828d010a3efa7e3c00d198e09747e348818fd6221c3ea819280130a441a78cf703160034663817d0fe63f5c4408fdb1f8a09146748fe10c021bc437d81cd038e34ac02982030c4a32bc692808503261f4444987e710b6089c0048fe58cf234a47f1c6cf1a4d3f867eb818b069e3f6c1228ce91f8a1fcc18d80191a2607140e68fcf071a18f432487d11a52224c33d88750fc21acc68d8fdf8f12107a7edc18b0bfe18140e680190635220667b8291069e1fcc7f08fdf00a632bc6898fcf0fa2224c3f388811fb633a27f0ccf705223f5c1a787f303160034663817d0bfe191c7e28d251fb6186c67481931a261f843e88d1b11260b443f38caf110302144404fdf99ee0a441a787f31fb633a47a8cf511a25002633d863f00113d460068cc704920d3c0c58fcf0fa2224c3f38881010a32bc7a882d11fbb34a468d8f458cf63d127edccf705220d3c3f98fd9801a331c1638d1b1a2609743f0cfcf085a0bbe3e987e105dd3f5e1a787f30316005c00f807b0636180468981cd1f9e1f4444987e711023f5667482c91f1522060068cc704ba05f41138fbf0cf60e844408d288fe7062c14387f31f73005c00f81cd0c020c6a3f9c28703161fcc0e6801900a60c6c6578605051a3ee23f9c2870bfe19241228d29051e33a2148ccf7031633643f9828705260a2414a8291195e34a468d80870d060ea412247f399ee1fcc44987d11a263f3e0068cc704ba3f3c1908d2a9fa700346638fd1805e32727e7c17d0c4a064a3f9ccd919ee062c0068cc702fa0c7c1908cb71a2634ac019825d03221f54443886d1fa21fcc6748fcf0d9e34a4321867b1f693f3e0068cc70c4a33dc12e8d270eea3d523f9c00d198e05f467b8d1304ba00cc0c887d5110e21b431287f30d0619f47d4cfa91fa91fce0068cc702fa33dc689825d006606443e988950fe6327405d8caf010e090c7e98fcf1a353f566938d290cee1a4a7e9c00d19ee0a1405d8caf05963e0a7e8c00d198e05f467b825d196e00cc0c887d5110e202466c839d1f923f1c6744fcf885a0bba7e6c00d198e3f2e12f8c9c9f931f9c3ee8225044617ac00181b09f8f0e741d48d1b085a0f1a1e4c39d001a331c0be80b519d20ea468d8d13085a1dd41e44fc5801a331c1238249048633a27e1c7d51f83221c40483c69f7f05f412482229f73091467447bf81020034663802f02fa1f443df82270bce065a3dfc7d1001a331c0178d1b02fa1fac3df87f91f7233640cb81910bd218940e98d2b1a0e344c1d083211a020d0c1854fbb8ade15527dcc7d1001a331c0178d1b1f7234947dd8d010c8e061c0068cc702fa065c30986210c4a189c6938d2b1a421bec2248fbd8d3a18427ddcfb91a4a191c0c387d1001a331c017817d074a065c0c885e90c42189431381cf06160c3c6938d2b1a420cec06f81cb196e003c3548f749f731f440068cc7005e05f430d81969f6f01640e54149807e3dd2004c227001217ca0a3c149028e00927dac1810fba1f9c0d88fb38006089a7d8c16906f53ebe69482d7195d3eb633d8d289f573d1c1bd4fa98eea349a7d3c2c900a609042ff81cc9f3b0e741e38d129f1b0a1c5b580471a363e340d84f9b8b961e1a7c7c17f050e06bc0d88343008e346c1658cae9f1b190c1668d2896d70a1c0bf8341035e06b432180471a520b3c6574b69888e188c28f8456921f224c3fa488587420f1a43fc4ad10fd22061698d1a801b327400680d119ed21fe28e851f10e7118c690486b80aa1552434c44908c51ee633c8181010212dc3dc485f80a607223f0c8950fe51f3e6948caf010e3d5a3e1c1c5038e005c2ff82448f7b191c69247b99f1a089a3dbc90f044d1c2e3e188728d2f224c3ee430d8f7e1f820d0c5f30f86217a05ac6790449010e6748cf705120a2c1a98d1a801b06840c280b503f21f0467480431a360aec00681a7001e07141a98d01061a17c61d18d12861b068405a87c119d207e40218d1b0576061400681a7001e07243248d290cf607141a98d01193a020419d87cf16d232dc18687f91a261efc12b87eb0451010e05a87cf0be100365b48cb70c7234ac0d080b503f21ac4317849310d621a46838d250e7a184c2fa87c119d21f3c6908035088e06140e381c90086014c65780850f721ef468d83531a02037c379800d0e161a5c3db47b986762da465b86391a56068405a81f90d6218bc249886b10d2341c692873d0c261f3c2f88d1b06a61ee23e0c1f9030a0acc3e081a70bea17dc7cd47cf83f206840c28181030633a468082b30f82069c2fa85f7038e0c443dd47c1801e00440e485ff04811ef61d08d128f770acc11f47b99a021bcc186870b0fea1a5e449887e8be32da465b81a1016a07e43588d210be234ac28f8d130dca2daa32ec6e11a4917c605a81f916d232dc0d088691a0e061431c81a700220c9464e8d011a26037c1cf833d08560c243fa87b9100e) (ReplayFast.packedGroup 6 0x4404383e906ae3d4c53447c784a63272231c67d0f7511560e7820119b2344c0c58013055200246838341001a331c0be86290f7e1f4444987dd08aa06bc674864316d634a4341823e81bb346c23180091a0e003466381ed1a4a03743708d268e1b172426344639a36004c2318ce91a2618a41d08ae288c7346c23186458c52344a231c0130012341c0c584631fd21f742f2c8930fa21efa231cadf047a08fc15480170bfe072466c43c98c920d4665781b380a6073206ec00d198e188400980091a0e062c0be81cf03a6336432387bd195e03740d98ce90cf2021415182270fd6221c3ea82919fa2065a0d9c2b3047a005c0e440dd801a3f64663401983160d4c32382010576071a009c247001a331c0be8d13003233a413a8d27193a188401781970faa221c43686d91a5219dc00982911a55004e37d800d198e05f412380091a0e344c00c8ce904ea349c3108c9d005e065c3eb88790f9a004c08c818b03660d442158d1b075203720d9c6fb001a331c0be8247003233a413a8d270c42327401781970fae21e43e680130232062c1ce80dd864e32dc0d980e901ba0c6a1a8c01919d20034663817d048e344c13a8d270c4232740178fc3032d08ee33d845e8033002400c8cd904760a84386423b848e341c0068cc703a61efc3e888930fce05f41a780eb86a2089a00cc0091a0e00346638d13048e062c0be82ff003207b469286470f7a03ac6578d1b010a0a8c2f240198026046412387bf0fa21f4c44988950fce200c11d801905760afc7ee401983160034663817d0f8e071c00c80530c02192418d8caf1a520e74042867b054e08aa1bdcd29195e0d5633d82a7010a089a11dc0091a0e0cec1a9837b0856346a009c18b08c633641e48053057a19140098ce9048e00246838d130f7e1f544438809047607341a98d1b0856221211dc0530f8e191400487bf0fae21e43e687d111261f9c30081bf0c9234a433d835503160034663817d06360e7411d47c78c8a1efc3e888930fce062c0e481c50c920d4c7ee47bd857a191c100885e8c8b0024683818b001a331c0e781ed0f7a07221e4c46319b2004c6748caf07920a8c1538d1b1a52192417f80ea8793004c6748085048e0034663817d0c8a1efc3e888930fce0f223dfc00d198e05f43e346458012341c0068cc71a26118c66c801319d2091c0be81cf03da349432380eb1a3617961d082230fce224c3df8c9c88c7004c67482470012341c0068cc703a6202c3228caf053f011c14f817d10e606c42f285eb03262134231487382fa1f743ef8893112a1f443f481930bce118a405c00d198e074c123817d1a360d04689845511261f443e3cfd303211c3e36a8d248c8b0b0418086450e1b1b6469446458012341c0068cc703a6004c67482470cf60a8422f88930fa219144ee84371a251916004800d198e05f47a38193064e3f12293c0510aa90eae43c880a82b70eac0ad841c88c7021414f822688bf0a8422f435581ba038c1aa445f8c863ed21aac00d198e32dc019870e81d7062c15d8353038d004e12380091a0e062c0068cc702fa09d46898d27193a188401781970fa21f543eb8893110e21e43ee886d0f9a3f9c7f48fed196e0d540d9831b003e004c01180dd048a03ac2fb86750a3a1a5425684b710e50d560068cc702fa188401781970fae21e444187d5110e1f1c0c585f90c0a182c37886fb048a34ac008807b0eea1c3443f809283670cec64e800d198e05f412382751a4e188401780091a0e065c3ea88870f8e1f4444987dd0316314c62a81b30022008403d823701260ce425684b71a4218dc231845f0c22149c31e873708d6125c2aa86470c8a0d5466c8d291fd6346a0d9c33b193a344c0048d07001a331c0be824704ea349c310802f032e1f4444987dd1fd21f5c43c87cd0fa62254401818b1eae34a40d98d1b08563eac0f68f9e9f5700247d58d0683670cec65b800d198e00bc0048d0702fa0d4c66c81d30c8606cc002870e9fdf1f54443886d0d253fb60068cc702fa091c13a8d270c4232740178d13032e1f54443886d064e080c6954f7f83160d4c18d8f7f0c02005c0e64feb82fa074c15581ae9fd3003466382b3056a336468d81d316d53f9e0068cc702fa188401780091a0e065c3ea888710120e741d48d1b08560f1a22ac7dd0fce11527a2c00d198e09440be8f45044634a404282c5195d3f862f581b488af111c25b84569fb309ac689484d9f421f42410c84d10413f5e0068cc704d2344a7e2c6251a553ea634b87d09ea305f40cb47e188d6125a3abc1d719b118a60068629198d00260068cc71a260024314c2691939121602381b488ab0a741d08225044617ac00181b48793089c1a7c6790cf6349c3688d2885231dd43494203801a331c31282028013002418f8cb71a260c84695800d198e05f43128033032e1f54443886d04071b643728fa88013062c0068cc702fa314c62a8cf70012073c0e881e919b234941a786470396005c00c805900ae080c18d831f064217e430286fd196e34ac7e28555006618940cb87570fb219cc4268473090a2084690828d888e147c22a420399ee0034663800903a233640e7834f031607a469286470396014c657801d038e0a1c0be839d06320c7c1908cb71a2634ac019862504060974674819704721f443ea86111126221c31487e71012))) (q (q (ReplayFast.packedGroup 6 0x8ac3f586e1110e349c3ea82550085037606e8d29057e3364320870e81bb17b40098d1b050e0024680800d198e05f43218cd905660af46748caf074a021411587eb110e1fe418540b58026346c14380091a020034663817d05720afc1628ce919b232bc05a8343008e1fac18681b48033037469380131a360a1c0048d01001a331c00c88950fa61fa43fb80b519d203ac0adc39f1a2503ae0068cc71fb2002468080131a360acc66c8343001a331c0be83090002065a05ac17d074a095405a40199f3e1f7c06e8d27001a331c0758d071a260064019832d196d03ae0098d1b050e0024680800d198e05f47f481ed19d20e9412a8881016903767e986e11a4a344c00cc0131a360024680800d198e05f400c825119d20adc1598caf19b2011c1a181d709323ea40ca4019801234040068cc70026346c1cf828702fa065c3e888930fba1f9c112822319d2336415b8343090a32ba001c1b5000608aa009c00d198e004c67487c70031004e009800d198e0ad41638cf703a2336200cc013001a331c0be8019110e1fac1518cf703a2336416982d106f5010e0068cc702fa037200cc0190faa010a06ec32d1f2e32da021c00d198e05f414840198ff20024680800d198e05f42f48019196e037c2f8830e8033003466386251a56189c6908013031e179c143817d007e3dd42568c9d01021eda009c00d198e05f40098cd905760b1c16982d119ee33a46948caf04920d543f588870faa1efa009c019002633a40068cc70f7e0a7c3e88caf11260b5c11d8d288033004c674800d0f8e331a009c0091a02003466382b5059a33dc69486431f1e1f7444987d11f961efa004c00d198e05f40048d07002633dc0f280eb00861f4444987dd01ba336400c815b1a3606cc67482cb1f1a32ba0d9c15b1a36006406e8cd901d6010c3e888930012341c0068cc7002633dc0f2823b053e3eba0adc019050e037466c80eb00861f4444987e70fba0024683800d198e004c67b81e502fa0d045b581af035a33a42f58fb280330024683800d198e004c67b81e501ba084c0758019051209ec56f4019851632bc06e8cd9003203ac02187d1112621d43ee80091a0e0034663801319ee07940c5817d0366021c68d82451eae19d469482950c86080c0d786b308520cec7ef40dd803203ac02187d111261f9c0098cf70012062c0068cc702fa037468d83530fe60a3c7ed82a902b609146578ce9010a0d547f28226851f037468d80eb00861f4444987e7001a331c0be82c705a60b441bd8ce882b7014c0ad821d038903ae0098fcd19ed037606e80eb19d20b24657828b993a004c05d8cf681d70374143801319ee0034663824900861f4444987e701d60b547c540eb99ee0034663824902fa34a433d80ea81bb004c67b81b319d20a2c0048d0708620034663824903ca03720d9c0091a0e004c67b843103663e2c101c0190012341c0068cc7002633dc0f2818b010e08f412380dc836700640098cf703160a6414b87ce80330024683800d198e004c67b839d0032346c2188d1304ba3f0c021415b8c8e06ca06ec2ef00870024683800d198e004c67b81e50f7d00661ce80091a0e0034663801319ee07940be83a919d209243df87d111261f9c00c8d29051e19ec11240198012341c0068cc7002633dc0f28ce904921efc3e8889302fa006414382d31f92336200cc0091a0e0034663801319ee33a412481e50f7e1f4444987e7003219e47f14019802633dc0068cc719d209240c5817d04520894042828900860f22009c00d198e3274017801901ba05f4009839d07523f5c674819101021f4444987e7069e08a2009c0191a2618a43df87d111261f74009815b19d1004e00c80dd0026062c0068cc702fa0ad411e823f003e021c302868306363dfc6578d290676336415680470359056e06e84410032344c31487bf0faa221c43687d111261f9c0068cc702fa0a8c10186d91a5634a4193867b08be0d5466c8caf06a6056c0a542af811616a2151c2c31f5a0a8a154c18b1f710a8e0068cc702fa0a1c1608227010a32ba00cc0dd0012341c0068cc703a607b466c80191a49037632280dc84470a1c1598f4519d1037606e8311054610a406e839d0446073c1544223854610a406e839d04460aa66898fc30f7d088e1ce80091a0e062c0068cc703a607b466c8d250c8e071c1598ce904461f9c449880708523e72151cd1b00260024683818b001a331c6298c5505460aa4689842b16822b941b6834106de07b44e38cd916c634942bf86470396016402b874b0aa9088e0048d0703160034663817d03a607b466c8d250c8e1ef40e38caf050e021411142a986220372151c0dd073a346c009818b001a331c0be81cf055e33a41518cd9055217947e442a3839e0abc67480dd073a0034663817d0402349430d82a3050e0afc7e78d28854700346638d250c360abc67480dd00260c441ce8d1b03160034663817d054607343248d290cf60a947e342a39a3600246838053195e0a8c59d842b1a250abe06e8d1b00260024683818b18aa0ecc689842b0f7e1f44188889316821f741a08fe919b22cec1f88b6706ae34a43ca82af0c960d421abc6490d063e640e640dd9a36004c0048d070316003462a80dd039e115410c8d13085618a43df87d111261f741818b4d12160e846748fe90f7608f459d8fdb002e) (ReplayFast.packedGroup 6 0x223c41346998d3e1a6430847458e8a2224406c8a50ba2228c3c647f9910e1fe2405c7610ba20f9c393878c900f0dbc401c7250e89200632a806108a2120a3ffc7f110451ff624f84ca8a47144c29147fb830a0cca3fbc333066a00f40d343b388d20eca3fac85910811fce6968ccd03ae337a3f8c8a510651fb63b282d6852f062414b47d587e21f523f5c6550ace018423384f309011fa67288dcd054e399200cc4130bb200623f3c5db00311f8e2ed8f4e8fbb39840fb8f588fab06ac1a647d390fa1fc23e7c74306b70d6c44c45ed8bda1d0a3e3c0f101fa00923dfc5db022a05140b347bd8b861e1a3ddc5a509990d6e44d888a86b30d642a9835a886310c439f47ad81ee04343d1c573025d1b462c98595077119ee28987070a4918a638e8530831f176c0c746278af21156086838108a90c261888381066908ae1848aef04561ecc572422b845618a22f6cf6d11150c2633d822b8456179457285ed06122bbc2df874a861308ac2f2830889331c8c0ad42998a2a2dc2115c22b149e0a640b489aa88bf144c228852086f716fc0a842278eba089a14cc29915de16fc3dd42bf914a1ff214cc22b149e05b44d580f502aa08ac527816d1356165414c422b8c4e08ac57a82bf0f462bba15fc62704562bd41bd810908bd08ae368845f0f5a2bcc2d8849915e2158c3ae85d10bb62b8439281091e920f343c688a3114a20e442785df02720afc57685c504550afe3d68af30b6212645788707057d1eee07a81548f5b189c3dd87ad15dd1eee3b3867a8f6f03d43b4c13f0c891d9e2e582ba8e9704e411d4733851e2222395c8a5108614fa387c72f0e661842368caef0d7b16fc15d467b82e2293a33ac3070691197628a8b6c8c9b205c40a464b81ea19162e5814e8c4f2b94313862982de293a313cae115ca176c1848aef0b7e05d44d585790212178c7ae80950f522bcc274879f0a1214342878af515d62ba457385d10eba119c24e828909ae17c645585ef90fa20da2f6c175135517ae1c7812a8bd3176c2098f4e893312643d78aee8bcf0fe422245e582720b1224cc7b10611121628c85a888bf05dc4d5445581ea04ba218c53b090110b62ed842c8017176c201800b00920592005c5db08060b140058141004910b61fe8f4e87ef223c3ff43c98e561ca430843b38d86137a1bdc5d9080e3d221abc7690ece18421aac5190ece1c021a8c5d90ed6104c3ca434f8a2a14c203cc85910ad01de03b800f00f10cf638887170c210c3618883b4861305ec57242ef8ebe0f043be42d786220ee2169c6b70d7a1842166c57f025d0afe2ac85130a4a039c15f42c58bb6100c08a8160858715fc05942bf8272053c2e484fb15d10aee09c8150854716fc0a7429f902e200214cc0f50295037606e883a852f19f41204291909e0a3e45288a285171cb408a831107060d72144c5d10e4e0f6c3c6423b81ea053a115c0f7029d089e2e8872707e61e32112c72707b6056a111c397025d080e07980ef00490796234849683a3226c44c41b3907a1df4447889c835b20ec0cbc89b10490656447883c831f102c08a8f4e82b717443ae80430f1a03ae44c80dd9136229a05ac109025d02ce086812e810b215c42c889080871d743be401982123d3a009c5d50165002e0a18160800b193432585548007061c3268fb680030034663800319ee3f2c005800319ee0a1c0048d01001a331c0be800519b2000469281e90f7e1f4444987e70fea004c18780071f7e3f52009c00319ee003466380011a4a07a43df87d111261f9c0028cd900160a1c0be85ef044a3f52000c0430032341c0058085196e004c0048d01001a331c0be80dd061e00040cb8625016903760048d010de602d61968d2a8027000c67b80131a36344c216800b1f821fe2042c043001a331c0be8f970dba349a021c0131a36000c67b8d13085a002c7e140198026346c0018cf71a2610b40058287001234040068cc7067a07943df87d10fa6224c44a880d10063ec41fb4005800633dc0068cc703a2002468080131a360d0c005828702fa1efc3e888930fba1fd40d680050611002e0098d1b001234041d28ce900160b240018f8b19ed002e0098d1b001234041d28ce9000633dc143800d198e05f466c834303a2002c65782cf1a52190c0d787dd11261f4464e800d198e074412f87be8017000c67b800d198e33640e880091a02004c68d8343050e05f402381ad0fba224c3e88fcd0f7d000e0098d1b001234040ad80091a02006469586f3001a331c312828702fa02d4674800319b20afc15e80431a5232bc042822b0fd6221c3ea87f910ba0c3c000800b032e17cc12a863f01b9000e05a8ce90012340400c8d2b0de6003466380131a360a1c0be834306161fec43c87e30fda03ac65782c51a5219ec321800281d702140238fe1045502d60048d01003234ac379800d198e004c68d828702fa0adc15982b9195e33646948343008e190c1858b6f036900660068cc7016a0064310861b01bb197469340b58bd6037469480b50da2349a06ec0091a02004c68d815b050e0034663817d008633642f580091a02004c68d83430cf633a415b8caf008e06d43ef88950fee17bc185404385660afc7d68ce88033004c68d8287001234040068cc702fa006406e8343067a336468382b3057e0af46748d29195e0e9431f80851a4a)) (q (ReplayFast.packedGroup 6 0x24262c384be8e531ca438048158b4a132a403c46710f901ae7bf806a8c8b16b42ac84f708a23322241c4610c66132a097c1670147027c051802480d701ac5ac8b6116be16b42ac88a5025e20545ad84f708a2173442888531eda216c34f85210e0624245b188070256016c24186550e7a08ac034845d1e1a1b8c2e5864492131e940974815825e01ac5ac8b610d4a171c40a84e909e21ff45ae4815825e171c352806b16b22d845af85ad0ab222942e6885110a63db442d869f102a14842278f5b16ba119c3d28b631f1604ac02d84810caa08ac03480630b8e24244858b3c902b04bc2e386a50e06191640a8644900f22941c9838104562d04161c655100d04be0358b5916c22d7c2d6855916ca0b0c5ad84f708a217344278851051e3db4097852085872d840b88f82825f22943838b630afe0b0c1cb812f16821e640848b67044e29a27c6c7650f0d3d6e2818f5a8863018432a84309f1722941b287470e861954392822b070e2d027c1ca691efe2dc62e488728cd71c9c5b842238cd61842096c63b10d101ae5b088a5025a01ac032822301ea24244858f8299d304245734223914a03d45b288a516c204b4037822b0afa2d7c2d6855919d22d6c27d822316c61c1c2e6885310b620dc22a8b40844722942be817114d20424111462b866218ac19c4ce99212242c452806b00ca33a242ac5ef10a93e260848132825b229407a88a50afa04b4084817114d13e0e7b986449eff03d44524f7d809a08527bac41902c1271e03980370299229645289c702d21d9c5344f6f8bda14927b2c5cb02a122964e38b6502ee05a45b08a690b7e04e445284e90026178c5af87af0f3e15242ab85b516c62d9c0b087071ec922964e3817716c216fc45285570ad2178c2878b58914b271c0b48a69027205dc5b085bf16ca26ac5ac88a516be3d9e080814c914b271c02f817716c21ebc5b1816914d216d438388a50bc61e7c2a48b6702c23d963ae8723079a1e3445388a91eda216c29281230e853d76080852e9eb314847abc83b0ef1211e42388aa9ea7029457348a58a1a14245ad8b5d08a2119c45285209e8b141c7a24f4f80922b9a7a6c04900e53d2639883150e013d1e2c3878a9b9b1844448c4a50d72137a423c5ef09b114fe391875d0a7e211c454889d1122373233fc75d0e461e2a26ec14502cd0c4e300871e835b120c0d685208223044418944ab8cfe1374255480386e2200a7a2c46909c1399623384d69ca3113c2904859822e21626e6c78b0e7e1de43568d2b8ca21a2c3774d298eba1de2680cf6f0a4133a62e48b3c99bf17c426a4cd9905e20fa666c4db0be21e3a44dc89b15cd33262918f6d10a21732663c1010e3d32de087802498ab1c8c5b8c75d0f192dbe0af8145083d2db62a48ae686270c4c0724b6b893e137a5b4c577169b16fc2f14b3b82022bc257ac13f029d2bce2d687070b9a3dbc2924af1827217140a64aef821e0392452c1ad08fd226e04a84d6912b14d47d2833891271d843c6400980120034199488f836e0d82446c707071521f624e84d490f70c441ac419f8c5a116a0cec19f033a21a243cc469091d21d6027855490cf1c0c345877890b30444012400b822a002a09ac189026920062ad88008fab1c9c3ea47b984b61ee21d9c5070765118e0c384628f8706243e145df83123e9a22bc61f08ad173e1ba8f8888a7076c664404583c60112185c5731ec9060e0c1830a861f060c18741b182fe06c20dac17f036906be0bf81ae845306041144193888e114a0bec17d0325135e2e784d68a4b144c29245218a2614822e6c5cd0bbd1e362e8878c8f1f17443c7478b8ba21e2a3c9c5d10f25136e2e784da89ab173c26a44d98b9e13620c8c17d0321211e42c88469037225440d482f90fa20ba3f7c87d0fdd14fe447853e90b7223c446484591362112416c89b105920164528804901f203c43d484b901e219a3e6c8790f9917ce44985f29093224c43a45f390b617ca2c5c84b0b152116424858a8a7f211429f4847908e14fa576c13915d704240b047918ba21e421c5c7251e990b0e1c582c295d300d45b4485f830e217a573c5db1eb92b960c48f8295c706247be4ae18bae3d9a56fc1891ead116e224845a88c3112423047018a321c02072c51b01c9069e0c281a68397061c0e541cd830e073211ec1890479178e2ea85e28393061c0e441c7830e071a0e2c187038914d628a85348a5f145429745338a2a14ca255c44d09551176224845c89c3175c27042458312091211fc189047d090e0c482428483062412044e38bae138a26fc5d709bd13962eb84e489cf175c27347958bb21e523dfc00d198d0c6e0c5831a82cb176c0b2415f8bb6057a0b0c5db02c11cbe20587be86ab1cbc1aa4a4f83123e523e0c2730f81200627c8800935716fc2ea85750a1e178a451c0e70299226609c8887822a10540b3c5db02cd22161e688838bb63d22298c5710b8a145408085309103164c0a7487f88a211fa298c7190a6121ce09c814c82c7176c0b1486d8e661d0a42ec5d9022a10647a44857820a0d32426c1150aa9210e2e281508c53171428a81010c5121060f18e0a907b2284418c859106120ee3fa88a0832f119c7b4847f032e20b241bc36f0e4a1d0a419c35b0ef913162dd85010989209e445873e904b0e043d648178b2a20562d387868d3f) (ReplayFast.packedGroup 6 0x3f242b24f578b5a3d5a3c0c6370f010a263ae82889fc71a0c80a4b638ad63f8a206c40d16c53dd608a8f748fdb102c3f643b38bb20eca231c27508c5115e0188456a0a704242164fbb8ec20f542f6c7230f19055627284e308e2055228ac5151f75135638385ed0a4112ae278846709a9022604484aa8f9f1c8c3e780428df70ce419886fb0e3d171e0a285db0eca171c2d45051828a057a7aec4490b8a3d72827cf051b1e12dc77f504d8b96401a0d9c5590b6a1c1c0d98524a09704fc1ff8b609c2b229c0e887789c13171470444c5889211342624db5889216e62b685b91eb91fce228868f1b6907a60f487f303c607bc70a504988923822742c7710b5139362ad856712fd38463838c709a5b1c8c7fa47f78412069a229c17102d2233a0f4cd2d1d0a075472641e783d21fdc2298e1103ce336a823c18d1c3609ac75d5045875a16a2730c4f916b538ae80b827c92cb172c2268517027e1d942d4495b92ca13b427b895a92cb259427889589c1315cc70447638ec6176422685170b9604e42d44cd9889a112c66c47f783d233e471581d51cc1082e10587f6a087169c0a8501f81ea052a297c5710b8a14ba7d4c19905fa08727abc5590b9931c62da8f570a491e0629684608447199c111477b8ef616143c04af38ac62bca633c0870d06407a401c56b1f52200a360cc0509f22fe235dc6c10d7618425dfc4d3177d316611e823f002231c23fcc7f918c631641358c66808b05fc0224c898622109263bc04d00e131c62fb81a698db31b462f8c6304ba3162636cc7718da098c6384c7784be09a4642420f8c5e083c323c039034d081610286468ff31fe4136826919112a6e424886090130f841ea8a9a8ff331c41378c76830720243fc8182a0830f34222503f8802111216dc04d00920b6a813d027156140f61f68bb68f73187c3dc46478c8e01340e5503b8c423d4281cc649038d40de02981c497c30fd45f04b9581322e5281ac6770d2940ce02681c8a063191c0e4502fa05e29841f78b0aa05f0fd41f88a52a05b0f841ed83d515192c861f68b20a0570f54530502987e60f9c54c502787ca2f825b3c047055a2d9a812c4ed1019408e1c68444a0430f8458a4b678c8606c256fc37f16cd263e0438ade9097196c42587e48b1b163452e8177131d16360b88169137114f6324885e868f166c2c68150868b0d1c29e8344a03f0b3c120478f8d5e1e3a80ec46709e2135a80dc6bf08de137a5adc55b16b540662b084f10b9914de45588ad0bde01e426a85370b9938966be8e2504da3b6a80bc285047d3ffe3918ffea02b0ae41204e0981ee14ba65ec177116507a665e81e903ba07d465c4cbd997a07bc0eb8cd0997b382465e40e38672038c18d4e1ba02a386c6b582551a99386e12d8e1aa02b369c71e82531d653aee75d825704d2388275dcd7504a23552755c25b1e5535b67558d6d1d76095c6d64d6d84b209bc6b64eab9e3a3aac12d8d9e9dcb3b9480a8e4504ca38d280ac25d04c23c72772ce271dca09ac7695013a0260e941cf8eb0a0273c6c1d18eb89f8b3f147f6c1771fd9404671c8da304be3b5a70dc26d1c35403e341823ea01b018c0124e0983c638227e5c7891f7e3f2a7d3c6711f4d224e3918892a01716bc2e65009814a02840125007827e0542802c1650b4a15442734ae395c60ee2801c5930b2a0eea800c75d1fff1d0c399878a82ab129c01240ff8b8a03fc0aa4cdf8d5e119c24e8cdf0f253ff67b988429eef05040b2816302263dda0a5c14b0b2a05527fdc75f0ef924263bc809112113fe632d884b0fb53fde2e4814e9feb1d844064ff3828a058a7f8c5490aa212527f6c171132d3fae0b884fb13393f0e3918fc282830504087816095df05045774fe98e860d6c3c04fe78b9621ca26cc49d09b13f9611683b488eb11d42904cb7822632da7f1c55d0ace288a7f0c28515ca09ea7efc0a902c53f7654f816914152d6e2d9845116b53f663928fac9faf1a3c3bf4fd58e4a1c8c5ee4fd38d4e0a127e7cfcf1faa3f4c74582691acd3f56124825f04ba35aa7e9c25104a635f27e7cfcf1c4a352412b8e169f9f3f3c6a382631c353f4612882551db53f3e126824b1a993a6676f8d8b04ae3a627e4c5631f913f3601f88689f971c9c4fc42918f220a442e64fc98aba15ac51d4a3d8b5a14922b2ca3d0aca30fa406c80d0b993f1e4fb816915253f1654e8169140d3f0e2d68f6e9f8320ec021486d8eba21b43c64bd58e461c945ea40858e8602142e64fbf8e461c944fe4fb98e461c945ed4fb79f6e26940b88a429f6f05dc0b48ad69f6b05a456c4b5988a22d627d9c5c902a13ec617e82849f5f08d4308429f853e22ba7d6c55d0e0e16d47b748818b4e22027d5c38b1f531ccc4054fa788d2141c24b4f9f827e2d827cecf83091d2036406884e9f331c1c3a14f97802201ca7cac0870049177e04385de9f1f02a42734ae3810e2b8a7c5c76107d61e327c1c03b10d13dfe22685a89e1b18e438f4cd98d86137a664c7230e7d1fb60a287ec96cb0fe45b24b67836e08525b2c13f0fd9084e0dc821296c704fc1888b618ed60ee25afc5c90b512d760a180a102bd01ae7bf806a96b7148466c84c096b316cc7b48cd90a4101ae03585bf02a922962dd850d0bc504ae1c9812a80d701ac4528b4181ee17140aa4a698ed61e52485c46909bd)))) (q (q (ReplayFast.packedGroup 6 0xbba5b5c5bb0a02416c5b542398c221a6c25082390d11416609f8fb2a07b1aa42654fe98b6202162b18084882f1b1420b4fd7845a400a7d3c6cf14d13e761f9903c9ed311442ae85b30a413b4e0378fa6861303d41844137a03e04da66fc7251fd12d6e2db83c51fad12be2db82ee826f12bc09b90c08f1b025c3c647138e361c4c308478d8132278a09bc7a9026d10c62778f68826f05bc4d5813682af13bc26b413782d2286c09b89ff0b6e283c2b384f902ae1e7c50e87230eba2d6c11682f50f1a285422887070a4220e441f8f6d051e20a44458c55044e1e2c21883cd13e21ab484489b28f1b05a450d81370f1a27fa5adc169141e13e403580910d1e1e345ad8a148f1b04fc7ce415782d227747698169141e13e42b385b70e461d741fa8cdf0f1a284c45385091eda004c8618a14826f26ac0b48a0f219601ac0ab82f51da616dc0b484ad07da315445381d1026e285482c85b90d163e94142415793ba055c769c79f1439055e1f484f90ebe055c3918c5519be229c76981370a12004c50a50cb89f205a4048868f1f52228441884bd089e11442dc8a14a0b31d7c82c8778a19314ec43e50c783320e6a3bdc3c50ef53e7608082a28a0b141423485751f3a079220bc735082e1e52862c6c70ddd430e383845e9f0b19c437741359f0a04d23a1c72506d61d0a860c169095e285c0ab90289f5316dc7d450bf867218c437d50bd8e0e1df2644c3bd19120eea85dc5ef107d42e6301860b0e7237fa742c60b0c0e113474246df892a1b7c2484f6f8aba3dba447c4e70dae13822e9cbdb07de2eca257d01f111d04de2e981370ebe12ba245c0490155122603089b6833b122c244819c825b0104096462d88ba116c7d2803b0c5a087285bc32f0f0d038e0718332a16b17d439c50b3838a071c02b8004a16304f412150af811a0912856c67d048513060c2818904f512f625e8583098142ae85583ed07ca2f6a855cbef07e62ee2854c5470a920d7a7d8c1991f610bde17b84448cf7157433d50a78b7e401a852c13f0ed60eea851c101029540fe179903ea12315242a3835f152e4242447c1570f66223a850c6f90ee141d604c84d69c2b01240384adf8eba2b7a138c5f70c0a1c7a110c22104e12d962e2832b20e92b7e70a8c548a87150c2d4488f82962d944478adf02ee1eac4d3509f893a13b435785370f214276357809b09b13df6236849695bf05dc07384fb15e604044d0488f9346223c56f83710e4a039c7d68101159d223e4478adf8f562b62447ca9311de23b44d180e715be0fe43d08adb0e461d7408080f101fa0df41888acf076a0d644478fad0d1e0de45398a5d0466424256fc5b71526268c2b580e7153a1d7c08080fd06fa2b3c33d8707111e20e47b6868f051e222c53983010f422b6c3918fad1f161cfc1bc8a850ca2297456f8f7c96cb05c45b2509789da402a5b2cb65029642740b49096a13b039c2db81690f42291c11388a71eda04047e4867b14752d960b88b64a13741ac3a1458b832a162a84cc23307752d960a5816913ee2d943d08a4696cb039c84c8a07027e0fe4080831116ca3f2451d83b9076a29142d9867b0eb620e4447828f0d1e31544e883f5045a279a84cc5d3026e0fb43b085ed114e040451d84af212f1eac5225095a12a0fb41fa8b8aa12b2fbc1f48bb285330a6455b50938b8a41d614c907496b71c1c5ad5091837a0092847c08705bd42362e28534a11716442d2814ea11306dc16c448d8a0e1232843c3cd18a9420e1f5880c9f531d7c84144cf8a8e133a7becfa903323df4039411182760442842c12318e1420e1e18fd695bf19c40cc8adea1031c1c484507f83320852694c7070d1e34a283ec68f012212fa831c50720c541ee3b0907989f6203283bc75d101911562be84548bd703d42f547478c663f32257c1d11eda16dc2ae87070a4212bc3a34d0189ee114468085cc8ef71a3c3bd44af895e1de2484c1d1105a16dc3478908a0eb3e9429a5073830a0cc2838c0e7029518a62b78628874f08841d348958b96040438e8894967b3c6459e502d9e3211725dec3d907a62ef2422d02d108a2a82837c00f002202aa0f2c5750a0a0792836c40910f541ae1ad87788cc7198c3348356a0d305a45514fd19c5a3f4474a506788221dac8215065955e05a450d5043827e3d7a78cc0fd029537666f78dcb04a23762774c13d02a13b860b488e49d8f3a9439e8ec69da7284c766c169154d37fe22585170aa937e64ff8169153106760ce821c82e725f40b988ea952f062c0c3835e8873172c8214435887210d42178ed51dbe147c6fc4439952e10e47748dfb0a3e3b8254bcdff1e32147c78f4433952e10dc219843b1da52a5e54b8ecd08723bf254bc435085e3b2a422c3d3152d1d1e28985b310891d063a085390e8d418e363890a9c231e44470c5f109b1223e2ae8e10870f105c39a810d070e223a46fc8df11c20092479c8f311ea009211dc13f0475056e1ea83c102b5418620787e29ecf171409f8f66891b1b1c246415b8e4616cc383815aa0bf16dc22884d4a0b31c0c2df9058a0bb05bc4d3505b8a8a178a82cc56d02020d3a82bc115082a220a82ac2eb077e10f2070c11301c2009254bc3cf07aa2a5a814c16f02f6268a800c72320013f0e2b18fc2811316440444fa9871a3ea280ac3db20513f461248fd08acb) (q (ReplayFast.packedGroup 6 0x164c0a84c218ab614920cbc451032d2f9e0e39037038a180c0078f769217141c48541ad8b6606b2574c17713a5218e30c84770326218c32b46cba22e02c232dc4e10d95011631f865b10c21a5c15080449097078c320847b0c3e212c022428d806a0a32076cae9006a147c0764129809604a403841b18c8206c23fbc0390fed2f3e08090929147181435540eda1ee03b23a0c47300e506560ca816f15890656869819501d230ea0cac773184230cc0b78ac5032a05ec3a08c36832b05bc5628139146a0ddc0bc8c370b7e228c6108c3302de2b142da87071ede19ec3928195179e22740c7908917cd308661090d382ea28d2610c16f01ee2b123a0c57901ea434c05a874102f630da3a0cc3b17ce0d948a18c390aba1c1c84481d111161d0c3a08bcf06fe2ca432a89ab1841450e1cb8a3502d61af456243a7877e0e9a83eccb70aa904ce2bf8132897b024434784bca03b119c27984da999b1abc6664585893a41f2099c3990265160e2b184f10b0640743f885ef109e22ac2e685850bd9160e2b187230b0e160c40640f78b8a03dc439514195ce176c00e80212172415c057486d8e0e1c8c4364f478b7e21ca255d0190d5e213c3f8828f1e8e12aa280c5bb0a02131a5acc5670e0e2d62098c0690261427e1ef909ea27f1144775478f8b5e13b43c7479387d61abc3b08792899b172486d84cca27b400c80349ad95fa05c40bb8a5115da26b27d1cfa307d60fd41f88a550bca2c027d1caff16662c540b883e314c2179458543bb828a1dac20983ba9c1f3e8c70781e303a93e8e0c681ef03a906c67d181b0a27732bc23d8df2a273106c05487950b46169c273855102cd12662da870709313dc61c9806f1ee10ac617282b09ea7042c7a95137949e19f41578242951b1c948664a7b8b663dba1e9c41b15d904ae07a812a879f05bc478438187020f3c54683d114f50f3e1e783d714f902fe05f80b919250e061e983809c2f096c70b4b7d9952032c69a43e5970a29fc1f28b7c874b0e9414e834316f50a2e205828aa1330c8c0a54147804a051c84c41ad89f211440d651358d72242a828c10920a121f63f8828f10fa14ec3c540e1828a058488580fd01c205440439002a0631f042224201840240c2899c5c9057544c620284448f1f1abc24e85370f1d3d860a28f60a25f0e540cc822304293d862078f609137119c24e889a80b301640e4512d8af22d32166c10901ea0e5c166512b88162bb2894c1151105019608580651ee1449e3508610a1df04540b04b2387d643ba511c24107f6090a244c48900ba2c8a244c489144544962588479032508a633c822880af000c0e580570aa913462688f5096df2dbc212512397f213cc6065121802e004403a4ebb802e00440384e1b9c363aec13782591a8d447e08a8ffd0b4e059a7efc4051fbd447680f89bb223a2cbc0b486bd14bd447680f81771375080e05085c9040621ca074c1390c95037e06f80e8a05340a44cc8171142d444e1fd91129c5b087410a804d0399206e043823c88b3172422c47df8c3201140c9881b0fbd38967128e2ca237018427c800ca11f08fc8478242a233176c09c8f7e81e703cc0a54385870a1eb2158c1ab0561432614787f10d5e43243c5511789be138c23880aaa21704e40b14e25a216389412e825f1b4d38968858d8704d23892885c26b04da09846be4e2d9c5a442c6a4826f1c49442e132910a9c5b38b46aa82631c794456342823ea2270bcc222487989fe21e2857c72710193ff639a87949e1b05d403546878d0e09025decf0d06691cce3998288908b2ef442240898b4a022251ec55914793f6e34390ae85530d4c16383a905523f6c122453f8ba214fa3e5c2570f9503fe07f8ffc835b156c0d6419789d6065a888c77519f92c3e02e8b0e9753026404b8ba8a21f1aa4266510d8d52142c2654a69882229a2885c2671a992c8e02f8b228eff1d743bf51098cde0872883cd3d019a378a882c36d0fa9310e2d885ad1885440e3368492a2030074010844b01561382864c4ed219143fe07e8152a1fb0ddc1ba89b4976f066419843e987d22eda87dd04300d53dfe28b8f7e9e1b3c3419850f989ea2fd2839c18b20e543de3e6881e8a37146c28c831aa1eb0bac176822aa1e719c424750f1893e418a0ddc1bb0429394632d819310c7206c431411181e20442448c7071ca1121624f84ff12151166281849f2036175c2348891090a1a8422c8f5a890b18447bc84849c8f198424941d59a4a391c0ea8e7ea13f16bc84f485590aa1732877c7610e8943b63198868a1d704d404582408f030dac1bb89f687b300fc3c0438187b20e02437c3ab10dd203e40787e4a0430f4c81047458e461d12874c18b030e0d8a5dec3e11779439e09b8a1ea19f0c4486747bd831606241da471d8e3a1ef2872c16b1449438e23384eb08fd43860cc822d04f92e6e1f48b9aa1bf22a442d873ea1bb315406e867aa1b716940a8452780aa149a38ac7151e91426e391875d09aa0214258909aa1b320547d94f998aba3e6282fc56720bd0b0e2b382c2906f15743838836a1af1c1c3a144838906131a177c70705dd08ee2e4823aa1ab0664715438187ba2dea059c3810165434e2df823aa1a316fc57a50cf88123f92866c0e71f59432e02980aa900f13ac40350c381ce19ee2da867aa183143400950898b6a) (ReplayFast.packedGroup 6 0x26ac0b785b911dd055e03a833b0eca055c0ad857d135625d4102c021003a176c0848aed15ce0f4c85c415b82b608121e9c41b015d0f3e383882682b7112400a844b003a15d44bd850f092101d619d80750f3e16fc3b2839d0c0e182c3d48db50ee244641e983cf0b7e182c1ce86070ee244642ee80150046008400e815b12da04dc479415b8b7e182c1ce86070ee244640b788e711ee056c47543d38b7e182c1ce86070ee24464286912d02ea0e9e0b788b081d703ac3bf4075867601d40bd895e870f23f4459415782f60cea03ac33b02f601d2095c703089225ac3838967021b0404846407580ea25a43b289850086119c19d84f3040a11fc0868811102620143f8828f10b61a7c26b901d1f761fac2c48587131223fc0ab8387125e1c941b58797130e04ac7cc897c82af1ab41ce86070042180c00e8245123e02bc1e882e702de0e9c47789131bb60bfc0e68dd305421fa2086c765130a008400e83d3123e02bc1e8815706d624bc086816f15ce23ba1e9c975130a0f4c1ea8481125e0dac0abd05502ad120620a8aec88ff025404c8ce911dd08160ba88ce82af2ddc489412b8b82412203ac765130a010c233833b089212b4275851100ea04ac102805f08f6233c0ab809b0182247c17c8eea82af010c24e8765130a1124010801d02ae37cc2f780ad015e22ac7dd83d387a62622102c0430eca2614256851109d601d40958449002a008400e820500e6000448f80af013644ea102c4eb093a119c23f9075040a23ba23fc567089220d434f847f08a22322102c10909d6226a095c4eb093a159c2338b870256120441187f1051e201c26b90751f761ab404a809b11de262448f8ddb05f2106c000820505bd04ae02d805f0256233a5c3c4491e8211444be8b8700be38244674b8788923d04228897d002a00746928e0900e501d64c280150c0617ec00e867311fe01d432a80611a4925d60b788ee892301c4248433b970e1d944a98043208e254427a833b12ae25d470d884f051e224c1e68aec8677411c4a88975170e008400e810907a60cea823c79f170e176c1ce8517027216fc3d48e84970f1d944a988e502e22e1c4a84f7f8ade3d7270dc4491eae38244a64ddb8832447a413c77d03a2209a680c17712a12e1e2ee8137129205a4286912d11892dde2e48449089a443a4bdc449089615d428790f292f304540b248fd80be017447e497182e223d23b2c9710eca407c3d8897582ee23124b9c5591a0125c63d787650f6225424a5d0471c3524e60848021003a2e1a495c17112a12326704897c8ecb23240b7876491d31d843af898c919305ec0ba839d059a233c2ed85170b7e04e43d3879b1d091d960bd87af11dd16e608a8021003a415c19dc0af15cd010e0218ddb12f505b62ea85bf027e3dfa021c33b119205b44a588e9008625e45bb89728b3f1d9451e404392e60cec464816d129616e44b88043112e2274147885b0512422449589750e5a15dc2cf404382da252c4b980430782429c49c40438b7225c42da80430e0e25d43d789728b7311242dc89728b3f167c4744973867623240b68973129542261bb87231f3112e63ba84b892e705e44b948e982d623a219dc16d12960cec0b788e8977b04fc210433b9bb62ef44b985790baa04246ff833b12561cb48a0433b9bb62ef44b985790212175419d82cd21713f0e7cc8707111607448444ddb977a1e7c4b94bbd82da05ec4a54a3d8bb605147bf416d82da1eac4bc491b8baa25920b6c7b112ea1ecc4b9891b06ca05b44b887070296039c7e187a112f50c6e38385b10ac6426a0b6c7b312e60c6c2248e091eba23242a4816d085a23a248dc31b1ece41c43d8897512e21c1c3d98973147a20e41478af30ee6182c2fd871f0c0e008400e87a112f6437433f83cd088a0bec180891b015e090406382a51bb50c6e3d589790f6225d485a892b0e4a008c305831b177a23241b890e311d22cec4b890cda19a052a871c7b10046182c85a831b0f562ef446487b302da25ca5dec4490c160e3c70480f5177942d680f88c90f6625cc2f2816d11d13ef62b9914c970f2bb45738405015d167e2ed81151bfd16662cf85990aa927ae5d983d117dd277e3518fbc91730af442f47ff807a069a07dc10901f51b3613e86cd03cd1f1e37b90b50e3d1e8e35e81a08807119c228849d21c61ffc26b41a187fa10143d881a11716100c0bb80f713b5100e20283fd080e2e4420183cd0f4610141fe8fe701ea454a3d1cb890b5a2e342b18b7b0e4e2e3c3ae817721ba21b440689db01ce0d9427e80b50afa2e1a0d0d01f034103ee07d87a283431ec42018405080e0f343b381a102ee27b44f588bb117227a47e587610b62158c40684f509fa13ec4f189df13c23d8c5b880a1014a1f1a0d0c403080a101c1e68b7f17662ebc4f381a11761454e0bb89daa2a305dc4f541a18ad60dc44368b3b1759048e09190dc82ff05fc32181a0a29f40dc57350d38ece27525bbc5bd057529de3d489d5a03e27545bb816914ed2dde86986bd16ed434e80f90d2a29b03ec299465d8ae219728a5c10920c1452680f914899bf15743838cdea29326ac4e485bf02d20aec5355147830e061410a5145856e206a610c5b51841450e2c98688a20b04148824b3987e20f9c59c420b84160cca87bc1771321434e0bb89d49edf05a45394c3b8b4e))) (q (q (ReplayFast.packedGroup 6 0x1704183896906921dec1eb891320ce247a0b9c5db12ca261c22485c50a6a28f4381876b0e861ccc4c4416d919e24bc392895106ee261c0738fad020225f20b1c18f00450586383900082b7008c0a2837a8087008c2ed80790e7604240ad8161008615e40b9404382c2008c0ad9053021204ac2ed80790e76010c226851712a22624391818f22961f9c49790b9123e0f341b585570ae615f40b686af12fa257c455886d0bde261c40382dc82c3008c00c815b804604ac03a893f0f3e180c03c873b0212176c2bc8dff0c161ce409c8109004200740b0815f082a02ba095c0230256407c03a878f07fa3fcc0c7815b00420074057807905f6005400e80730e76180c2fd8445071a072c3398cbd03ce0c747f281a682b73dfc0ad85db00f2010c4b2817711a6232c0b188c709da06868388af282c7176c4b288d316e2039c27a8af282b701d43c7412b804601d40958935047601d4011812b126a01e42b180430892042409c8e0915da2b9c49d83cd012a16b40ad89372032160c429894510b61d8c7ba894321ae249a0adc0230afa01e439d85b9040904ae03c80430256056c0bd89570e46058c4aa85b11eba15242b789470956418448a4173831e42e20b1c5c30b3d056e03c815b0e76167c2ee812b0f69056e09585c902c6176c4b2815b02f625520adc04300f2158c0b99097109e0a3c0ad8549110a31520b9c5c902f625220b6c6af07be1e420adc12b0b92056c0b1c95712de010c03c8563212e214c42d85db12ca06843a1818f1265056e2e485ab0b2604ac03c85630bb6010c391896502b625244a6895509da425c3ae884f10a2203486481d1079a245469490fa82b7176c4b280790e4616ac2c985630086056c4c089670eba13b484b909f101a214448e83cd03a2410c5ad891082b701e42ed8965031e176c39d90b9021205e446988bd118e0dac18d415782b62572095c1450892112c209876b147a16ac2f481630a92154c04a83510d5a1b5c369848f0b8201e42b1812b12b62152086c10d06a104ae021895b09b2136c2338958821b154c2f4402382e623dc03a88e30046055c47a4023808605b4477810d09ea05cc47b8023002a0074010812b11be01e42b185b10b9a214c42d83090f422392184c72508920dac3a18f990e06135a0b9c0790046005400e80210256237c392816d11de158c03a88e3008605cc3d588f50b621d7418488dd07e213d4406430980ea238c03c816d021a008c00a801d004204ac46f817307f60bec1c7844482e723940b9853711e905ce1ed836b11de158c4368f6702e504ae086807511c601e4184812b0a6f0d1c4b2412b8e76182c2fd88250e3d043603c816d00ea238c0218023002a007401088ef116214dc47a810d11be13d429c812b15e914e62d885630b9a213c1478311081a1b4484388f6821b16c42b184f50b9a214c42d8449111a0e2c4758703021914de45888ef0f5605e447244d79f7a23aa0b6c07511c605b448d88f482db36d403c87b311ca01d4471804311d61c1c2da855d0ee6182c39d85fb0e3e00540118021003a05b43ad876b11ee1c8c26b8f991ffe21b444586af07b6074446e88df0efa0f1486788da89af00540118021003a0dac1bb88df061222c203cc5890f5e01e429b807912ea01e403a85c7127e14e426b88ce8a7305d429c45c78f5e162229cc5890f5e01e429bc9510f62162216ec5c712d108ee0bc88c082af17644b240798476162403a80430042007403c80ad0f4a055c16e879d02e21fa216ec6ad008613d40b888e711ea23dc3ae853682af25c40ab81710f3223da0abc15702e21d7427a86070bf6239c47185370d5e237416e88db0d561a3c0488d3e82af13d404c815711ce238c47a87990b5e23dc3ae85370d5a0b7446d8585105e227c3d88b5b11c90b7617a82dc8a6f16bc24e853710fa1e2c42785390b990b7611682dd07f61fa23f5c91908a2245a3f4c17b11c901e62c48075004200743d887e902ee05ec03c88c48eff15ec24a423b8b1205dc0bd823b0f62231211dc23b0efd055e04c81568fd305ec49a477f80ea05ec49a877f0f1f05dc460477f80ea24e40b888e28ecb16ec26345c18ed617642268517027e2d7a2c4c5890f6617022c4c58911a205d44a945c18b1223440bb89848b13162447885c102e226122e0c58911e205bc3d989528b1301d44a084d78042007403cd051229602ba03ac0790eca01d44c2901f02ee234203ac7b300e91246383897c89031c8c1e9447f87ce20321e9c5630ec2420a03cc0750f6601e219dc329029501e680f845300f106864c187071319056e383896280f3407c03c412b81ce040457988ea80f301e4458807502ee1ecc477407980ea1d941ce80430a2e008400e85db0272179480f86bd0ece04ac17d80af15ce442c2a487a3080e3d7474285c900f104ae3d085e50272176c1ce85171d0a23a42d585c50b923f2403c81a1088a0d94095872302b624c44c3896d07ce40920adc15b125e25f41f3886c82b7056c1f3892d063624a20adc72310da203427689668257056c4c6407991d20cec0ad87230f260fac45488ad10b601e4095892f0f1e24a2095cfc90256425c467888d12f904ae463812b07150cee4748931130e25b44c683e70f1d056e499898911ae25bc4c1872506e213b43838fe882af026c46e4075867605ec0ab80750676) (ReplayFast.packedGroup 6 0x16145e58727116230c42d888bb185e0f4c27e8c1f071e1faa45dc87d157a22cc1668a2c916722340bb8c2c916321f43b38abc915b223461688b1111a30b443e8abd20a622b2458c17b1805101e203887d1579101e203889b9136300a203c88d185a101c57688ad82ee28b244dc88d02f630b244ac1a9060241fa446c87d0d7a2af243ec169203e28b243bc6af03852156168885e9083210442a8e3b04de354a42ac26b04da3692420cdbb1c9609a4797409d87ea027466648359082330a419cd431c0a096c6fb43bd8b2a0ef2413c5450a8e193a047c5910b2a023a412ced51b02095c74748238896113426f8022903b20744118d7b04ca3662411c26f04c63b4240ececb1b1e099c7824813a1562a4c54e83e715b5204626f880f98ce1b1c04684e088bf16cc22f48078d8e008c35d43ef87de425454283eb15b5201674c88051b56093475b480584c6092c6bc462b83be35622f8c5f1190a317c12b8c7c8be317c463f826318b517c6126824b18c5093e2f8824f100a09343154805849e3acc1318d74849f0994133824f1ad50fbe84a8a9c85c3028c7bb424984920fbc170826d1c2d0b866a482551acd030617080db0182441a189c5f50625050e02480b1015e050c5758eba8fd703d42be80b48fd3407c2c647e782e22bf23efc0a115c11f763ee8af715f20f9c57f47dd8fba0fac1f18b0a8fbb2c041f88b148c4b40bc3128af68f3b0c64380478f813633323c5c7070a711df61ed90ae87df09247e843e98b6a1d741bb87230e0e20cc7cc43e5a0520f940bb816915550f960ba902887030e041f283e907c60fbc54c43e987d22a3a3bdc369135e0dcc1b389f882630e4c09847638b963e323a1c115082a04ba39cc50916d1160e20985828e67187c01881928db7021c057436986d226cc4d789ba86d30da45818371163d0da61b489af16111b5636a86db092d1b2636c87948d6705dc4c94695865e052a343d01f1c2915962b28fc90ab2157c52142d9830e062416c46738c2a19dc32c8a9b0d65190e72e82ad1db9134631084d10d2918b6165881a8c4b2bfc1f98a508c472c1459583f314b1186e3128f508adf00ec876454388e601da015c47b0055150639e911c829b16842c7814c84c316842c7815083eb15042a140cd8dce1b74374861b019a07d46c38ef3017a37920fac0cd0dd21b74373861b048e07d46f18d8304da38a410780b7001907d606686e90dba1b9c30d824703ea34d41368dc5041e033c65441f5819a1ba436986dd03ea02f46c441f5850e091c0fa80bd1ab20b1c6b382551a92083c0618c9283eb134c33b86430c521ad443b881d017a073c1238e250c5e083c35881a719263604013856e819b1ba436e86e70c36091c066862304c218b40fa80c91a6118b6373820f0c5a34f4060800c8c5b083c06480db191518a63218b67101e1ad2066c6e90dba1b9c30d824704be099c0668dcb017a3922066c6e7041e1b740668001019232ca311cdb9019234fa30dc247059617c4124820f0c36188c314462b8496369a314cc91049e3282311c623049e036c6b8462381b636e230dc5f104ce093406a8ebe8be317c430d8d6704b235f230dc26f04b63a2a2f8cd871d2a095c76d42498492097c133824d1c4109262f88d55049235d22f8c24f04c2351a2f7c1951815171e00e80210155117e2ad845e832b065461c45c3810e02aa2e0cd951b3212c46c943b7876e10722dcc23b075f0ebc82245898b12023418284e312160124043881b00ee414c055458998ce0ae47f1808d1e8a44822c1c14516c11486290891f0b0614842c4459f8e0e3da2290c0230896113428484df0d5a1e7c49285fb16d21ea4009892112462474391875d0cfe157438385b5114e22a47b681d110b614843bc873f0d16194426285050fd5162648f817702e222ec46e85858f462bb22c1c17b1229056e1cc815a87cb0e041f2402b80561f7a26ac5b509a90a562db82948adf187c892453d8c52225229cc5af12e514d62529134851b188c1464491889a1242044c59d01110236046868689b7336401144c5898a008a26cc2e705c601aa26bc5b71a5113562ae84d4833b067431644ab8a2e3a12248d1010045114e1f08f9c86c304045b241c38f1617c480e419183860d82019c61b00663fe40c843d78b9217144344349883e1e8c21342d585aa14f2196c2a105563a720face2904ce35420edc1db03ea1f740f981f119b507d60ed8cd31cb607d473541db865a0d240ed81dd1a110d261968cef03c63b3a196c1d903c2077c67c431b8312004401080871eed0a6e27d84f914490a56277858485270a4c743829b1ba10a4e14a82931be90c261338309052a0a4c6a043099aca0a6c69942dd9ab236241568d34859f398c77b82ad1bc908ee167898e840b2b3c56c870715ad05ce5578aa90e0e2ab20b6c2f121c1058e364913882b715fc7c4412b8922261a03cc1990c55010e19684448047008c021901f08a501d609b89688087429c011807500f21ecc021407980ea24d40b78022808705c449f4023804601d409580430d7a24fa021c0430256008c2ed807902b6233c4b2898702c61794216892f0a921c941b88f5d219a25f20b1c15b0256008c2ed8965130e01e402188cf0ad625441bb8163125e1c94082816d02e625f43838f991112222c15f828f03a20a244c484131f3e)) (q (ReplayFast.packedGroup 6 0x2b2e0b7899c8173167c39888390fe202e447349c782de266a1adc7070b6a3e641ad8ffa88a7211422947cf8b6a30b2395cbc3149111d60b58a30887b05bc56543cf82720f3c00e89c6879f04e44e38b15001e006c024896485db0bb41b3843c81d703ac144411d8a2616d43e78707037e2ea41e7811d112e228439587f508e928d64d4813714692f0e4d381371465173e08c85cf06da2f0a5f2c9ff101627c25beccb7110502fe5f280bf16f92f9606b80c501a2322a1f6c3ed07d629fa590cbe518392c3663180d101ae326252bca5716422c32631cd7f019633ca630c16914392f1663080d101ae3252491c9231549114e22990271789316e0688c9488a7114c62d4c6199de032c6bd4c5f98ce3fca170c14105c1316e80a8a8e90af1c9442b4c3982ea265a61bc6cf104530ce05c840298633ea441e8294832f16cc0cb4ab982de2ae2617c175134d30b62db83d2983f05d44cf4c0382ea26820dfc55d0e0e16d40df40d5819203546454bf5819e34d25f3c5cf06d12f965588137181524a64948998979705d482e4bbd8b7e220c2a485e2975316d485e4ba382d228625b6c5bf16da178a5d0c17502de26925bbcb7709c92e560b48a5697132fec27c8c06970f0fa455a4b7789c615142c885e296df2a9c55886af14fd289e02e8061144d2da647a8b248f9f16d4383855d0f9d2c065288b0096c317d45b04b6780e22d9601b814a89d713ac6024b618bfe1aaa275c4eb09ee13b45fa4ae189de13ec60646db8db6034c5704b5f942e0dc45e04b05a0e60cf24bacead1bee147c75b441f83123ddc5b78975083d1b6e36d8da296033ca4689847b1e411006580840116092d66027848e965709346d14b27865e1da258fc13917792c065808d38960b377c05e8ed6960335f40648da295ef2bdc5828b00962b005c7cb440181aa02ec6f5423f87f2100411f4b119eca4134858425f98de320c12f8c60960b034457b4b039a86368428f8daa9603035c64b44eb97f213ac6064aff818e034c69c4afd963a13ec58c4afb87d6306a57bcaf719e12be67578eab1b4521d6025887495ef032c6be4aeb817a379a570c0d9192d15c62b8857b0e1120562ca8814957b339c68b825b192d2a6e74d8f0504aa38ba543c16307c9296664b80bd195929465288f2308fa3442528c47708f23452182c2470609263e4c78f2e92f725ec79541eb83d638ec66181f71c5d07ae52881eb03da3452528cf0303de340a0e3c1c7038a17d400781a6947b407c1f24a2da03e01da4f5ccc701c509b66f78d3904da37224d7c26d1b3d263e71d82551d6126366e482551bad02ae0469145010e02ac028805509be10b405849899e5638e41368da28db7032c68940ab8db602ac26f85510859260e5d084f5174525ee75782551c7106c602381b092eb08cc65b4973848e08fa26cd0f509b20ba457d49718a6204b24b7c5db20f9259665b8ae690b32c740b88a568cb708ec3418fdb0cb5192610a86491c590d7e42c835e90d702b44b2886a86c30d840964125810e04924b3c099080518a633b862892cb014405647e78fce2942092c2c92195037e09280de92bb00f40a5495b8b22436a49ac935133525165e08b9703562c724a1c4730a21250618f814a9277147c2444939845e023a49bcbef17b60f8c5d94935a1ce289a499ca0f00c226ca498c931012e2e52498caa7013629fa496cc37026e311a0eec1dd100524a650881371431249e33e8fdb055e0912492c925026e3eda492c169145d248e0b48a108d0b1a143b843cf8e461d741e744a18942293c51183b884a7363c71782531d3524866c78e2f04da3c1244cc2b71131228e2fc88a283231cdc0c8491f87e219aa48ec05f00ba2c5a48dc05f1a49246645483f70fa9245e35784ef0136384248ac4051fbe02a480249118a12004a10bc19905fe085a47ec1a904291f9600888fc82ff05fc3f248fd8946120a47bc72506d63f0a47ac05f00c226fa46ec05f00c226c20aac82302a921b630a90348ef710a43bd42ef8b6a0bba3cec55d10d91db622588dc8e6712dc39945978eda1e7229ac5070a6902262cb808881c31ef407048f38b6a337a022c1e30089231e46389ea91e3061c5f348eb80b6383a398c4eb16b11aee39b873084733de435d82388e2b1db438a47318a9e1cc46e6462989a60ab431448e997522a1c04d8aca894b1ae411a84a491cf127447348dd8bf6182c46e42d38e6a045420c90e905a509fe351827e8007000c0f348e789d6399213fc1a304fd238e39683830eb123865d38bcd03562c9a46fcb8903562c42201c55b09d6100a459c5bb116515f62be8ed291bb201c2268f8f004519a617f866891932f6c59981ab1765231e1ef83d5171522ee0d58c812166396a02cc35f000b15540028058883705142078f5e837f3f042924131837e085207cc0f90261059602486da82c7106c0b1814100460b820b1c41b02c602a42a9816486a322ec1a846438c86377a45dc4130aa61372431c63f10c522ce286903c91631abc27788e10cfd22b62098ff2894b1294344435d8e620d72334c66f033238b2331c4f900010ee62d185a507710b4e334866305a63ff244dc69b224d223631786390eb121f62858f848fd708c414044078aa615241ca866f0eb10bde1c682f687a7226c43e8abd115a2f942038c33111a30b44598a2d0bca) (ReplayFast.packedGroup 6 0x2504889881285b30dc416c816912810fce52289a3148e28ec1f987070b6a232c56f836f0d163ec44dc46059cd23c440f18d0685cb407c2b2810716be1e841728c430c0a05dc78c913313f223445258fcb14620b8452084fb13d22b8c7fa8a088c0b0b942e9d01f1f6d0b963d085d302ee0b92300c2fd0c010b9689981471e32041c5af901f05ca27f445e89f305c2290427d89d9090227ba172d133028e0d1c80f81070602181422283fd0f460b9430089bf136231f44da46018f02066430089eb0df50b960e7836f03560b9445d8e5b0a92453a2e9c177203e1e846668fbf0aca041c65e8301208216c43ae880d09d23fac7d985c78d5220522c6c0671ef91576225844d0046171c44743eb85ca33d21c8c93707ce0fac5bf438f926e15741f38b8a85b30b641f883f315090b662e98ada854f0c0422242998e461c1c86f8c5483bb24b456d40858b5e02120a3c5af0b5a0f4a083c7ab071a041a094ca4d1492282c5228a330e46158c2c6410787220e3c0948107137a05dc3d98b30820f04a414c8107060244cc1c78f190f420b640a381dd149205dc3d98c4483bb17941c78b3b0f423f540ee8bdd13f62f4c5e68b830ad616cc1f5907b0f662f620eec7a10bca0e3c0ee88bf0f660a9c5d841dd932a0f9c1539150828f17945f8843f125d04a614c85e5020e0e3c78c8b3b0f420d940a381dd025223e447d8b0916162c1c17087dd0f3904a62f287c302521b340bb87b3165d1b3636688c10d7a2cca460c79d0f662cb23e1c7dd07ce183c48182e08d9b05dc094c129136d07760838301053217941c78f19028e2cec3d0836505b21f0c36681dd11ae179446087b317ad23062f2856b11aa230246bc7b316fd23561f58b230f3a19545e889ab178d23063d98bda83bb041c18082990f420e3c78c814705b21f0c36687a1117e17940ee82a70f662eba0eec7a1117e179402e82a70f46442c4788e150f6633cc66b81dd176522fe1f183e70f662eca366c5e516761b323e1c5e5167605dc366c3650d9a27f44fc89f518c61e72366c7c3117e0a9c4f442d98602183c20282e12216061c0c2818905b2385436648bf86ca0a9c4f6879d13c90a9e21f82a68f870f8c1f388d513da235c17041478bca0e3c59d87a106ca1ecc3e189e102ee24fc49e82e1028d1f0e50288bf11820b843e1458d8ec228d214cc299071a0e3c3d9858c85330e4414c8925071e269c0bb87b315b128d62d79078932b05dc526492586020a640b48171071e2a74395429986022a741c78a350f420a6423fc7b31f6d0a661be838f124a11fc3d9891915262b6c7d588030e06081432a8101053111fe3af85b102ee158c4d4899d132a3efc27d847e924b0e3c0b887b312492a760a586a906520a1251ac38f020e3fb451a81690f662a7251ac7b3140d27860bb8b1293772b6409b8c34919323240bb8fb491933334522434d97b624dc464834c828f2fac5f78a071772051c5c547c3941a1f0c64089da925f2eec5c783f1054d1f0e506879d14110a9e0e782e503560a9a2aec3f1126d0a9e72f87c3207240dc7468ee7054e3782083d04d020d05862ae816091ff04dc4f044dd8e463eb2216ca351495041e8538106825326ec4df879d1379041e56b83fd020e08b489e410787222b5c2f283fd071a13742169053020e2cec5208f190bf6182c47f892f119e2614290812b0e3e06ac094805d19c12b5e1c888d307fe0f3480385c5020e0d944a0838f02d2232a4a0cad715b62b643ce8ace9197290c52288cb1475246652189a3026e28ba469d00712821b42465c79d148d041e08383fb045a400c1da831f15e9041e08388cb02ee414c4698a40919705dc08389190722179482983651676290429088d7119622f41f8879d11a129061fe80e10295041e1be8177020e2902666c171134d29060b8838f134d041e1c88177071a0d940a5900701ce17141c7894120961b441e6810713f227f486e89f4820f29047ec89bb134a27a40838a4a9483268452089b7020e279265ec171135124664a0904a853f1c8c3ae870720d63e62113d10507e20a7c3354107820e24641134147a20a0fc41fb88a918a9007e01080170022007c3de814698bf099c76b47eb8fd60a1245dc2e511751fae0d187eb0c21219e19c886704f915ce1b78f98861700e401b833885231abc14840f98ae60c2c07c900c8ff70f3486e475389fa43e20f3c75303cd062e0c587fa85c310141704b5f831617f40c2860d0e3e0cca571c3f107c6283219bc337218e0cd242bc39506711cbe205872e8edb104c3b6472f828a0c34397831115c50d7618a835c8f0317dc0d186a31c55181617d91308c0318043028e2d0dba38aa3b7cb5316a212145a7476d821a317c1dd44a38f022d7a250c4a3094119ce31f86728b9f0dc442b437386e6173a26cc24709b112963b784a48c1f183c3b64cb384560c0c0354c8b850e3e8a334c3950cd122c604d88b0814702a401180a2990b3f3c8568e2489bb40dc0e2811309b92456363891499070a3c48f4c8187e227ba63fc4f5180131f627d848087db0f541f64c6387ce0fac4ec47bb8b2a1eea2bfc17702f6286a05ac57f016930b60ba8a4497f713f427d8bf297873f0c5d4c84314752ae60ba8a0692f310644bc483d8d1e36fa2adc175133512fe55c8bfa81bf20f425f40298052037a0cbc55b032d))))) (q (q (q (ReplayFast.packedGroup 6 0xe4603c8023089a112c1c2c82310220c021b8c02308921134281870c858702443f942818f521eac3b382810f5624ac3b382c2869b0c0c0d343018db2093a03ac2ef130a01d447742ef86020bbc80f87b1118a1af40bd88ce86030bbc80f87b1074e2312177c2ef0f360bbc2df80230bae0c0409c87a7200e12aa180c7b102ea3b8217bc4771a390bbe3d881751a010ac61fe900285030ac4472424f849e0a0403542c5804611242268500858705bc158c17b11dd0a464c384fb12d90a0e141894b00d507d60fa8a7d17220f845c241f583ea0f745f041f595420f7c54c406b85de05dc80f806b03ea1e844eb41f583ea0d32115c5631a59080e24c84370f3907d60fa806b80d605ec17741f583ea05c417741f583ea17941618a6b05de115487b41f585de05c4158829110a6216c427828f04061c9c0fa82c513aa19ac48f83cd14c60bdc11585730f6229d2162c13f05de192c87b42b183ea0ac44ea853709d50ac60fa90530522213c1478203123e12bc4e087b105f60b144e9429185de05dc1778f5703ea0b0c09f82ef02e213ec27a829120a622dc45a89c9139611644e64291827e29bc46c8a6b11b61164536420383ea0bbc25789c320a60c020fac2c305de080c39381f5169e05c4533829116a6245459c838509f62d443b78f630d5a02543c888ab0fa60dc4158438585de15641c790d285231c9c17785590b5a13d41c283f105210e16177817114ce1614158c177138907d6101872705de15642d683e71fea13d4177817703ea407c4e641f585de16b42ac872707ce3fd427d817705860ac40fa901f13910ac680f89ca83eb14d417785ad0ab21c9c1f38ff5018e05dc0b8880b11561f4c4538f6d0f12172424f848521e21ab41f9899113820e1409c82b10af607d411589d30f560e344ea90a10ee2437437f839087e7121435690f10afa0dc411582b114c50e1624286ad21e20bbc2ac85ad13820ac411587ab0ce21ec44ea88791122274a1b8c5850afa0e12101c2ef120a241c59f817114ca0dc47ab817709f613d44e18b43168a3d4c1018ce886e3213c14783f3166e3e2c391837087e70bbc0b88a6502720bec7b289d5058a0dc63d88b48860305c453242c58e46213c429828f10b60c041b28f9885870bbc0bb82c3203e0fcc17742c386e2407c21482ef0ab216b409c82c5095e270c27e85cd109e214c147885b10160b0c4e2822b19660ff481144af82ee0bba1b8c7b106e10fce0b8899086e3407c57482ee8603410462a42ef86020bbc3d9806a85df05bc18082ef0b7e0aec1b841418282028c88543718f5e29d2177c3f306e20ddc25782ef16ae05ac09f8301069a0fcc2df8a7714f2063c0a78a8d16950bbe257837106020d341f985bf14ee05ac1778a79114204e43fa90c3029d12be1b88377060229dc1a683e9085e1e721b8c371214e0c021b8c30114ee0d34383873b07e605bc8a485150af222941b8819516ae167c41d84ae86e316fc1b8874b14cd0dc61b88a768a2b0fcc1808a7713ae27141b8c3d507820dc21f9c79f06030c0478683f286030c043d08b7886031ec45ba85d3168e171c4ea901f13a214545aa81690aba29cc59d83008ba7407c4e885e51edd145628a83f28b8f407c3b38f6f13a115763838faa8a2b3dbc7868913148113ae1fe80e11fcd0fce80f89d08723039c19a438f8b6241da1c2c2b104550dc653b8499069b428c180c34d00d60c043d98b72869b0c045b985bf02de0aec5384301a03e05dc4e742fd83123eba0eac8eb03aa1d5c3df42f38ea613aa172c2591b8504a60948d3104de372a094c26b04d234fa091c9a521ba268208bc9391dd101e63d58078820f205c7b240798f661ec408380790bca174a04ec46709e60272083c0790bca041c81f82f3022e26ec18087a1088a179c1e68123070a051c0b88ac315ba2a2463e8a9e82471cec0bb8128822f0bcc03c8107207e1cec2f2811702460c043d085e703ba0fbc62a88a71eda407c48c8169156e2afc2cf90a3159d048e08b82f300f2041c81f85e50b621e8409183cd07f20b943d682fc85cb16c42b1817105ca1d74391880d09f613f455942e595aa2aec3c58ac4822f0bcc03c8107207e1cec2f287a102460f341fc83010aba0b940ee8455123205a44768a85157e16dc45883470f022b2428384690a6a1aec1a685c50202145408b8b3c869b1cec102894115be0de434590d514b90b9603c85e505e61e8409183f9020e40fc2d882e505fb05c40bb899d1352264c63e899685e7052c17983010d520a1426681010e110bce7d985a50b924432172c45500f31ecc03c42e187e2245a16cd01f149101e63d88078854f171c7fb4123820e0a9a03cd0a3203e041c17287a100f226146238bd7188a290c2e982f314822ebc1138601165d01e63d082e5203e0b641f982f300f22ee45ec8bd117b627dc1c881230f3901e617983f30aca041c1708371020a0e3c03c8c4917622fb44498803115219441fb87d50b9e225459842f3820e0bcc898407986e2041c1c780790eba1e7462a8745175a22a4328822707ee2cb418085cf033223f203cc38f020a0dc47dc810718823f647cc80e711120afc2e7834d03520bf40cc807904290fce08383fd054d0b8678c810716be233c52082e1071e232c1b7860113710b66172901f1f8e041c17287a1203e0fcc16c837102d2) (q (ReplayFast.packedGroup 6 0x14242bc856d09c216443d7844b1fb63e043d486630f3e177457a80e7024605d4216412387be05bc5e58175024505861bb816b15162a240b08a828e8b264c47f89e88cc714245b68f47014a1d0a030c0610cc513b62b386550eba1d12225c5090d8e112c5bb40db89da036a3abc0fd01e200923a5cb1709f22c62225c0a70b7e112a3a1c0f101fa0072225c1891e32112c078801c871315145a640d59b7209946c140c181aa030400641b18c2a06c206ac0c101a904c61c48130894f122c05884a712162c52387c4b310c513de1e984fb09de30f2278c0c9017a324a276c0c30e1d036e88380db17e905e60bc84ed143e13c451544ed89ee13b4510472f8d9e1e52393c44914d11c4e15b82b52215148e507817b14490b8617083d28243157c2d9840308a2239c09090bb0a45039607280248e1f030488380b71b051a0e34182408e1b161426446ff8c6a069c29d46fb86520c7457746198c3211dc31f8e50858b10540a04247848e0b12366c2470ed90e4612388a2822f091c1c8406b822e01aa35dc2471909005600a806a8d673f9403542a7854e01aa358cfe100d51aae433806a803f007c035407980f201aa19bc33700d51aa6123872e8d4f091c5b0423f848e08fa323c2470c8d071e12381c68157091c055441f883e01aa351c2471621128612384a0894b12940354217842e01aa34fcbb700d509fe13f806a8cd319a4035441b883601aa14bc247052d1a76459806a8d33091c407466b848e2042325c24721d518b612391368c23091c3164589848e1622255c4ab00d5183e715806a8c17091c3fb420b848e082a22ac45500d5181e1238a228c0b3d840354603848e4452300c247211d17ee123881a811b091c04645e79fae01aa0b6c16d00d5177e867806a826b091c09a420f848e083a2e9c24718b1171e123900e8b7b091c63345b19fa601aa2d6c2470bbd161612386b08afb091c52745739f0e01aa13cc27900d5066e0cd806a84ef09dc035427384e601aa13ac27500d508c6118806a846b08d4035422f845e01aa11bc23700d506660cc806a834f091c0d3423d848e08f22aec69d00d50bfe17f806a85eb0bd4035453b8d5201aa29bc2470d55090e12382428483091c1204285850a01aa29ac6a300d5068e0d1806a84f709ec03542f185e201aa116c22d00d508ce119806a8a07140c035452189de245c29d878e8a2f0f243ac45158b7a1e1a267c9b100c228020efc60503be07dc73f40b386b2133c19180b28a0b3cf475c82591e3501662a285510a9e016217ec3f906fa0c34818887a802b005417e4503802a1faa280c015201103e600a80f889d70054582441f802a107a1afc01506bd136e00a896e898b00544b242d3802a0b4a11cc0150471130600a889a879300541e444af802a1d0a097c015025d12ae00a89de893f005434c4491802a1c4a22cc015196d115600a912e81c30054070444d802a4242225c0151679088e00a822281ff005407f433d802a0cf2005c0150015112600a870e86af00541ab43f3802a3dca1f3c0151ef10f7600a8f7a879f00543084025802a00921daca511a250e9e19183b4872322343ff438784d232521c2ce751d0609bc6b0437186e2392c1288ec086e309ac12c8e1e839b07344c4434d9e863a040f08f12839b0734135826f1aa10bbe77a8ed904de3612170cacf026e30fa162c5f50bee090c00b81ca858709ac1378d4a85370fb45cd8ab0852300545be4281853628ba13ecfc507862322124c1710d65073672482691b7106867498d7304c63ac20abc6a700d504ae3a887b481bb06240c284c11f9e01aa03ac27d049201aa011c015039a005c029896480431c9c170401d802a06247ca4015a146008401180150a1230da00ac02100ea008c28488230db21b4c01180210a12208c36384910a42005417385fb098a14143cf828105de175c22685170c0600742df912d177a04e41e7814f0956063c1d781cd04fa085c194877b03b60e1c6774075804217ec1408023089a181c22580750d5614241c24075858a008200ac28100ea255403c806b0042008c00a844d0c0e112c2fd8509058a2044355824f069a252a03ac0210046112422680750a121d9401087b3129101d601082ef00461e7c28488230d5a01d43d98953129a255c4a3867f01ba167a03ac9ab00430a041778023089a008403a8371025625544a9894d12921c1c29c894707661ed2095c17b00eb01d42e480230892055c7ad407585de0a04010897d130a04ac4a8860b0bf61c7c0118449089a01d44b4860f0a420b9c3da83b309b6257c37684511ddd055e140802105de1ed437184da80430dc4010828102ae0bbc4c2812b00f201ac30585fb0e3e181c4b486ab012236fa0abc98700f201ac347837112d1008614880790bf60a04011844d0c0e00840ab9063121609041b886ab0601055e1b8815700f201ac14086070bf61aac0d082ef089225fc161896a83430bbc72685b109fa1734428839103420f4a1c8c82d00f217ec14086070d5600540358023089a112c048868f072212f444786e7203e36ec7a6847b1941055e03c806b0c160bbc2fd82810e3e181c4b0815706e21aac4ac809110790a46140898105de262c03c806b0046112430385fb06e21aac4b6829101223d5c429869f0722141c4b18451100214e448086e70dda0e3440e873d1b65) (ReplayFast.packedGroup 6 0x182c2fa90330c72002c7608e571d8e078488e400b80f2182c2fa90330c7200e40c282d90a0a0e147618ec506820aac3ba8b831762002c059824885b30b6472c8ebd1d920784289c2ab13590b6639e8775188a05dc16c450d957a1434675826f1921143612c82571941140e782825b1b1d06d678f81b51df913ce6728257192910e62e5814b087242da25cc4b90ba503ce2df80f306f50c6e3f1831b08b113b62e48fb301e7401c09e823c80cb03cc03244dd92ba069a25fcdbb1b3207846b144b9827e05440a583230da10e9e80183a715e90196032821085cb37644c6826b05c912964bd84a504b209ac70e44a59d7e094472444a19976096466542e585ca376223acf2f1a2e07dc78244679b72095c75f443d886a052a108c5c9042110d631a803d034d0b0e1618920886338646b482691d3510a66aa81d31ac5107e6de8f3304d2393a201cc8718ca09a463a437186e2263a1f4c67d0c6a14da1f0cd691af6092c6c743df849636121decd37192a030c6ca42c3858636641348e32872735a41288d4a86e7023430182af04790da633e86a284db04a4136431184b2381a0dac73d1e3505fe0bf81b483bf016c0ef40598a9a01620c5c18b0a2d045e194811685bf405c03a41318cce04c214fc5b5053d0a9e2508078847f08fc03c42a38aba1292142c60700f109567e7827a84230fcc0a8420b87e616a2055c0ab00f1081e03c841e83f3062c10540d788a220ac41c84b908bd02ee06b80ba832f20fc41788390fe211442d98431016e239a05dc4030176065a0b5ce250509015e85386bd00ae05ac3d785dd174204dc0fc83d5187107e63d485dd02d61ebc5d08137185e07e48518377086e12644d041f982d61ea43d785dd174204dc8518c2f0f3a300a02bc7a90f5e1e242148045225a26ac36b85090dc61bb435e80570c4e10841c9843280af1e24214805706ca10cc313842080af2d0481685790f1210a43138453084210cc07a82a30b4204f402b843502de2b4455a8a5b09da2b4a02bc5d504e20c4c3e3832b00ae21ac77282df0c1d070e25582f50a0506fe08d827a82e7164c1de416ba03e1af402290a307a61ea43d7816b15822b0c4ce837707d21e741e283df07b620240df85df152105ae02290a307a61ea43d785dd0386081c0b981f907c205ac24c83c11405081e1f081f902d61e741b589f282e70f842ee831102e607e60b5872a82e705cc3ce849901ce0d9487e83c50d3d070e02287af08e906fe2ee874502d62a020b9d0dd037e10ac26e40458d7a01120accbe70ef60da41b98a18823f363c78080cf1a0504767e7811b8dca0a0a022c0450a1a16ec3fe86cf16d50276391875d0ba215a408e40458f3e1434022809d225a15b417c820702b2046c86089ab0f160bac1e28ed7023e05cc2798b87157505ce56683e9158d047e0fc899e8237056404e87b3040e01142b682f9154e143489687b3133215ac3cf8ab10f5e1ea400989ab155205cc55185130b6a119c29f811f023613720acc09d0a1a44b43d98207008a15b417c82110eba1c8c0b78169002626ac5098a15141e2d8c04c84670a2616d438381c30a7e1ab40ac8adf1a560a62108c16f0f3e143489687b318c1081e286912d0f661ebc1038aad02ea2692103c50d225a1ecc3d78ba1174507e6279899a813b143489687a9179607e2022c09d0f520114286912d03f31ecc832409d8f521434022912d1795011634e809d0a1a44b42b687b301621e7c3b7804503f208444d48ab1159a2a2c02f837705d6026c103421183f202c43ae872304220bac1e28c1f09e637ac76b86810dca017c4bd8209001908464988b6f03862a9a0fcc47302de24c41084045808a05bc022850d225a26ac2ad404583f21dbc04e856d0f6602c44988255154629fc171867100890956286912d0f661e7c4d5821182d208420fcc09d0a1a44b43d9879f078a24c44d5906904210276286856d0f661e7c3d7809d135612fa022cdd71bda377c36c86e51be237bc34682551b9208240fc82a7008a373a153ccad04b2329a04ec473013a10f41e2878b02020a9a21ec8e9016237ac279843c813b30746078aad17321d7404e4211943a27745098a0f0eba1c8c43b42078f1a081c6548ddd1ba608341288dc4840f081c6ea8cab04a208246e34207840e08446528251194d1e366ef8cad0422379a340c6810f1a264a3c5c53b0f4e0bfc38482848adb143445285750ada1e44384878b0f4f14ec264478b8a1a16ec3c587918f2216ec80347918f221e9c45285750ada16ec28687e50d761b94265857d12951e9e29d82f505091e4645285750ada1ecc2dd850d0d3a0c1480387e50f161aea34ec95b0d391e3e37b8cc68f17161426484c70dfe169487f4787923a24ca3c0ca9b0f0238641358ea48f03094412c8e328813102483283bf1fb910261e283c31bf10c36204830c8ee331ec63a877518dd1dbe04685bb0a1a132c14b88a50aea15b43f2476d981613e45ff476587a613e45fb44f1981213e45fe40db811a1a0c88b40c181b6003406084f08247256c091416182c22ed2091c50902460e24853823a87130e2426f44f189e232a2331c50916ed048e09185450a122d32091c50909c2164409185e28337066c1424161951604dc0ca41238a121ebc27286ad08963e043d486630f3e17742b6857902461d140b08ba08247))) (q (q (ReplayFast.packedGroup 6 0x329465c87750de60d0c269804712ee05fa061c2f50dca1ba4420802703c6030c17a82b30239030e17a86e50dd208fc37681e90186370211fc2b7057a0dc414681e3062107a625282b303a9075e0f48e4f05660964711403b856a0acc1588e42804f0d1c39d82f505f238bc1568c6f072e1b6437286e90e9a1d5471f8e3b03ae21d40388d4d004e00ec11f41d79c76330c0eb82b3057a030c17242f385ea0be426e42e1801a3c84700893b1e590b6637282c2856338340f18cc4855b1bb471c425385f60be458e84f509fa2bf458d90f1162d07de6ae8da90c52369a0a1c1431b42325c6d48da31b4e369425881f70c31050e129825b1e5e3ccc23a8f2502863caa129ceaf019e339a0fcc5912285060617a82f909ba1b940c0406580ca07e4137826b1a9d07e64d78e3483030bec17c901f02b21ebc055416785f602ae141871307c900f617a82fb05f200f40c2818920e61e940fc80aa807b1b9401e40ab8156094a01ec2ad007a10e417a8781056a1e5c0b38713209a21120b3cefd1e1609ac718403d855a0bd417c803d0d4a0ac201ec2d9055a0bf435e86e505f60bd409c82f90586052c2c282e1064600f419780f1034e028c0c085f70db21bb41348155056a090c0b38ebb1fe20aae17982aa85fb0b6417d87a907c90b86593876285b30ab417a82fb03de1e5c3db845308423bf416c86e51e150b661378d9085631bb438682c2855b1e9416c82ad0f520a7617c82fb05390ab617c82fb0f4a0564156836f0f520bec15842ad85f20bec3d282d902b20bec0f787a905590b6617c82fb02b21e5c0f782d906ce0dd40b78a9485b30b641b58a5f166a015c0b88b2e85b305bc52942b183de3d2a156ca8f02e22f02155c0770f0e0002152cbfb0d810a863a99122853b216458e8177136607be57682c119d1075e41a81ef03ae3352146ce131c96078c665426984d20a3412d826f1d350a366b482590a0509a67528d9904ae3c1212fce731e42212c794424d849a133a0dac1b504be098c1348c6a849b237458740e1882603840a5424990ba0f92123c36b0f3907e607a8158830318bc0fc40ab8156095c21840238016008c33e80790d4606020dac1b504bd060612380230cfa01e41c885370c6a18c40c08444847f1c3c71b4181847e0602123c38d004619f403c86a3087e01e412480230cfa14dc367860106fa091a124c43f11a5054e44085cb0ed2054c2d0862c83bb024451940238016095434a8079001609540a58435039e2f3c096802303d600c437186dd0d9e0774124826302523ac40a18eb4849300c47488e9302863a5a0eec03104ae09340948edd02863b620d0c1a104ae093476c402380f2002c402814b04aa0ca41f082490f62008c80f847e8047002c12a8079065200f406e9131057617943b387a1056211141a486a70d9e0b8c01181dd1ace0a846ac42498e7a1b740ef41ed806e1a1a0f5c825049a098c75641e1904a092c6b741dd83ba35da0efcd7307be36920eecd89049636a20e3c6090a6d06d662e825d18ad06ce76b82691c51060619983a901c5050e259861882533abc5958ed681f72f5427b82e102e20e3c56a40ed83ba05dc65e40d980160952063c6d909c502ae1c98d8e80cb39146d682691e39002e00582fb0882110c03c87b306061b9436c86e90dda047403280ab22161fa2032c079039a01942c4814315fe031c0944065858621040f681f7191a07ac1378cca80170bec22084430f660c0c3d086e50db21ba437687ab0f62002c03280ed00f216146b6805b092644f4851814b0bd612240738a2701f617940e380d903bd03ee46483ef1f8a0f0c3af81b281db01e46b689ad227a322a032c079060612e2005c07900161f042e982fd00ca03ec0c080ed069a034c25f40ed8f8201e413780ed193e0784647418180f2174c17e87c1030a060413781b50b1200e40a1831b0c4a1f9c6af8daf055a34ea0dacc99191e144c65141818f82060468f8d2f0a2633720c0c0790ba6061401c831b0fd103ee36d80ed80f2182c2fb82410167407c75d40658b0a13243e080b300ca340c77e8e671e0e3c0482785890556260a032c58504de019464a86390c1502ce2648d0b1e2a39b47858f131e1e36642c482ab0966260a032c4c904de356c2e08d9d0eea2382005c0790b0a143430585f50c2618e4819800b074e01947518ea51d423a7c74d8e531d4e3aa42588477065a1dd45d88ba7173e13d42428baa80cb16140c080651e063c1477e8e671e023bfc78486790c82111c258847701660a346fe832306b20e9477c40b3903220842f9887110ca1a44382865680cb096478a8e6d1e163c5c15283a117162e345c7817702e21c1c28b89db14fa03ec46f400b80f2182c2fa90330c72002c1d380b300ca395475b81e10a81019603c8585030a03b47378e791ce239ec73b8e73054a12c423b873d173a2ebc5d2848502ee13d403289e281db078488e89ad053a06d2059c0790b0a14147948f23070a3cc47978eb106820a7425889ad01da2ebc5c08177016627a2076c0790b0a3c8c1bc851720263bec19180ed1c05002e03c860b0bea40cc31c800b049214141c283a106820a744d682d906f20e9c28bcb7b0166276a16ccb8d05fa2e02124c07904b2092403c82591cfa3a2474383a10e7a0a941d38b8c8493078488e89ad0e7a0a7479f400b80f2) (ReplayFast.packedGroup 6 0x2fc03c8167019a02340c0800b088a021c2de861107fa1b9c36540cd8302002c22280cd00f106060c0800b088a059c10d818d059602fa0c6c167001601e42e983fd017e021c83782850bee069a0c0c00b02ce111405f80790c220fe42d641678016008c12741619f8a09f44648ffb0ebe225c14785ed01d903664648fb70e0e059c4d081770409008e00580231f6604fc03c85a10b3617242d3862d01b21b740bc40d98296008c7d9813f001601e409e86bb12ba03742d0859b0b92169c3168211065210f431a813912b6428c32887a10dc61b3c241816101b105fe74882571b0505e60d081de82cf05c40b48a3a82c306e40b040d981e20364191838d030a002c2228211002e1634033844d0436109c0e0813f07b9058616d821a8287426406c8079028605847d9802282c3169c2cd85a10b2a0ec43164143801605aa097c17702f626ca08fcae11809046e4638b9715f62f7a08bd02b14a9030e28084c4817b00c430f84b71f2502de22c812e815718c422485d90c5a10447d34099804e0c12023c27b124e05aa01ec1f505360f441f68160807706140c48074805706cc6c1402983d60782013c02701320bd417c843c804f407c01482b3013200ac013803d21a20ca48364027813200a401582f905ea00ec15982b70b0a0bec1438027008e18bc3cd80c2807b00a404c82b3056a00f41ac832b07060ca4015879f2252220428a80ab013200a401582f905ea00ec15982b70b0a0bec37686e9016e296405e40ab85ea0bec204403da1320262015c02905f600f401540658bee090a015c2fb07ca0264013862f0bee011c01482b3056e0ae417c82f50b0a0bec14380650f320d440ac82431d7600aa01ec89907c900a636c80288077161410780aa806b1e1c02b8b6911ea017451440298dd21bb417c82f50132161417d803d00521774022879f0f5e44b435e80ab016e124c68b800d076a344449a84b102ea2fca014c03d0dd21bb417c82f50132161417d8287006a1e6401d88810052105c704811a807702640c282fb01ea03f45434035850e0be417a8099007a1ba4376818505f6011c088803501ea03f40aa83e4806b161444080290a5e1c743da402990662be42c284c9005200b401a8167007602441e9403b8a3e25d412d8f24806b161431c832b04d2191c0a14029906616146d38da11b4a18542588477006a0f4c0c98b03103e18e419583250f9a00ec13480291b1900f608b82fb05ea047c80f814b01e203f401e8408823f0c3408f8046807b02640c286bd02aa058c01e4155827212ba08fc4112149046e0ac839b04d1045e21c8098817b0a1c795825f000102de02285dd016e24a402e8b94816f01142ee8057085a01740b48a60813302f43cf80bd016e1ebc04c40b78dda44b204cc0bd016e112c35e804505ea026402b8195021e13bc56681691471026617a8099021f1bb437281cc813302f405b844b056e1af402285dd05ea0bec372892904da02642778ecc8133300404c8aa4819f2ca427c8b24817b02f417a82fb05f207bc09c86e5023a0adc443804700ca1e640ac82c280cb0bec17c80470f320e6a023c0470d7a0192061c39b02b200aa054c6c701521392055c03900ee01c4287857516b1011e01e82fb0dca030c055403d85f20bec17a8027007a01943da862f0c7216142fe80c3019e15242a88553021e045c36c86ed0a66123c0d280770282028c0aa840f16e20aac08d8047077e0934006411b80ee1614170817902ea0a02067c88305822b9a061c1ef00cb019405ec2fb14790196067811b019e047c37680c305ea0bec17c82b9056e0acc22586e505860734032826d02fe02f46ae8d4d03a607da0bfc0bd085605fc135841f0852134c311417f9a8a355c1a08bbe819f047c3768045007a009c17a82fb05f2161431a86390db21ebc0bf82b70896033c0c0818d1b3a17046ca8d371b32366c3ba84d3185506361378de9017a3c4a0c0cf0115d6363a067c2f905f61bb43d780ce82ff033c13441679e6a3c9c6d587b91d6d047e37682fb05f21ebc896839a819f44b40ac40c385f60ad40618421163e052c0a8832302e5030e15a80b7823a0bd201ec0270bfa17e42fa82f505f60be401e849f0f4a1e5c1cd80c303de02dc15a828281870cec01e40b780ca1edc229404785420efc1e28be909ea2fb2013d01f05f20bec013815907361b9402382f505f20a1c13482b705660b0c2c28647005702dc0618e671e06413c681802b1dfd02de6cc8de9016e342a061c26f192a356c6cb884b1b25011e17a82f90dc21bac13482b70586191c1de804704de047a023cf13019e342a013c02705ea06340c08047072e0b62023c6e50f5e009c0c681668077191c64b40278f5e1ba4013818100760a7417a82f9078a1e940bd8b3080770bcc15682530e760a1c71782ad1c761d4436c86e51c8238fc71e86170c7e19dc339865910c21a5c42486b509a6372415e82c11c1638d41ed81ae804f052c07e80f503020bcc0138531068e0bd417c86ed0dd200ec03b8e1500e215ec246804f091e3f3416c804f009a006c3d286e90dca1bb436c82f505f61d443a688750c9e146463c877118e631a411c84d317d20efc608403b85ea1b9437488410f4a1bb436c80f101fa009c14381d703d218fc0618cc1199612843a8831f0cee18540c482b7056600ec6678cbf02aa)) (q (ReplayFast.packedGroup 6 0x6e60058c1c819f002c60b40c98016306a01ac00b178100360cc800b00f2062c28480c70dde1afc35c86c7037206143cf8045001a11a42ba8f45091e04b431d83cf0e2a0c6421283b8801b002c00c80c700f214243d7879f008a28b4064800d0caa446c60380570bdd0036005879f0a12011480f8035001a033c02b874a819314243cf901f006a33e465880c91a49031e0dc85090f3e009c06381bd04e6002c5b6813f191106f600585090f3e06e401380c704c217545b6813f026a3222063c5a3018d06e60dc86d90cc506e603c850903161e7c37786c70d7e093c82d865a80f31b4c28485e30a8a074a01ec00b084600f403c418b8d9e04ee284895b0711042e0398f4d08e2139207cc5c901f216947d940f9804614ec26540239f6616542d0859b0b4e0334085802302760952011c10b0d3618cc26180f90b0a008c33785710792062c3678719067a1c2423587e103fa193a011c00b02161a9401180450f6904ee09f862c8217002c06680231f66169c022881502d6142c31d804108c21c7429887b4819b1b9406640f981ba1b940c281890505008e01186e5004603367d986ed1029008e06e80230b0a05ac06e80230b0a3ecc319869b019a0952011c0230d3605ac00580230d6e1a6c7d985a70b4a1a242ca859b0b4241641b9808b10fa0114020870902760fcc543810b01f1008e01186a10c7605aa011cfb3004603362d3859b0b421654325808b0d8a0332011c4491f66169c12782550dba1b3c0208795004607ac10d8139001604fc1f981b9037a10720f5c2550082166c2d083f300ce21d40a585290e11008e2618fb30b2a0ca401181fb063a0cac1aa84c1104e07ac1a7870883d7209c3f0418b8cde0e540c541678016059a01ac00b006907a6249801883c71e14377419180de00620a2c14508160b5a079c419022a0bfc1bf8199043a0d7416940198016006435e901f01e6148a00cc0f3203e271c00c40f7814a1312079c175003103a608a8a97082a06441ae81c28033002c074801902ee407c50740e980161af4551901f02d2283a05bc66f072a0664079409f881e1ef4207813f08361acc2f385a3062e43fc04f80b68033002c5fc821103c62f8c07081e317c600640c78bc88033002c6148bf907b600640fb8c268033002c614801903d630940f78bf88033002c0f58c2503c62f8c5fc80e9184e07d455b912b01ee2bb45e4801918460f340f441f5801605bc5fc40e980162fe4074821083d7002c5fc81f5156e07ac1668a2483d7002c11741e380162fe4108800b03d630a40f1901f0491078e00581f7184e0e745fc820501ee0b340f18c24845f05d45fc41f780162fe407481f683d7002c10281eb184a2fe4166821083d7002c1028bf903d608460b78ab683d7002c5fc83d50f120e7407b81eb01d2309a102c00b17f207de0ba8a2483eb407c87241ef944a0ddc09c879d1086308a0f5cc2318522f8c1e0849883d3091c61441e397c62f2447b8c2283c3444467841df807205aa0d2c22f04a903961f980e4813f027c1178f6a823f002c08f84fb18fd064e0cc885681ab03540d28192816702cc376824e838f17f40e341d7801628f20e9c95b09bd06ce00583e482e705cc57a4043808605aa0d8cd8b1b0e1dd46be41af82e6401a06ac0d518be368a06ac26f01a9069677982631b71045e52b9021022d068643783ca8307060c1e34195a03e05620c9c1931e56034c6d341938dda3b6c0688da6828711cc1ec40cd8e4e090a055d0a3025900ae0159010808718c4197825518da06d433e81930a6e02ac0668327054e050c1d7804282870cbc0c982550cfa18c42e48536819b050c19782550cfa18c40c98537036a31b406e85c90199050e19782550cfa064c3188537015614b429586e302860a9c26340cd8cfa18c431680cd06ae1e6418940ab865e095433e81930c6214dc276832f04aa19f431881930a6e17240da8c6d01ba02ac3cc9059019902ae33e86310a6e17240228cc70f6a1be4055402b805609741318d5083270cbc0c6c36904a90606201826b04de315a0b3c57f185a30620b0c6ed02d503ee0658d21096e349a079c2ff043903b66858d05096e325206cc383067a0c5419940cd848642842be82ae818b165c1e740b395f2119c13782591ae101e603c8d1b1e6e11ec79d407980f2346423e8f3880f311e417b4023841a191a005c02300160364011800b02d6033403c80c50c8e17dc0b380b3050903660b5833b088903161c6800b088a059c06c82cb07f6101414380cd030207f403c820f039e008c40e80ed0872002c03c80c505de002c3d980f300f2407c13e40f39dbe39746ef8edb0e7a06c2076c69503010316076826704ca031469c40d983021a5406c40ed81a2031469f40d9819a06040fe800b088a059c011807901da171c2fd80d90f4603cc184864304de0b72079c293059d036603c816701da08f404581510b56060442184ed004610e4079901f001611141e680790f421ec406c81611f6d03b60b3800b088a0604066803907520cd407883fd00f202341078023007613b407980ed0d0600942458067009e139c28886ee81db059c043807901e613b40058023088a033480f83ad07520cd407388430ec60fe41ff83fd011a0f343d88565162a23247db8f4501f6437407641818016008c0b540cd8046002c0b5833b0016) (ReplayFast.packedGroup 6 0xf0c11f40c5867a0f2406240d1872a0cc2065c841039a0164249801908fa11dc64d826f1a4502fe3bf80188163066401b40a792b6131a043ceeb08f63bc203bc495003101962e5820a80c3142c00c40598db61bb457b405598da16a2023d0ed00220a5a01bc14b008e00dc06e810b01ea07b475d84c4808f015408580bf1876011c06e814b01e203d419480fd014605ac12a8ae50636051405381bd03ce036a02acbc5008e052c07a81b306ca016402a816a80b301941b280b1017e052c07e80f101ba028c03082ab01ea30ec0a2815900ee0ea402c8047065e068c39480150cbe076c06d406586ca016405f814b01fa03c406e80a3010d016605f814b01fa03c406e80a300b201da030c14b06ca03f407a80f100ee02fc02380d100c2016602980a70e86019402c824e80c3011c0a580f500c2036c065862a80c3042c023814b06ca03c407a80fd01a201dc61d806119e2334405883a9028a10dc67682a7067e05dc126410b808e075a043c08700c1034605f80dd014606ca058c14b04aa0c8c0d740a78296014c0e2874306a606ba030c14b01ea02fc03286b106460cbc0308047014e33c46688cfd19da10dc19f86f303060e8c671827719f607840b340a78296029c0ec80d1191d029e07a80da810f052c09380f5010e07c421d8246810f052c1b2805b017e0194358832f01ea0184023805902ce032c0d840658bf6093c21a825480b3052c02a832304ee0cbc07e80f5020230ec02380dd0a7643b402c872900ca029c255865f01ae10dc5e2405982960154191832f04c203d4080834700ee02fc02380dd12b6021c2c086e3178a05647a4805909561cdc80d855502ba02c2043c14b020203f429d90ed00aa0c8c19780dd010e1c0425586e31c8d021e2a3854f0dbd01560a580fd01ea01dc05f806101ba095404387430596014c02a8ae507520ccc318810b0f1e0d7c0ac8bc48217095405f82cb15ca0ea419986310cfa037419e83c90cbe1b3c3274077978a10cc023814b020203d407e8077049e095437f812d014e065489481b2814f095419780652206002c161800880ef052c07e80f5017e011c06e8087052206ca032c6e3049d01860a58f650b4e0194030832f02ae3e6a030cf6500ca16c2023c07706f604f406e814b0eae0dec032810b0b4204fc2df85a70d7a04f480f82550baa011c05f82cb161a029c11d816b024621ac3ca85750bc214ec08b80190db6018421782da8247151c091410b86f604fc2d0901f0d7a175406e814b12ba0c8c1f9832900ee04bc5e280bf024a0154028810b0aaa04ec14e8b0d06b20a8209dc0bf05962c341ac879f057101de80f89ab00ed04be127814b12ba0dec19480dd07e60c8c80f85bf178a02fc029810b02471b8c2f1410b8aee42a40ac4065827e04f40a586bb12ba10d40d38065049d036e097829b02ea26e206bc49316020062063c47b0031027634a8f9a812f019c00c40898766006203cc395221101ce2348018807b04e487f82c4802718743ba81a10d25003600689ab0031003603c8123001a407c39c86bd018e096a006c473007a00340c585090112046458a86bd002605ac141802701b5004e239808902321af401e807703161e7c28480450bba0bfc0cd80731e9a042c00984710d5a1ea4270849b012e04ec39d82b1026e07ac0fa87cf013a19fc14780d68277046416d4097823205f2044c73b008a177480f86bd055d00f6006818b0f3e142402285d50bba01e4091844b02761ae40f2901f0b7e1ce435e803d01120abc00c86530caa017c04b817d89f20b6a04bc7bf1a4e344c135817d0fae0eac1e386d9073a0b7a044c019057a096c10281b903f6017c04b83f518a632bc68d80890b7100f603c8739203e079400c891102461424022803d050a0af412d826500be1144692819f1a4100f63d482410e72407c0f28019122201e422581230f3e142402285dd0d7a00f416c891b04ad00f600c8567055e017c69282d309f20b5c143803d045d0906369813a83cb04ec006818b08d215d436a816a818f05a40fd4079801a062c141400d8b7e003201ec3f505310036284818b00f20304006901f0d7a00f40f28049094e170c180403d801a1af4284818b00f20304837901f1e9a00f2060c027218900f60228fa500321af403c85090f5e1e7c2ee90070079003600680790316142406386ef0d721b1c12780c10d320904234901f1629003635e800c8017002c15242db8016248a0cac00b0329046e005811a825f002c097412b801604aa16cc00b09e10b5e005876c82b3002c0ac42d380161d92167c00b20c90b0e00587868583002c19b42bd80162e2215cc00b08a5045e0058116856b002c5f242b180162c82157c00b12510ab600584a28557002c26c42a780162512150c00b07010a7600583b68537002c58e42938016253a04cc00b01310a3600588c2850f002c55242858016301a140c00b180909f60058a1284f7002c553426d80163032134c00b1429099e0058c1284cb002c60a425f8016306212ec00b1421096e0058a1884af002c50d42538016285a126c00b13e109260058a1c848f002c4d94243801627fa11fc00b17bd08e600587b4845f002c5c9421b80162e5a108c00b13b908160058b9883f7002c55641f780162aaa0fac00b155107be0058a9883d7002c55741d3801626620dec00b0735)))) (q (q (ReplayFast.packedGroup 6 0x7e00f8044824f1aa402241138d9a0112086c39d056903b61ce8684819b0eec02240bd85160112059cf8d008902c67b38044815f418402240ad881a0112055c7690089029e3f6804481270f9c02240838ed60112028c5e9115a014405740818102018429d84cc81033ecc37180230f7501fe2e480a680fb08cc022404b80960424038407b821a0112030c061002a0582030c4c3034a052a020c6e302d500fe4d1816f04a500c600a816d0a6a05aa017c413008900b62c18044802b02ac0588279029618ec02083d721b218ec020810102ce0182009c1e119f5001e00a81a7005e325413c8d0b04e6339433c80071a1e340c3ba8081017a341430e80131eaa33fc43883230f9232d40168093095a424c096402f805e06d4672402f9a06001c6878cc1002a069c13a8d0b192a00bc0bf86770db2343200acd03002a0e1c6604015824e069c0058d03019a005468540079a0605cc6858007002b09bc64a40078296044c3ec87c90fa2243c0188ce5034e09cc6608c95005e06240d88c51189a01fc31b803f0a5a050c0a48327095a33fc049807b000e01f46558083073a08d418786f10e3e005404383c9011602cc0d1852709b604fc0564083806233940d38c9504e6330401781130fb21f2403f8149095a024c03e8cab056e01ec0d8852d0fb61c2c0b981b31a1501fe07381130fb61c2c3ec88210f921f5c1d587d1121e00c467281a704e6330464a802f02e6342c0d887031a06312c6278d0501da1ccc22b80930a3a01ec003808300fe01f465582b7064e33fc0d7839d036708ec1228d0d04e221b43a78d08835f0c3c1e586f50eee162c6104113806233940d382731982325401781732076342a018c173043e0a0c0b981131a0a03b40184113822605cc6858d03192a18e433c8041029232d43e581ae82270c9425680311a0a01040b98d0b1a06325431c8679036500c60b98d0b1a06096464a8081006224343e28fa1064a044c11441738362069c68181b7065e0334672832519fe0e8c0b98044819b03340c141b7834e340c66081b519ca0e1c13a41b59a063304128821f037d06c60ab800b0ee6069c6818d0b036209cc31c8c9519ca020433c80bd1a0a010419281b3865e33fc3e58cb48363342c660800b034e325401786ed0db2341c68684b50cee13420d7c32519fd069e62d8cee834b04043a34113874633fa037c06f0d7a044c44185530a9204e47b28c3b023a0cbc19481a480df044c12a86bd049e220c2a98c3b006e066419784070e5e01ba089c88302261d0c88541a58dd21b243ac8238831704bc09e818a800707a400c812d000502e617881990172064c38884eb044606ea06fc0df0ef1063e0c7804482fb05f402241a3811600620cfc5490aa2054a0c2c4f909fa0a020bfc6210eea3fbc30d4013874619e40094131830a06240bf828280cb039c381851f00c90116098819f008a1af40b481ee833f05d40224131808a05dc09841238b6a3d62022d01f0089015e0978194808b090c0cf82430bba1af402b8045132e2834501879b026e2822071c12305e206641ca83390666069407187570a361bf443a82128343119443f807282670644099419f82f604c20cbd0711fb1065609e807302a5063632881ad025d04c611f901f157103660cc813104aa05ac33e80d90955062e0438073003103ee03984e081a7034c07d409b89de026a08bc11704a5036630680d881b7002c06d418387d209da08ec11d037d060600585b082ff002c0e3417d801618120abc00b02ad05e6239858082db11cc22d416788e611820aec47308b9006624b801882a7123c00c413f89fe006209ec507003104ee2438018826b19c400c412f8cda0062036c06d0031032e33080188167199400c409d88da0062045c46b0031021e2bd801880230acc4b985ff047a005c0e481ff00b2118c3e087f90302022c3018135040217dc00883d70dda032a037c00b0471019e1e2805880cb0ce425e819880ab13bc84e400b810e0da40054029836a0152005c06f0dc604a412a8635001600e40d380b302f20274032804900ce1004014801880cb01bc12a800b007203743c182610be2256c0324129825205fc131824b1ae102ce037800b041e063204ec0230139002e005808780de10e40b5400b80de1a940438347001a1b7437182550016428c3a38152810f1b74352806f0f521b8c04e800b80b2124c04382eb04c6002c063408789260064059812f010e33da097c47708fa33d2059c49301660062014c477005102ce7788cf908f23bb204ec12d06c214f2037c6e5013a01bc059409d98760da4037809d021d049e279805880df0334037801909f213f4006800b02de1d9c55f4125877e0162037c76701321ea427481b30ce201bc7c885511ee1031e6d88c9d1b6e124c0634123836e0bc40cc80b908aa04c406c40c58cea0b0205cc23104a9017e3378027228e08b40b6819904fe15740dd80c4801b1ea485189ab00321ebc35e901f001a011402f81250246269c4cf89a501722682091c125003205bc134827d0246259a092cacb05b5048e00c825d059e09a413e825b032e167a02fc9ab008a00643d786bd001a017c0b4817503f60a1c0f5827b03ea30cc3984117948a0f045034043865e010a04dc49d0d5e1e4c04d88468217068c0b540db81b60efc1e28bec81e3009c12a40db84be) (q (ReplayFast.packedGroup 6 0x5c391800f0aae1524017803f0066097427d8885071d005e002802f002305ec12d400f80460014022802f007e00340078017028e407c2b2801110a23db40a580e700de0f3401481570b9600cc12e826904b613ec292822b0e0602ca014c01110a6216c00680050aca1944022802f02f6095c134825b0e0e332200cc5cb02ae011401f802702fa00cc01d80188037172c87f4017967600fa007c03f0272210c80f8045007e0044427828f002e172c019828d001e08440be8019807a0432007c023005e407c019825d09f6001412d8269002e00fc09c85cb21fe004442787f1028e003c022848100aa02cc13e87030e3614e44348194802f407c017817b002221447b6800504ae09a412d90710cf50046011800d000a159401781470b9a13ec03d400f800a01143c4800d02ae08e2002c011000a020c5b38005007e003c00b801b00921312002c005002200da00ac17b04ad001601180110132009c017803f0bb60b3400a897100c200a4043812f031600642a8854f0a96001402081d509f613d4515404182f6091a014c023005e14c40a38011013213f42b0816d02ba173438b80290ae500ae09781e88053213c147803f059a009c3d28045070600cc12b8211123e093200ac6ed0dd2008c0178531028e00fc16687a5008a07a406b84fd0ac2031c2e686e5109e0a3c069802304ba28cc1e08289017a27ca008c0230f4a00bc01f866f005200540ad802b05fe14c41ca801103d213f403280c700ce0772008c023002a00fc0ad802b05fe0e542988027005219bc017812d023a086404680470022073405e86d909f613d42d684e3145500ae00a8029005e008c3378531016e01e4015812d09fa07a200ac029007e010400a801d85fe03743378395033202e410a808100dd0056014804105fe19bc01f80150086095400e8b65072a013200ecce90732018c03480b501de0072021c0290082066200ac0290082066401f802900820bfc04b801501ba19bc09c825502d60594021819f02bd010e0118042802b008c06e8057002a05ac021c0ff0add0106011802f008200ac27d84fd032201ea020c02704120474046810f004600bc27d84fd09ea064451580730cd500a602086ed00521b8c0ef4029808200a409e803f0dc605ac106804f016a422c021404f804601040278131005204f401f80f50e82005c07b404f808200a401f82ff01ba013c084806902962d7407780c2809f01045b2803f027200a409e804102a21644021c741009e01244474041816e008c0178029027a158427487a5008a00fc80f8531072a051c03285cd00ce04944288a3f146602f44168451012212ec4fd85870ef900a60148041080e1bb4021814a8053008c020800d1286021c274866f0f4a00fc09c85db026614c41ca8077027602ec39085550b321d642c7859d029a1bb4197802880ef008c298839501a200344a180870cde01dc2a787590dda1a5403c40d180461bb40ce40bb807e2214022802f0066095c1348559071d01060cc82ff00810196011802f0ac213f40a385cd10a23db4416825d04ae09a422f80650c890116019901f04921e6401f81391086008c0178033203e09742d784fb04b6158c2e6885310b62144124879704ae09a4579908101ce01141268725106e3e64123836505fe066485f816a808b00cc80f824910ba00fa019c17b005f003480f802f00661e6452340338046003480f80bb13ee28bc01787a5148a16dc12988cd007e0a243ae88a703a22d6c019802701a226e4022822501d61c0c345819b0cde009c2ed809f01c60e540cc804d010d03460118033203e003401787a5148a1d741298a2f017627dc14488a703a22d6c457864d07b600fc1768117013d00ce011901f001a00bc3d28a450eba094c51780bb13ee0a2445381d116b622a41fb8f6d07b616dc466803f13ce0b9c0108a370a6228ec07289b90cde0e54334819905fe0854324863d08de07043ef87570326034435587030552117c7138ee3006637ea072c3db03560d9c3ea834502062b9c5ae8f19060e02943ab80e4817700fc09c90ef0046003480f802f0f4a291401f8799148e1d7451788cd079a10544f38521146e04540888ae71e321402017c02f001a407c5218253007e04e4894885d079a291c3b38843148a080c51d402f801a407c0178a450b960aec01f402f801a407c52182ad007e04e405d83cd01f200bc523879d175103e6006901f148627dc39282ad04a600fc09c8bc28177003480f8a4313ee1c941568253007e01bc05d8fc315e228ea05dc00d203e290c4fb8725055a094c01f80f90b8a28ec7cc888901c202ea07cc0f9007d02ee1478289148d020e166803fa03e00fa022c00d0f4a045c022407b82f6097201fc00d007e05ec0b881d280bf02ec89f4045872a017a00fc07b0d86044c0178083003e0112026c21d042a01343a04053830e014c0e582d510aa0d5c7fe40d581aa07da078c5350215035601180d50501015e043805681ab04dc0674081858e07f4078402b8046002c094802b03060352028c54300e202740a940238046014203fc16903ed008e040802300fd00e601c802a81f304e4037814e80a3020407c87a6808b014402240e3873a038a008c39d0021036e1ce80da80bf017c0224117873a045a0a1c1450089027e04f804482370e7408d40e181c2011209fc2a30089) (ReplayFast.packedGroup 6 0x341408797003e032404f80a70016086a001c0030057428c0118009000e001408c854305fe00344a1801104da047c14082670062017a012cf6504bd000e008800d000a428c133803b0abe0024003829300021c0c78c80030ece052c0cc82ff012e097c07382550eae31c43af807c803f008c008800d05260a040008703000a1e5c2e587a50192033c3918fab013600d401e821a8017008401a400980460044006828100021c0c002800b0122097c2db868f0012033c06a8025003e047c1368909093a30c444580df07161d6c0a18034804b008c008800d0502002c12f868f012200043818e612146099a00fc0230022003400480d50502002c12f868f0b6e0004381813d00e602a400f87791f521d7406480cd011a022200fc023001a004410d82e30012035406782810016097c347809100021c0c002889d113e216c3f7838b006a049c06d822080130044006800b04be14c4133801f0046004400682810016097c34780010e06024473080050abe16dc3bc81231142113c4188057052a09b2003c0230022003414080010e0600243d2825f0b6e001c34780910a62099c730818b023e09b424e80df003f1d7401c40078012000438c8f19004600340088009016e0a6c002805d0002007c3d2812b000e0db401a8111006e00b4140870304ce06343888717052621a401980bf0056022c04e86d70dc60f3c012823703f100de0028011001a04e403f402d80460044006800104ce002438b90ff10d2008c87f8011001a0a0400087030012001405b829b00ba06343888717068e007c3d282930256001c1b68035022200cc05f802d0a96022c04e85a9079e12a401240338046001402e80010e060044006818508a206b469081f30dda33d2016c7a5017e00ac04586ed0dc6024c076824e803f1e6400440199086099a004c011001a00241338b3b01a900260118011001a033c14080010e06001408c800901921c8c00c801f006a0ab47d58a7b01ce02aa00fc0230022003406a8139019e0014140800901921c8c00c801b0a3a000438d88690b9615ac1498703014e00f408d87610bda00a445388a91eda216c22f873f027a19440f44019801a002411c401581ce1fec03740138046003400880cf000a0a0406a80010e06046401a82ad1f561e7414f83f10d1e004a004c0230a3a004400680d5019e0a04000800502321e5c189825f001200d41568015053606f402e8006802b000438180050716222415f872509aa113c445905f020a04d40f484e92102066417f8217043a06a419085cf069600b41cf835a8013004400680d5019e045420c8979015a002414d80f301b60162004c735000200140e7805d06f2001c190832b06c622e442f8053059218c403a40018002010442e8001001a007c00a8005023200242a180330471002600680150472008c0208001000a0064008800d003e0a6c02e803704ce0a041c180330e5a0614228803f01d2002410d80610dda0faa020c00500320044006807e8027027c10d40018026000400c8011001a001414981691e3207dc02084c500d63ba40478799040d010600280190022003400f829b00ba00d41b68f1902d207dc001800700260a4c020802701461bec0a082d103cd0106009800d0032004401a8005003e0a6c00a825f0436089c01cc7990191000e00281190005004e00c8011001a007c14d8005006a0db402e811901aa06f4003830b0007012c7a780708003003400c80110002033c02180d48003008c01f801f0132003400c8011006a0a6c01b801504be0014043812f0f320324113821b000213a408f800300ae15bc060400180460064008800d003e0a6c17480990502024400a825f0d1e00dc00281190002004c01c8ef321da0142009c0990dc6361a000c0190022003400f829b05d20264002805d002a097c00986e3000100fe01180190022003400f829b05d20264002805d002a097c08c81850a8633dc3718012803f00440068019000a01fc008800d003200dc133801504be001408c803f019e1c1c020821b0086011442e801f006a0ab41f181050e4a0e2c7ec888901ce0afc0624045801a005411c40438046004400a800d0032097c01b82670e0e00142af82810d1e010c064875d210a0a7a021c02300220054006801904be0a04347803704ce001408c885d022600d415680db11e501060118011002a003400c825f006e099c3838281000a415c01a838b1112222c14781d10082135c7d480e10191010600680190022415c01a82931e32027c0b1880b019100fe01183470022003400c803704ce0a4c140801504be00143cc84070192220c573875d079a025401f826d0052048405780871862038a01fc40715ce00440068019052602940508757029500ee008800d00fe001201bc1010b8a004400680190cba21cc06a4033810e04bc4714029804600440068028805f008c00686ef0c9e022c23789428053086c14080c90a4209b200cc1770009005e0088005001a0a6c1bc80ce802b055c083401182ea0012007c66f07060bfc8a380d8800b407c002802f0022008c00a85cb02ae002c0078557000a0114017803f02720034391803304ba0a342d784fb2016213c3f8828f003600641088055090209f405980b1014e04fc381871b02f212440428869027a032c35f882702b2078c0ff81e8802b00bc00a8023008a))) (q (q (ReplayFast.packedGroup 3 0x8c01d8011001a14c413387a504be0024003828100021c0c00281190a86117c007801d0f3220e401a821b19060322001c011001a001403f802300061a2c008800d04da001c14982812146002c133825f0062032401080cf002622c4088821b02aa009c0ef4021804600340088031019200ac001868b04da002400382930502000400281190e2e1c440978029006a008410d8027003a201c0e181df0e9231dc017402980220034136800b04be00c4064875d0012063c1c1872d01d2046c014403180220034136800b04be1e64016c011001a428c13380cf10ba007e00880050232003401a82ad032d002e01180090022) (ReplayFast.packedGroup 2 0x1bdc426801e801f0044006800b01aa04e4012800f000604f4008800d001603540678293005a007c0648111002a140484580fa801f000c039813d0022003400580d502720014067856b000e000438180fd003601b4845825f002e137c04486ad20020322005c0230006001c00085310e2e002c7c180568017)) (q (ReplayFast.packedGroup 1 0x1474002800d0022002c067856b01aa000c2eb8009000e016c14080010e06046400781850a86117c0bc82ff033220fc078818110521c7c12f81a10a32) (ReplayFast.packedGroup 0 0xa05dc008800d0016035409c80190046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24899 : (runProg 6 (evenMask 217) (s24899,get4 s24899 0) p24899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h90 h94 h120 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s24899 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1022,Z5003,Z1022,Z1022⟩,⟨Z1603,Z5761,Z1603,Z1603⟩,⟨(R u113 Z2512 113),(R Z7259 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1145 u70 70) u94 94),Z5227,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1862,Z6454,Z1862,Z1862⟩,⟨(R u113 Z2719 113),Z7553,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4308,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u120 Z1242 120),Z5352,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2077,Z6833,Z2077,Z2077⟩,⟨Z2942,(R Z7735 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4688,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u90 Z1442 90),Z5529,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2294,(R Z6975 u70 70),Z2294,Z2294⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,Z5022,Z1044,Z1044⟩,⟨Z1621,Z5795,Z1621,Z1621⟩,⟨(R u49 Z2529 49),Z7419,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z341,Z3878,Z341,Z341⟩,⟨Z1161,Z5267,Z1161,Z1161⟩,⟨(R u109 Z1924 109),(R Z6727 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2772 120),Z7591,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u16 Z576 16),Z4412,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u90 Z1337 90),Z5381,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2176,Z6863,Z2176,Z2176⟩,⟨Z2999,(R Z7776 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u90 Z926 90),Z4931,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1468,Z5559,Z1468,Z1468⟩,⟨(R u109 Z2324 109),(R (R Z7002 u70 70) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1091,Z5046,Z1091,Z1091⟩,⟨(R u128 Z1660 128),Z5856,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2579 49),(R Z7459 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z359 8),Z4080,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1182,Z5289,Z1182,Z1182⟩,⟨Z1969,Z6783,Z1969,Z1969⟩,⟨(R u120 Z2820 120),Z7623,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4544,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1365,Z5444,Z1365,Z1365⟩,⟨(R u107 Z2226 107),(R Z6898 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3074 u64 64),Z7818,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z972,Z4952,Z972,Z972⟩,⟨Z1523,Z5667,Z1523,Z1523⟩,⟨(R u109 Z2360 109),Z7068,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3793,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1108,Z5207,Z1108,Z1108⟩,⟨Z1781,(R (R Z6066 u70 70) u94 94),Z1781,Z1781⟩,⟨(R u120 Z2660 120),Z7507,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4208,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1201,Z5315,Z1201,Z1201⟩,⟨Z2044,Z6804,Z2044,Z2044⟩,⟨(R u120 Z2879 120),Z7660,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4612,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1411,Z5468,Z1411,Z1411⟩,⟨(R u43 Z2247 43),(R Z6954 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z998,Z4971,Z998,Z998⟩,⟨Z1582,Z5716,Z1582,Z1582⟩,⟨(R u128 Z2478 128),Z7110,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3601,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1027,Z5009,Z1027,Z1027⟩,⟨Z1609,Z5766,Z1609,Z1609⟩,⟨(R u113 Z2517 113),Z7399,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1149,Z5233,Z1149,Z1149⟩,⟨Z1875,(R Z6588 u94 94),Z1875,Z1875⟩,⟨Z2731,Z7562,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z545 107),Z4330,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1275 u26 26),Z5360,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u120 Z2083 120),Z6843,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z2968 u26 26),(R Z7739 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4708,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1448,Z5536,Z1448,Z1448⟩,⟨(R u45 Z2310 45),(R Z6979 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,Z5028,Z1067,Z1067⟩,⟨Z1625,Z5810,Z1625,Z1625⟩,⟨(R u113 Z2549 113),Z7428,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z346,Z3883,Z346,Z346⟩,⟨Z1165,Z5271,Z1165,Z1165⟩,⟨(R u109 Z1936 109),Z6736,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 Z2776 120),Z7595,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z599,Z4484,Z599,Z599⟩,⟨(R u90 Z1347 90),Z5396,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2196,Z6871,Z2196,Z2196⟩,⟨(R u107 Z3028 107),(R Z7782 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z936,Z4936,Z936,Z936⟩,⟨Z1503,Z5569,Z1503,Z1503⟩,⟨(R u109 Z2328 109),(R (R Z7006 u70 70) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1096,Z5054,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5868,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),Z7475,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4096,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1186,Z5293,Z1186,Z1186⟩,⟨(R Z1992 u70 70),Z6788,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2833,Z7630,Z2833,Z2833⟩⟩,⟨⟨(R u109 Z664 109),Z4560,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1383,Z5451,Z1383,Z1383⟩,⟨(R u107 Z2230 107),(R Z6934 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3079 128)⟩,⟨⟨Z985,Z4957,Z985,Z985⟩,⟨(R Z1541 u26 26),Z5675,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7073 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3378⟩⟩,⟨⟨⟨Z181,Z3810,Z181,Z181⟩,⟨Z1112,Z5212,Z1112,Z1112⟩,⟨(R u107 Z1815 107),Z6110,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2667 120),Z7525,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4228,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u8 Z1213 8),Z5319,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2049,Z6812,Z2049,Z2049⟩,⟨(R u128 (R u120 Z2884 120) 128),Z7665,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4632,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1419,Z5481,Z1419,Z1419⟩,⟨(R u43 Z2251 43),(R Z6961 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1002,Z4976,Z1002,Z1002⟩,⟨Z1586,Z5736,Z1586,Z1586⟩,⟨(R u49 Z2492 49),Z7133,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z5013,Z1032,Z1032⟩,⟨Z1613,Z5772,Z1613,Z1613⟩,⟨(R u113 Z2521 113),Z7406,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3863,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1153,Z5250,Z1153,Z1153⟩,⟨Z1885,(R Z6718 u70 70),Z1885,Z1885⟩,⟨(R Z2755 u56 56),Z7572,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4348,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1281 90),Z5367,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2097 u72 72),(R Z6849 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u90 Z2976 90),Z7754,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z904 u26 26),Z4922,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u90 Z1452 90),Z5541,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2315 109),(R Z6993 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,Z5033,Z1072,Z1072⟩,⟨Z1630,Z5826,Z1630,Z1630⟩,⟨(R u113 Z2553 113),Z7445,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z350 u72 72),Z4056,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1173,Z5276,Z1173,Z1173⟩,⟨Z1955,Z6743,Z1955,Z1955⟩,⟨(R Z2808 u56 56),(R Z7600 u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z615,Z4508,Z615,Z615⟩,⟨(R (R u90 Z1354 90) u94 94),Z5410,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2204,(R Z6886 u70 70),Z2204,Z2204⟩,⟨(R u107 Z3041 107),(R Z7789 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z959,Z4941,Z959,Z959⟩,⟨Z1509,Z5579,Z1509,Z1509⟩,⟨(R u45 Z2332 45),(R Z7016 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1100,Z5194,Z1100,Z1100⟩,⟨Z1742,Z5992,Z1742,Z1742⟩,⟨Z2628,Z7489,Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4112,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1191,Z5300,Z1191,Z1191⟩,⟨Z1996,Z6794,Z1996,Z1996⟩,⟨(R u120 Z2870 120),Z7648,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z4572,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1391,Z5456,Z1391,Z1391⟩,⟨(R u107 Z2239 107),(R Z6940 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 Z3091 128)⟩,⟨⟨Z990,Z4961,Z990,Z990⟩,⟨Z1574,Z5693,Z1574,Z1574⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7091,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3488⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3816,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1119,Z5216,Z1119,Z1119⟩,⟨(R u107 Z1828 107),(R Z6316 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2673 120),(R Z7532 u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4244,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1228,Z5324,Z1228,Z1228⟩,⟨Z2054,(R Z6820 u94 94),Z2054,Z2054⟩,⟨Z2893,Z7673,Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4652,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1423,Z5487,Z1423,Z1423⟩,⟨(R u107 Z2271 107),(R Z6965 u70 70),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3153⟩,⟨⟨Z1006,Z4992,Z1006,Z1006⟩,⟨Z1590,Z5752,Z1590,Z1590⟩,⟨(R u49 Z2502 49),(R Z7142 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,Z5018,Z1039,Z1039⟩,⟨Z1617,Z5781,Z1617,Z1617⟩,⟨(R u49 Z2525 49),Z7413,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3874,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1157,Z5258,Z1157,Z1157⟩,⟨Z1889,(R Z6723 u70 70),Z1889,Z1889⟩,⟨(R u120 Z2762 120),Z7576,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z565,Z4392,Z565,Z565⟩,⟨(R u90 Z1287 90),Z5374,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6856,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2988 90),(R Z7769 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u90 Z920 90),Z4927,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1459,Z5548,Z1459,Z1459⟩,⟨(R u109 Z2320 109),(R Z6997 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1083,Z5041,Z1083,Z1083⟩,⟨(R u16 Z1639 16),Z5836,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2557 113),(R Z7455 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4066,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1178,Z5282,Z1178,Z1178⟩,⟨Z1964,Z6779,Z1964,Z1964⟩,⟨(R u120 Z2816 120),Z7607,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4528,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5420,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2213 43),(R (R Z6892 u70 70) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3047,Z7798,Z3047,Z3047⟩⟩,⟨⟨Z968,Z4947,Z968,Z968⟩,⟨(R Z1515 u94 94),Z5658,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2356 109),(R Z7023 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1104,Z5201,Z1104,Z1104⟩,⟨Z1769,(R Z6044 u70 70),Z1769,Z1769⟩,⟨(R Z2650 u56 56),Z7499,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4194,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1196,Z5305,Z1196,Z1196⟩,⟨Z2020,Z6800,Z2020,Z2020⟩,⟨(R u128 (R u120 Z2875 120) 128),(R Z7655 u94 94),(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨(R u16 Z730 16),Z4592,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1407,Z5464,Z1407,Z1407⟩,⟨(R u43 Z2243 43),(R Z6947 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3102⟩,⟨⟨Z994,Z4967,Z994,Z994⟩,⟨Z1578,Z5700,Z1578,Z1578⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7103,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3495⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3823,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1134,Z5221,Z1134,Z1134⟩,⟨Z1850,Z6338,Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R Z7536 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u90 Z499 90),Z4266,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u120 Z1234 120),Z5329,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u8 Z2062 8),Z6824,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u113 Z2924 113),(R Z7688 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z796 16),Z4668,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1433,Z5502,Z1433,Z1433⟩,⟨(R u107 Z2275 107),(R Z6969 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1016,Z4999,Z1016,Z1016⟩,⟨Z1599,Z5756,Z1599,Z1599⟩,⟨(R u113 Z2508 113),(R Z7229 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3582,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1024,Z5004,Z1024,Z1024⟩,⟨Z1604,Z5762,Z1604,Z1604⟩,⟨(R u113 Z2513 113),(R Z7260 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1146 u70 70) u94 94),Z5229,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1863,(R Z6458 u94 94),Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z7557,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z4310,Z512,Z512⟩,⟨(R u120 Z1245 120),Z5353,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u120 Z2078 120),(R Z6839 u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2946,(R Z7736 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4692,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u90 Z1443 90),Z5530,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2299 45),(R Z6976 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1063,Z5023,Z1063,Z1063⟩,⟨Z1622,Z5802,Z1622,Z1622⟩,⟨(R u49 Z2530 49),Z7420,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,⟨Z1162,Z5268,Z1162,Z1162⟩,⟨(R u109 Z1925 109),(R Z6728 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2773 120),Z7592,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u16 Z577 16),Z4416,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u90 Z1341 90),Z5384,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2177,Z6865,Z2177,Z2177⟩,⟨(R u43 Z3005 43),(R Z7777 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u90 Z927 90),Z4932,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1471,Z5561,Z1471,Z1471⟩,⟨(R u109 Z2325 109),(R (R Z7003 u70 70) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z1093,Z5048,Z1093,Z1093⟩,⟨(R u128 Z1669 128),Z5860,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 Z2588 49),Z7463,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z360 8),Z4082,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1183,Z5290,Z1183,Z1183⟩,⟨Z1981,(R Z6784 u94 94),Z1981,Z1981⟩,⟨(R u120 Z2821 120),Z7624,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u109 Z659 109),Z4548,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1371,Z5446,Z1371,Z1371⟩,⟨(R u107 Z2227 107),(R (R Z6908 u70 70) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3075 u64 64),Z7833,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z980,Z4954,Z980,Z980⟩,⟨Z1528,Z5669,Z1528,Z1528⟩,⟨(R u109 Z2361 109),Z7069,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3328⟩⟩,⟨⟨⟨Z175,Z3794,Z175,Z175⟩,⟨Z1109,Z5208,Z1109,Z1109⟩,⟨Z1782,(R (R Z6068 u70 70) u94 94),Z1782,Z1782⟩,⟨(R u120 Z2661 120),Z7508,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4212,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u8 Z1204 8),Z5316,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2046,Z6806,Z2046,Z2046⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7662,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4616,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1412,Z5470,Z1412,Z1412⟩,⟨(R u43 Z2248 43),(R Z6955 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3134 109)⟩,⟨⟨Z999,Z4972,Z999,Z999⟩,⟨Z1583,Z5720,Z1583,Z1583⟩,⟨(R Z2483 u80 80),Z7112,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3602,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1028,Z5010,Z1028,Z1028⟩,⟨Z1610,Z5767,Z1610,Z1610⟩,⟨(R u113 Z2518 113),(R Z7402 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3859,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1150,Z5234,Z1150,Z1150⟩,⟨Z1876,(R Z6713 u70 70),Z1876,Z1876⟩,⟨Z2734,(R Z7569 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z547 107),Z4332,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1276 u26 26),Z5362,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u120 Z2087 120),Z6844,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R Z2970 u26 26),Z7744,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4724,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1449,Z5537,Z1449,Z1449⟩,⟨(R u45 Z2312 45),(R Z6980 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1068,Z5029,Z1068,Z1068⟩,⟨Z1626,Z5821,Z1626,Z1626⟩,⟨(R u113 Z2550 113),Z7429,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3884,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1166,Z5272,Z1166,Z1166⟩,⟨Z1939,Z6738,Z1939,Z1939⟩,⟨Z2785,(R Z7597 u94 94),Z2785,Z2785⟩⟩,⟨⟨(R Z612 u80 80),Z4488,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u90 Z1348 90),Z5402,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2200,Z6872,Z2200,Z2200⟩,⟨(R u107 Z3033 107),(R Z7783 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z941,Z4937,Z941,Z941⟩,⟨Z1504,Z5570,Z1504,Z1504⟩,⟨Z2329,(R (R Z7007 u70 70) u94 94),Z2329,Z2329⟩,(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1097,Z5055,Z1097,Z1097⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5989,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),Z7479,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4100,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1188,Z5295,Z1188,Z1188⟩,⟨(R Z1993 u70 70),Z6789,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2839,(R Z7643 u94 94),Z2839,Z2839⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z4564,(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1384,Z5453,Z1384,Z1384⟩,⟨(R u107 Z2232 107),(R Z6936 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3083 128)⟩,⟨⟨Z986,Z4958,Z986,Z986⟩,⟨(R (R Z1544 u14 14) u26 26),Z5681,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7078,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3412⟩⟩,⟨⟨⟨Z182,Z3811,Z182,Z182⟩,⟨Z1113,Z5213,Z1113,Z1113⟩,⟨(R u107 Z1818 107),Z6302,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2669,Z7526,Z2669,Z2669⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4232,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u8 Z1215 8),Z5320,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2050,Z6814,Z2050,Z2050⟩,⟨(R u120 Z2885 120),Z7667,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u16 Z783 16),Z4640,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1420,Z5482,Z1420,Z1420⟩,⟨(R u43 Z2252 43),(R (R Z6962 u70 70) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z1003,Z4977,Z1003,Z1003⟩,⟨Z1587,Z5744,Z1587,Z1587⟩,⟨(R u49 Z2495 49),(R Z7139 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,Z5014,Z1036,Z1036⟩,⟨Z1614,Z5774,Z1614,Z1614⟩,⟨Z2522,Z7407,Z2522,Z2522⟩⟩,⟨⟨(R Z272 u14 14),Z3866,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1154,Z5253,Z1154,Z1154⟩,⟨Z1886,(R Z6719 u70 70),Z1886,Z1886⟩,⟨(R Z2756 u56 56),Z7573,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4352,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1283 90),Z5368,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6850 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2979 90),Z7755,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z905 u26 26),Z4923,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u90 Z1453 90),Z5543,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2316 109),(R Z6994 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,Z5034,Z1076,Z1076⟩,⟨(R u16 Z1631 16),Z5827,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2554 113),Z7449,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z351 u72 72),Z4060,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1175,Z5277,Z1175,Z1175⟩,⟨Z1956,Z6744,Z1956,Z1956⟩,⟨(R Z2809 u56 56),(R Z7601 u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z616 u80 80),Z4512,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5411,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2205,(R Z6887 u70 70),Z2205,Z2205⟩,⟨(R u107 Z3042 107),(R Z7791 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z960,Z4942,Z960,Z960⟩,⟨Z1510,Z5580,Z1510,Z1510⟩,⟨(R u45 Z2334 45),(R Z7017 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1101,Z5196,Z1101,Z1101⟩,⟨Z1754,Z6006,Z1754,Z1754⟩,⟨Z2642,Z7491,Z2642,Z2642⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4116,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1192,Z5301,Z1192,Z1192⟩,⟨Z2006,Z6796,Z2006,Z2006⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z7652 u94 94),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4580,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1397,Z5457,Z1397,Z1397⟩,⟨(R u107 Z2240 107),(R Z6941 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 Z3096 128)⟩,⟨⟨Z991,Z4963,Z991,Z991⟩,⟨Z1575,Z5696,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7095,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3489⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3817,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1122,Z5217,Z1122,Z1122⟩,⟨Z1837,Z6326,Z1837,Z1837⟩,⟨Z2678,(R Z7533 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u78 Z496 78),Z4246,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1229,Z5325,Z1229,Z1229⟩,⟨(R u8 Z2056 8),Z6821,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u49 Z2902 49),Z7674,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z787 16),Z4656,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1430,Z5494,Z1430,Z1430⟩,⟨(R u107 Z2272 107),(R Z6966 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3158⟩,⟨⟨Z1007,Z4994,Z1007,Z1007⟩,⟨Z1591,Z5753,Z1591,Z1591⟩,⟨(R u49 Z2505 49),Z7152,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1040,Z5019,Z1040,Z1040⟩,⟨Z1618,Z5782,Z1618,Z1618⟩,⟨(R u49 Z2526 49),(R Z7414 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3875,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1158,Z5260,Z1158,Z1158⟩,⟨Z1890,(R Z6724 u70 70),Z1890,Z1890⟩,⟨(R u120 Z2763 120),(R Z7588 u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u16 Z566 16),Z4396,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1306,Z5375,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6857,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2990 90),(R Z7771 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z921,Z4928,Z921,Z921⟩,⟨Z1464,Z5550,Z1464,Z1464⟩,⟨(R u109 Z2321 109),(R Z6998 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,Z5042,Z1088,Z1088⟩,⟨(R u16 Z1642 16),Z5837,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2558 113),(R Z7456 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4068,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1179,Z5284,Z1179,Z1179⟩,⟨Z1965,Z6780,Z1965,Z1965⟩,⟨(R u120 Z2817 120),Z7608,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4532,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1360,Z5421,Z1360,Z1360⟩,⟨(R u43 Z2222 43),(R Z6893 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3052,Z7803,Z3052,Z3052⟩⟩,⟨⟨Z969,Z4949,Z969,Z969⟩,⟨(R Z1516 u94 94),Z5661,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2357 109),(R Z7027 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3319⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨Z1105,Z5202,Z1105,Z1105⟩,⟨Z1778,(R Z6052 u70 70),Z1778,Z1778⟩,⟨(R Z2651 u56 56),Z7502,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u8 Z372 8),Z4196,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1197,Z5306,Z1197,Z1197⟩,⟨Z2021,Z6801,Z2021,Z2021⟩,⟨(R u120 Z2876 120),(R Z7656 u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z764,Z4596,Z764,Z764⟩,⟨Z1408,Z5465,Z1408,Z1408⟩,⟨(R u43 Z2244 43),(R Z6949 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3105⟩,⟨⟨Z995,Z4968,Z995,Z995⟩,⟨Z1579,Z5701,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7105,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3496⟩⟩,⟨⟨⟨Z194,Z3825,Z194,Z194⟩,⟨(R (R Z1142 u70 70) u94 94),Z5223,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1853,Z6342,Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z7537 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u90 Z501 90),Z4268,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u120 Z1236 120),Z5330,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u8 Z2064 8),Z6825,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u113 Z2928 113),(R Z7700 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4672,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1434 u26 26),Z5521,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2276 107),(R Z6972 u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1017,Z5000,Z1017,Z1017⟩,⟨Z1600,Z5758,Z1600,Z1600⟩,⟨(R u113 Z2509 113),Z7230,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1025,Z5006,Z1025,Z1025⟩,⟨Z1606,Z5763,Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R Z7261 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3848,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5230,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1866,(R Z6460 u94 94),Z1866,Z1866⟩,⟨(R u113 Z2725 113),Z7558,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4322,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1248 u72 72),Z5356,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2080,Z6841,Z2080,Z2080⟩,⟨Z2947,(R Z7737 u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4700,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1445,Z5532,Z1445,Z1445⟩,⟨(R u45 Z2300 45),(R Z6977 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,Z5024,Z1064,Z1064⟩,⟨Z1623,Z5808,Z1623,Z1623⟩,⟨(R u49 Z2531 49),(R Z7425 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z344,Z3881,Z344,Z344⟩,⟨Z1163,Z5269,Z1163,Z1163⟩,⟨(R u109 Z1930 109),Z6733,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2774 120),Z7593,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z579,Z4420,Z579,Z579⟩,⟨(R u90 Z1342 90),Z5389,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2178,Z6869,Z2178,Z2178⟩,⟨(R u43 Z3009 43),(R Z7778 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u90 Z929 90),Z4934,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1477,Z5563,Z1477,Z1477⟩,⟨(R u109 Z2326 109),(R (R Z7004 u70 70) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1094,Z5049,Z1094,Z1094⟩,⟨(R (R Z1672 u80 80) u94 94),Z5866,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2602 113),Z7464,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4084,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1184,Z5291,Z1184,Z1184⟩,⟨Z1990,Z6785,Z1990,Z1990⟩,⟨(R u120 Z2822 120),Z7625,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u109 Z660 109),Z4552,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1381,Z5447,Z1381,Z1381⟩,⟨(R u107 Z2228 107),(R Z6932 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3077 u64 64)⟩,⟨⟨Z983,Z4955,Z983,Z983⟩,⟨Z1534,Z5671,Z1534,Z1534⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7070,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3372⟩⟩,⟨⟨⟨Z176,Z3799,Z176,Z176⟩,⟨Z1110,Z5210,Z1110,Z1110⟩,⟨Z1784,(R Z6086 u70 70),Z1784,Z1784⟩,⟨Z2662,Z7509,Z2662,Z2662⟩⟩,⟨⟨Z455,Z4216,Z455,Z455⟩,⟨(R u8 Z1207 8),Z5317,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2047,Z6808,Z2047,Z2047⟩,⟨(R u128 (R u120 Z2881 120) 128),Z7663,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨(R Z775 u80 80),Z4624,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1413,Z5471,Z1413,Z1413⟩,⟨(R u43 Z2249 43),(R Z6956 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3141 109)⟩,⟨⟨Z1000,Z4973,Z1000,Z1000⟩,⟨Z1584,Z5726,Z1584,Z1584⟩,⟨(R u49 Z2490 49),Z7114,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3606,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1029,Z5011,Z1029,Z1029⟩,⟨Z1611,Z5769,Z1611,Z1611⟩,⟨(R u113 Z2519 113),Z7403,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1151,Z5247,Z1151,Z1151⟩,⟨Z1877,(R Z6716 u70 70),Z1877,Z1877⟩,⟨Z2752,Z7570,Z2752,Z2752⟩⟩,⟨⟨(R u107 Z548 107),Z4337,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1278 u26 26),Z5363,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u120 Z2089 120),Z6845,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R Z2971 u26 26),Z7748,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z883,Z4732,Z883,Z883⟩,⟨(R u90 Z1450 90),Z5539,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2313 109),(R (R Z6983 u70 70) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,Z5030,Z1070,Z1070⟩,⟨Z1627,Z5823,Z1627,Z1627⟩,⟨(R u113 Z2551 113),Z7430,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3885,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1167,Z5274,Z1167,Z1167⟩,⟨Z1943,(R Z6739 u94 94),Z1943,Z1943⟩,⟨Z2787,(R Z7598 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z613 u80 80),Z4492,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u90 Z1349 90),Z5403,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2201,Z6875,Z2201,Z2201⟩,⟨(R u107 Z3035 107),(R Z7785 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z957,Z4938,Z957,Z957⟩,⟨Z1506,Z5572,Z1506,Z1506⟩,⟨(R u45 Z2330 45),(R Z7012 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1098,Z5056,Z1098,Z1098⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5990,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),Z7480,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z365 8),Z4102,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1189,Z5297,Z1189,Z1189⟩,⟨(R Z1994 u70 70),Z6790,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2867 120),Z7644,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4568,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1385,Z5454,Z1385,Z1385⟩,⟨(R u107 Z2235 107),(R (R Z6937 u70 70) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 Z3085 128)⟩,⟨⟨Z988,Z4959,Z988,Z988⟩,⟨Z1572,Z5685,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7083,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3417⟩⟩,⟨⟨⟨Z183,Z3813,Z183,Z183⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R u107 Z1819 107),Z6304,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2671 120),Z7527,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4234,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u8 Z1218 8),Z5321,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2051,Z6818,Z2051,Z2051⟩,⟨(R u128 (R u120 Z2886 120) 128),Z7668,(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨(R u16 Z784 16),Z4644,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1421,Z5483,Z1421,Z1421⟩,⟨(R u107 Z2269 107),(R Z6963 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z1004,Z4978,Z1004,Z1004⟩,⟨Z1588,Z5745,Z1588,Z1588⟩,⟨(R u49 Z2496 49),(R Z7140 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,Z5015,Z1037,Z1037⟩,⟨Z1615,Z5776,Z1615,Z1615⟩,⟨(R u49 Z2523 49),Z7408,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1155,Z5255,Z1155,Z1155⟩,⟨Z1887,(R Z6721 u70 70),Z1887,Z1887⟩,⟨(R Z2757 u56 56),Z7574,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4384,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1284 90),Z5372,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6851 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2982 90),Z7763,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z907 u26 26),Z4925,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u90 Z1454 90),Z5544,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2317 109),(R Z6995 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z5035,Z1077,Z1077⟩,⟨(R u16 Z1633 16),Z5830,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2555 113),(R Z7453 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z352,Z4062,Z352,Z352⟩,⟨Z1176,Z5279,Z1176,Z1176⟩,⟨Z1959,Z6754,Z1959,Z1959⟩,⟨(R Z2810 u56 56),(R Z7602 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z617 u80 80),Z4516,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5416,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2206,(R Z6889 u70 70),Z2206,Z2206⟩,⟨(R u107 Z3044 107),(R Z7792 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z962,Z4944,Z962,Z962⟩,⟨(R Z1513 u94 94),Z5585,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2335 45),(R Z7018 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,Z5197,Z1102,Z1102⟩,⟨Z1755,Z6008,Z1755,Z1755⟩,⟨Z2648,(R Z7492 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z369 8),Z4118,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1193,Z5302,Z1193,Z1193⟩,⟨Z2017,(R Z6797 u94 94),Z2017,Z2017⟩,⟨(R u120 Z2873 120),(R Z7653 u94 94),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z4584,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1398,Z5459,Z1398,Z1398⟩,⟨(R u107 Z2241 107),(R Z6942 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 Z3097 128)⟩,⟨⟨Z992,Z4964,Z992,Z992⟩,⟨Z1576,Z5697,Z1576,Z1576⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7097,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3818,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1125,Z5219,Z1125,Z1125⟩,⟨Z1840,Z6334,Z1840,Z1840⟩,⟨Z2681,(R Z7534 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4248,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u120 Z1231 120),Z5326,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u8 Z2058 8),Z6822,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u49 Z2911 49),Z7678,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4664,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1431,Z5500,Z1431,Z1431⟩,⟨(R u107 Z2273 107),(R Z6967 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3176⟩,⟨⟨Z1008,Z4996,Z1008,Z1008⟩,⟨Z1592,Z5754,Z1592,Z1592⟩,⟨(R u113 Z2506 113),Z7167,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,Z5020,Z1041,Z1041⟩,⟨Z1619,Z5787,Z1619,Z1619⟩,⟨(R u49 Z2527 49),Z7417,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z320,Z3876,Z320,Z320⟩,⟨Z1159,Z5263,Z1159,Z1159⟩,⟨(R u45 Z1892 45),(R Z6725 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2764 120),Z7589,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z568,Z4400,Z568,Z568⟩,⟨(R u90 Z1335 90),Z5377,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2155,Z6858,Z2155,Z2155⟩,⟨(R u90 Z2991 90),(R Z7772 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u90 Z923 90),Z4929,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1466,Z5556,Z1466,Z1466⟩,⟨(R u109 Z2322 109),(R Z6999 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1089,Z5044,Z1089,Z1089⟩,⟨(R Z1647 u64 64),Z5838,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2575,(R Z7457 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z357 8),Z4076,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1180,Z5286,Z1180,Z1180⟩,⟨Z1966,Z6781,Z1966,Z1966⟩,⟨(R u120 Z2818 120),Z7610,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4534,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1361,Z5423,Z1361,Z1361⟩,⟨(R u43 Z2224 43),(R Z6895 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3067,Z7808,Z3067,Z3067⟩⟩,⟨⟨Z970,Z4950,Z970,Z970⟩,⟨(R Z1517 u94 94),Z5662,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2358 109),(R Z7031 u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3769,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1106,Z5203,Z1106,Z1106⟩,⟨Z1779,(R Z6054 u70 70),Z1779,Z1779⟩,⟨Z2652,(R Z7503 u94 94),Z2652,Z2652⟩⟩,⟨⟨Z406,Z4200,Z406,Z406⟩,⟨Z1198,Z5312,Z1198,Z1198⟩,⟨Z2038,Z6802,Z2038,Z2038⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z7657 u94 94),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z767,Z4600,Z767,Z767⟩,⟨Z1409,Z5466,Z1409,Z1409⟩,⟨(R u43 Z2245 43),(R (R Z6950 u70 70) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z996,Z4969,Z996,Z996⟩,⟨Z1580,Z5707,Z1580,Z1580⟩,⟨Z2435,Z7108,Z2435,Z2435⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u94 94),Z5224,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1856,Z6404,Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z7542,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4280,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1238,Z5335,Z1238,Z1238⟩,⟨(R u8 Z2067 8),Z6827,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u113 Z2934 113),(R Z7733 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4676,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 Z1440 90),Z5522,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2277 107),(R (R Z6973 u70 70) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1018,Z5001,Z1018,Z1018⟩,⟨Z1601,Z5759,Z1601,Z1601⟩,⟨(R u113 Z2510 113),(R Z7248 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3598,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1026,Z5007,Z1026,Z1026⟩,⟨Z1608,Z5765,Z1608,Z1608⟩,⟨(R u113 Z2516 113),Z7398,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z5232,Z1148,Z1148⟩,⟨Z1870,(R Z6586 u94 94),Z1870,Z1870⟩,⟨(R u113 Z2726 113),Z7561,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4324,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1254,Z5357,Z1254,Z1254⟩,⟨(R u120 Z2081 120),Z6842,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2958,(R Z7738 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4704,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1447,Z5533,Z1447,Z1447⟩,⟨(R u45 Z2309 45),(R Z6978 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨Z35,Z3654,Z35,Z35⟩,⟨Z1065,Z5026,Z1065,Z1065⟩,⟨Z1624,Z5809,Z1624,Z1624⟩,⟨(R u49 Z2532 49),Z7426,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z345,Z3882,Z345,Z345⟩,⟨Z1164,Z5270,Z1164,Z1164⟩,⟨(R u109 Z1931 109),Z6735,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2775 120),Z7594,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u16 Z582 16),Z4472,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u90 Z1343 90),Z5395,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2195,Z6870,Z2195,Z2195⟩,⟨(R u43 Z3018 43),(R Z7780 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z932,Z4935,Z932,Z932⟩,⟨Z1490,Z5564,Z1490,Z1490⟩,⟨(R u109 Z2327 109),(R (R Z7005 u70 70) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5050,Z1095,Z1095⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5867,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2605 113),Z7474,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4092,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1185,Z5292,Z1185,Z1185⟩,⟨(R Z1991 u70 70),Z6787,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 Z2823 120),Z7628,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4556,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1382,Z5449,Z1382,Z1382⟩,⟨(R u107 Z2229 107),(R Z6933 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3078 u64 64)⟩,⟨⟨Z984,Z4956,Z984,Z984⟩,⟨(R (R Z1540 u14 14) u26 26),Z5674,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2363 109),Z7072,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3375⟩⟩,⟨⟨⟨Z177,Z3800,Z177,Z177⟩,⟨Z1111,Z5211,Z1111,Z1111⟩,⟨(R u43 Z1789 43),(R Z6088 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,(R Z7522 u94 94),Z2663,Z2663⟩⟩,⟨⟨Z459,Z4224,Z459,Z459⟩,⟨(R u8 Z1209 8),Z5318,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2048,(R Z6809 u94 94),Z2048,Z2048⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7664,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z776,Z4628,Z776,Z776⟩,⟨Z1418,Z5472,Z1418,Z1418⟩,⟨(R u43 Z2250 43),(R Z6959 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1001,Z4974,Z1001,Z1001⟩,⟨Z1585,Z5731,Z1585,Z1585⟩,⟨(R u49 Z2491 49),(R Z7128 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,Z5012,Z1031,Z1031⟩,⟨Z1612,Z5771,Z1612,Z1612⟩,⟨(R u113 Z2520 113),Z7405,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3861,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1152,Z5248,Z1152,Z1152⟩,⟨Z1884,(R Z6717 u70 70),Z1884,Z1884⟩,⟨Z2754,Z7571,Z2754,Z2754⟩⟩,⟨⟨(R u107 Z551 107),Z4338,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1279 u26 26),Z5364,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u120 Z2092 120),Z6846,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R Z2972 u26 26),Z7750,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z899,Z4921,Z899,Z899⟩,⟨(R u90 Z1451 90),Z5540,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2314 109),(R (R Z6992 u70 70) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1071,Z5031,Z1071,Z1071⟩,⟨(R u16 Z1628 16),Z5825,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2552 113),(R Z7444 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3886,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1168,Z5275,Z1168,Z1168⟩,⟨Z1949,Z6742,Z1949,Z1949⟩,⟨Z2807,(R Z7599 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R Z614 u80 80),Z4496,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u90 Z1353 90),Z5409,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2203,Z6878,Z2203,Z2203⟩,⟨(R u107 Z3037 107),(R Z7787 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z958,Z4940,Z958,Z958⟩,⟨Z1507,Z5578,Z1507,Z1507⟩,⟨(R u45 Z2331 45),(R Z7013 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1099,Z5193,Z1099,Z1099⟩,⟨Z1731,Z5991,Z1731,Z1731⟩,⟨Z2626,Z7483,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z366 8),Z4104,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1190,Z5298,Z1190,Z1190⟩,⟨(R Z1995 u70 70),Z6791,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7647,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4570,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1388,Z5455,Z1388,Z1388⟩,⟨(R u107 Z2238 107),(R Z6938 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3089 128)⟩,⟨⟨Z989,Z4960,Z989,Z989⟩,⟨Z1573,Z5686,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7086 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3418⟩⟩,⟨⟨⟨Z187,Z3814,Z187,Z187⟩,⟨Z1115,Z5215,Z1115,Z1115⟩,⟨(R u107 Z1827 107),(R Z6314 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2672 120),(R Z7531 u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u78 Z486 78),Z4236,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1223 u56 56),Z5322,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u8 Z2053 8),Z6819,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u120 Z2889 120),Z7671,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4648,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1422,Z5485,Z1422,Z1422⟩,⟨(R u107 Z2270 107),(R Z6964 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1005,Z4991,Z1005,Z1005⟩,⟨Z1589,Z5746,Z1589,Z1589⟩,⟨(R u49 Z2499 49),(R Z7141 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,Z5016,Z1038,Z1038⟩,⟨Z1616,Z5780,Z1616,Z1616⟩,⟨(R u49 Z2524 49),Z7411,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3873,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1156,Z5257,Z1156,Z1156⟩,⟨Z1888,(R (R Z6722 u70 70) u94 94),Z1888,Z1888⟩,⟨Z2759,Z7575,Z2759,Z2759⟩⟩,⟨⟨(R u107 Z558 107),Z4388,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1286 90),Z5373,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6852 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2987 90),Z7764,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z908 u26 26),Z4926,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u90 Z1455 90),Z5546,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2319 109),(R Z6996 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1078,Z5037,Z1078,Z1078⟩,⟨(R u16 Z1637 16),Z5831,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2556 113),(R Z7454 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4064,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1177,Z5280,Z1177,Z1177⟩,⟨Z1962,Z6758,Z1962,Z1962⟩,⟨(R u120 Z2815 120),(R Z7603 u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4520,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5419,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2212 43),(R Z6891 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3045 107),Z7797,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z967,Z4946,Z967,Z967⟩,⟨(R Z1514 u94 94),Z5653,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2337 45),(R Z7022 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1103,Z5198,Z1103,Z1103⟩,⟨Z1756,(R Z6042 u70 70),Z1756,Z1756⟩,⟨(R Z2649 u56 56),Z7497,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4120,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1194,Z5304,Z1194,Z1194⟩,⟨Z2018,Z6798,Z2018,Z2018⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z7654 u94 94),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z724,Z4588,Z724,Z724⟩,⟨Z1400,Z5463,Z1400,Z1400⟩,⟨Z2242,(R Z6943 u70 70),Z2242,Z2242⟩,Z3098⟩,⟨⟨Z993,Z4965,Z993,Z993⟩,⟨Z1577,Z5699,Z1577,Z1577⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7098 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3493⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3821,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1128,Z5220,Z1128,Z1128⟩,⟨Z1849,Z6336,Z1849,Z1849⟩,⟨(R u49 Z2682 49),(R Z7535 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z498 78),Z4252,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1232,Z5328,Z1232,Z1232⟩,⟨Z2060,Z6823,Z2060,Z2060⟩,⟨(R u113 Z2921 113),Z7682,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4667,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1432,Z5501,Z1432,Z1432⟩,⟨(R u107 Z2274 107),(R Z6968 u70 70),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3178⟩,⟨⟨Z1009,Z4997,Z1009,Z1009⟩,⟨Z1593,Z5755,Z1593,Z1593⟩,⟨(R u113 Z2507 113),(R Z7218 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z5021,Z1042,Z1042⟩,⟨Z1620,Z5790,Z1620,Z1620⟩,⟨(R u49 Z2528 49),Z7418,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z340,Z3877,Z340,Z340⟩,⟨Z1160,Z5266,Z1160,Z1160⟩,⟨(R u109 Z1918 109),(R Z6726 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2771 120),Z7590,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u16 Z571 16),Z4404,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u90 Z1336 90),Z5379,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2175,Z6859,Z2175,Z2175⟩,⟨Z2993,(R Z7774 u94 94),Z2993,Z2993⟩⟩,⟨⟨(R u90 Z924 90),Z4930,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1467,Z5557,Z1467,Z1467⟩,⟨(R u109 Z2323 109),(R (R Z7001 u70 70) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1090,Z5045,Z1090,Z1090⟩,⟨(R u128 Z1658 128),Z5854,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2576 49),(R Z7458 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4078,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1181,Z5287,Z1181,Z1181⟩,⟨Z1967,Z6782,Z1967,Z1967⟩,⟨(R u120 Z2819 120),Z7619,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4536,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1362,Z5443,Z1362,Z1362⟩,⟨(R u43 Z2225 43),(R Z6897 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3073 u64 64),Z7813,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z971,Z4951,Z971,Z971⟩,⟨Z1521,Z5665,Z1521,Z1521⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7032 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3774,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1107,Z5205,Z1107,Z1107⟩,⟨Z1780,(R Z6056 u70 70),Z1780,Z1780⟩,⟨(R u120 Z2659 120),Z7504,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4206,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1199,Z5313,Z1199,Z1199⟩,⟨Z2043,Z6803,Z2043,Z2043⟩,⟨(R u120 Z2878 120),(R Z7658 u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4604,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1410,Z5467,Z1410,Z1410⟩,⟨(R u43 Z2246 43),(R Z6951 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3115 45)⟩,⟨⟨Z997,Z4970,Z997,Z997⟩,⟨Z1581,Z5712,Z1581,Z1581⟩,⟨(R Z2456 u64 64),(R Z7109 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3842,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1144 u70 70),Z5225,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1859,(R Z6416 u94 94),Z1859,Z1859⟩,⟨(R u113 Z2718 113),Z7552,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z503 78),Z4296,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u120 Z1240 120),Z5339,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2076,Z6829,Z2076,Z2076⟩,⟨(R u113 Z2937 113),(R Z7734 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4684,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u90 Z1441 90),Z5527,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2278 107),(R Z6974 u70 70),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1021,Z5002,Z1021,Z1021⟩,⟨Z1602,Z5760,Z1602,Z1602⟩,⟨(R u113 Z2511 113),(R Z7257 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24899 ok24899)
