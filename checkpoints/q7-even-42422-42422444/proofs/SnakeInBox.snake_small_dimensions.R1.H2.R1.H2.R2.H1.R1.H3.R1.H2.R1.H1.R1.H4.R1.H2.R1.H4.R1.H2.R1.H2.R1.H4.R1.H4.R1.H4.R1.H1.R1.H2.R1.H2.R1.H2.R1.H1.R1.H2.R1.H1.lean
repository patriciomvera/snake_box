import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s15872 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8191327237512327004198) (lf 155653) (lf 155653)) (lf 125908377247941) (lf 893029) (lf 131956697071716)) (node (lf 14161240211) (lf 114362968260748) (lf 69826438225983) (lf 9150639028225121796196)) (node (lf 14966579355) (lf 8120901717) (lf 3490145) (lf 7674755336560062316552)) (node (lf 3154468903) (lf 15772442787) (lf 8265096191712208519192) (lf 7674737328758622568468))) (node (node (node (lf 11074084997) (lf 8191291228506517274698) (lf 11074084997) (lf 11074084997)) (lf 5436399685) (lf 1144046262788374702) (lf 8634031101774372962380)) (node (lf 87421443301523) (lf 14966989007) (lf 3260681) (lf 7674476113383164837896)) (node (lf 1351717) (lf 1794139) (lf 3342703) (lf 7453151215494289850380)) (node (lf 1974441) (lf 7449944135) (lf 136350717116456) (lf 738675003700281370))) (node (node (lf 112159850864772) (lf 7047159889) (lf 974947) (lf 125358553464916)) (node (lf 2214797321) (lf 132506252353741) (lf 3162407) (lf 8559982879317617229832)) (node (lf 95668787273890) (lf 123710025195679) (lf 3219847) (lf 738667307118886924)) (node (lf 135252212596886) (lf 66528037642341) (lf 123157516910646) (lf 1044926379994693664))) (node (node (lf 1187981) (lf 129207314768067) (lf 991351) (lf 128658162139236)) (node (lf 14631002258) (lf 981901281160872082) (lf 3408201) (lf 8191102041038283653128)) (node (lf 15637749927) (lf 1585320401457315872) (lf 100065759117336) (lf 6125012668180596998164)) (node (lf 13624713411) (lf 13355938164705535279146) (lf 136353669906516) (lf 1044925280483262500)))) (node (node (node (node (lf 1204357) (lf 1044949469739221054) (lf 1204357) (lf 1204357)) (lf 1026937276964839618) (lf 69826572574827) (lf 136355146301546)) (node (lf 117108257235091) (lf 5436465227) (lf 140204310388959) (lf 9372063007504822370404)) (node (lf 10625756950164884619280) (lf 6510288921) (lf 3424613) (lf 8191327221019652587528)) (node (lf 7449468967) (lf 107598678076773038304280644) (lf 125354526933016) (lf 8191093041535610290198))) (node (node (node (lf 13221601413) (lf 8560289168072744091736) (lf 13221601413) (lf 13221601413)) (lf 5973352519) (lf 1974385) (lf 131955086458956)) (node (lf 100065759912082) (lf 16040714443) (lf 3260687) (lf 7231790284410349322248)) (node (lf 125905424130211) (lf 1558295504352788506) (lf 3482023) (lf 8559955859918876213260)) (node (lf 1466419) (lf 13208400242012188328006) (lf 112161460944936) (lf 891797393312579610))) (node (node (lf 1302673) (lf 12101532535097922191368) (lf 2023651) (lf 139652204838996)) (node (lf 119307280490633) (lf 1008921229322190992) (lf 3457325) (lf 999873890375434248)) (node (lf 1384489) (lf 140202699612319) (lf 3441021) (lf 891789696731185164)) (node (lf 8120623129) (lf 132506789388457) (lf 116561923440716) (lf 936856480001851424))) (node (node (lf 1712273) (lf 1053962173263995074) (lf 974903) (lf 131957099724906)) (node (lf 1812111373) (lf 12544308436063486509076) (lf 3342673) (lf 891787497708175368)) (node (lf 15637749897) (lf 15101313240) (lf 119856968712216) (lf 7674539170375017906196)) (node (lf 14161600707) (lf 130857656139978) (lf 1867876) (lf 8560181053094384680996)))) (node (node (node (node (lf 1597587) (lf 7969930296323065118788) (lf 1597587) (lf 1597587)) (lf 8412670172895966150788) (lf 140203907735787) (lf 8265060179407863906358)) (node (lf 116558434312338) (lf 5302214727) (lf 17114710238) (lf 9372063014101892137072)) (node (lf 11476967587) (lf 123709622493337) (lf 3359079) (lf 5682263784414951669772)) (node (lf 1958063) (lf 128108474425509) (lf 8855446045267516456984) (lf 1044917583901868054))) (node (node (lf 1122313) (lf 5973270537) (lf 1657386792662138960) (lf 9150593979034708475980)) (node (lf 1677910037) (lf 1712209) (lf 3211543) (lf 7231799291609604079624)) (node (lf 125355399856260) (lf 122060489244874) (lf 3252619) (lf 7674521151578461880332)) (node (lf 100067571941522) (lf 8121032805) (lf 131952670539816) (lf 8191093043734633545754))) (node (node (lf 1695903) (lf 12175256455500821782594) (lf 1859763) (lf 8855491114249139077204)) (node (lf 118757524684936) (lf 1080987069898653840) (lf 3277113) (lf 7305649318299359805448)) (node (lf 7046766631) (lf 9371954918371161129118) (lf 3359103) (lf 7305793435686459179020)) (node (lf 4228210715) (lf 131957033566376) (lf 128656551526476) (lf 1044943972181000224))) (node (node (lf 10134659219) (lf 44535388921869) (lf 139654621749430) (lf 139654620758136)) (node (lf 2214846487) (lf 119311307415701) (lf 3490133) (lf 7453367386077380771848)) (node (lf 11678343330) (lf 1859683) (lf 139648178307096) (lf 747678904554356756)) (node (lf 1613893) (lf 7584194667) (lf 2080894) (lf 8781650068370359042084)))) (node (node (node (node (lf 2483101701) (lf 8560226107782356140102) (lf 2483101701) (lf 2483101701)) (lf 13826056386) (lf 140203907735727) (lf 125356540198966)) (node (lf 10256632915856673923090) (lf 7449731143) (lf 3482023) (lf 630578716770140168)) (node (lf 12013854883) (lf 123159866671256) (lf 3391851) (lf 6272559594774731063308)) (node (lf 1433769) (lf 127558718603428) (lf 1376296) (lf 7674737329858134196246))) (node (node (lf 92368641532036) (lf 5436383241) (lf 16175194321) (lf 8855491109851092566092)) (node (lf 18143619751945) (lf 7584096337) (lf 3490077) (lf 693629111553441800)) (node (lf 10846928735012546469922) (lf 1826911) (lf 3449251) (lf 7231817308207136849932)) (node (lf 3691307031) (lf 925801) (lf 9371972902526925963304) (lf 7674737332057157451802))) (node (node (lf 2214731785) (lf 120410282221763) (lf 958565) (lf 131956025983066)) (node (lf 120407194820755) (lf 14295916739) (lf 3522875) (lf 747672309095251976)) (node (lf 7046766601) (lf 53332690018385) (lf 3473791) (lf 8560181039900245147660)) (node (lf 8523341879) (lf 1925227) (lf 123159530176596) (lf 8560036937906308562980))) (node (node (lf 10403111059) (lf 12249124497688531337228) (lf 16712122600) (lf 8634103170363527299168)) (node (lf 4228112407) (lf 118761551593620) (lf 3490139) (lf 7453376393276635529224)) (node (lf 164933992267812) (lf 15772459235) (lf 8265060162915189489688) (lf 936830091722489876)) (node (lf 6778691653) (lf 7584194661) (lf 125359358771296) (lf 7674728331454972461094))))) (node (node (node (node (node (lf 286725) (lf 8560289140584953397286) (lf 286725) (lf 286725)) (lf 117111747289221) (lf 893005) (lf 136354743648356)) (node (lf 5704425491) (lf 112713499443340) (lf 1720444884563640414) (lf 9371999957110039068772)) (node (lf 14966579351) (lf 5973385241) (lf 3514795) (lf 7969930263337716285448)) (node (lf 4228243499) (lf 1053967672365564066) (lf 8634031073187070640152) (lf 8560181044298291658772))) (node (node (node (lf 13221568645) (lf 8781695125257353756746) (lf 13221568645) (lf 13221568645)) (lf 5973270597) (lf 1080995317913600174) (lf 8855392030659290234956)) (node (lf 100615582834835) (lf 16040730831) (lf 3293449) (lf 5534689829625983565832)) (node (lf 6778298403) (lf 1558297154224275530) (lf 3375473) (lf 7674512144379207122956)) (node (lf 16174620817) (lf 7449944103) (lf 139649252048936) (lf 747682203089240090))) (node (node (lf 13691388045) (lf 5973352457) (lf 974931) (lf 128657088397396)) (node (lf 5972959257) (lf 123709085556881) (lf 3227943) (lf 882780298318970888)) (node (lf 100066833784994) (lf 140202833862863) (lf 3375485) (lf 747674506507845644)) (node (lf 135252212498582) (lf 7584161893) (lf 125356540198966) (lf 999892582073188384))) (node (node (lf 14026940557) (lf 981897982156300482) (lf 8121147447) (lf 131956697071716)) (node (lf 119857371898002) (lf 1744981) (lf 3195211) (lf 8560036922513145774088)) (node (lf 11342749833) (lf 1585320401054597152) (lf 112160387203096) (lf 693635710636474388)) (node (lf 14161584323) (lf 131407411962059) (lf 139652204838996) (lf 7305793448880598712356)))) (node (node (node (node (lf 1335429) (lf 7674737355146901635140) (lf 1335429) (lf 1335429)) (lf 954875284410613892) (lf 8523751535) (lf 136355548954736)) (node (lf 117108257235077) (lf 5436465223) (lf 140204243271902) (lf 9150666053121420951658)) (node (lf 2617548835) (lf 66526963769369) (lf 3457381) (lf 8560262102494514708488)) (node (lf 7449600047) (lf 107598678076773038304280612) (lf 131951596797976) (lf 7969741119849947774998))) (node (node (node (lf 11074183301) (lf 8781695136252470034526) (lf 11074183301) (lf 11074183301)) (lf 7047094343) (lf 13577312605488510992464) (lf 136353133035596)) (node (lf 100066162573463) (lf 14966972615) (lf 3326223) (lf 7305577260705321746440)) (node (lf 125905424130181) (lf 122610245066955) (lf 3506545) (lf 8781316788803793485836)) (node (lf 450611) (lf 13208400242012188327974) (lf 8412634124301227360296) (lf 936833390257373210))) (node (node (lf 1433745) (lf 12101532535098593280008) (lf 2023635) (lf 9371954912317672259668)) (node (lf 84122707067016) (lf 1080978823360118928) (lf 3522861) (lf 1044909887320227848)) (node (lf 2751782949) (lf 1144037465621479630) (lf 3473789) (lf 936825693675978764)) (node (lf 8120508441) (lf 136904835899561) (lf 1671244) (lf 1044942872669356064))) (node (node (lf 1204243) (lf 1053962173398212802) (lf 17114800375) (lf 136355146301546)) (node (lf 2214764557) (lf 119311307530437) (lf 3391829) (lf 999873890375680008)) (node (lf 1044928033423917192) (lf 15101313232) (lf 125354526933016) (lf 7969687075554907602964)) (node (lf 15235342531) (lf 130857656139946) (lf 1917034) (lf 8191291207615796346916)))) (node (node (node (node (lf 1597603) (lf 8560226106682844512324) (lf 1597603) (lf 1597603)) (lf 1026937276964839556) (lf 132507192090831) (lf 8855355989767643299894)) (node (lf 954846693886673028) (lf 6375989323) (lf 140204243271902) (lf 1044949470611832912)) (node (lf 12013838499) (lf 136903762026649) (lf 3424615) (lf 666609712812425228)) (node (lf 11745452199) (lf 125909316706469) (lf 100066832859176) (lf 7305793441184017317910))) (node (node (lf 2751668233) (lf 7047012361) (lf 1657386792527921232) (lf 9371954907919625748556)) (node (lf 18143619768329) (lf 6510223437) (lf 3227927) (lf 7305586267904576503816)) (node (lf 125355601207428) (lf 122060489244826) (lf 3375481) (lf 6051225687487578062860)) (node (lf 1499191) (lf 860261) (lf 139649252048936) (lf 7305793443383040573466))) (node (node (lf 1695919) (lf 113813212455107) (lf 1728691) (lf 9371999948313946046548)) (node (lf 118757524668552) (lf 1728595) (lf 3309881) (lf 7674584199774221926408)) (node (lf 57727112241161) (lf 1144037465621381278) (lf 3383707) (lf 7674728317161321299980)) (node (lf 172627486720042) (lf 136355080077480) (lf 136353133035596) (lf 999913472794427424))) (node (node (lf 10403094675) (lf 42336231399437) (lf 2039929) (lf 8412724223781565628506)) (node (lf 4228128799) (lf 118761551708356) (lf 3359067) (lf 7674728314962298044424)) (node (lf 128654538793122) (lf 827491) (lf 7527091320773662916632) (lf 81368021467156)) (node (lf 55531042021443) (lf 7315742821) (lf 123159932829786) (lf 972868784883220518)))) (node (node (node (node (lf 4630814725) (lf 8191327255104513048646) (lf 4630814725) (lf 4630814725)) (lf 1630402) (lf 140203773485263) (lf 131953610063926)) (node (lf 1252017190694215698) (lf 7449862223) (lf 3514795) (lf 7231754255613330292744)) (node (lf 15235080355) (lf 1117015867454554264) (lf 3441003) (lf 666609714825691148)) (node (lf 16174669993) (lf 1044961022799544484) (lf 123156577386536) (lf 8560181045397803286550))) (node (node (lf 92369178460297) (lf 7047159877) (lf 16175145169) (lf 9150666036628746534988)) (node (lf 2214797333) (lf 101553901350691461298487312) (lf 3178785) (lf 7305604282303086018568)) (node (lf 100616656707747) (lf 69825498701915) (lf 3473785) (lf 7305604284502109274124)) (node (lf 34638307581975) (lf 7584161833) (lf 112162400469046) (lf 8560181047596826542106))) (node (node (lf 5435957257) (lf 129206375243971) (lf 958549) (lf 136354072559706)) (node (lf 10604470418) (lf 14295916691) (lf 3244351) (lf 7231871349203642138632)) (node (lf 11342766245) (lf 53332690018337) (lf 3506559) (lf 8560226075896518934540)) (node (lf 11732696719070564040734) (lf 61030076604459) (lf 125358553464916) (lf 7453250307880231714852))) (node (node (lf 12013723795) (lf 114912724082885) (lf 16712122584) (lf 9371972933313251541088)) (node (lf 6375596055) (lf 1777753) (lf 3318163) (lf 7674737322161552801800)) (node (lf 164933992267788) (lf 15369789635) (lf 8412634115505134338072) (lf 972858889278324756)) (node (lf 117111747289283) (lf 7584194637) (lf 131956428636256) (lf 7674737338654227218470))))) (node (node (node (node (node (lf 286739) (lf 936857579513495614) (lf 286739) (lf 286739)) (lf 125907840311429) (lf 1957999) (lf 139653278580836)) (node (lf 5704458261) (lf 114362968211596) (lf 1720444884563640382) (lf 9150666049822886068324)) (node (lf 122056462254230) (lf 66526426865689) (lf 3375461) (lf 8191291192222633558024)) (node (lf 7449468971) (lf 1876069) (lf 119856968712216) (lf 8560226080294565445652))) (node (node (node (lf 10000375941) (lf 8560262142076933308496) (lf 10000375941) (lf 10000375941)) (lf 7047012421) (lf 1144046262788145326) (lf 9371900864724097204300)) (node (lf 100615985504407) (lf 13893198023) (lf 3162383) (lf 5682263782215928414216)) (node (lf 6778331173) (lf 1558297154224275482) (lf 3408241) (lf 7969660049559096819724)) (node (lf 1974417) (lf 7047012391) (lf 7822239234749645635624) (lf 84666556350490))) (node (node (lf 13691363460) (lf 7047094281) (lf 811091) (lf 131955623329876)) (node (lf 119307280507029) (lf 132506252353681) (lf 3260711) (lf 891787497707929608)) (node (lf 100067236446375) (lf 140202833862815) (lf 3391869) (lf 76969974956044)) (node (lf 3691323417) (lf 8121032805) (lf 131953610063926) (lf 122052099424288))) (node (node (lf 1187977) (lf 1053955576194228418) (lf 1040503) (lf 136354743648356)) (node (lf 2214813717) (lf 12544308436063486623812) (lf 3375437) (lf 8191120055436793167880)) (node (lf 15637749925) (lf 123710025179345) (lf 116558433779736) (lf 7231817312605183361044)) (node (lf 15235326147) (lf 131407411962027) (lf 1785946) (lf 7674728330355460833316)))) (node (node (node (node (lf 1597573) (lf 7969885260326791331908) (lf 1597573) (lf 1597573)) (lf 1026932878448541828) (lf 8523735147) (lf 139654083887216)) (node (lf 83572884127876) (lf 6376005711) (lf 17114775790) (lf 9372026982006338224234)) (node (lf 2886000675) (lf 8120901657) (lf 3506533) (lf 8560289124092278980616)) (node (lf 1433771) (lf 107598678076773038304034852) (lf 136349643374616) (lf 8560036930209727168534))) (node (node (lf 13221666949) (lf 5436399625) (lf 1657386792662171752) (lf 8855419052257054507084)) (node (lf 100066162565266) (lf 16040714439) (lf 3195157) (lf 7674512142180183867400)) (node (lf 92370051022980) (lf 122610245066907) (lf 3359091) (lf 7231799293808627335180)) (node (lf 12282388643) (lf 1908841) (lf 116559507521576) (lf 972862187813208090))) (node (node (lf 1695889) (lf 1663051) (lf 2023603) (lf 8855464092651374805076)) (node (lf 118757524684948) (lf 8855446076609906966672) (lf 3178809) (lf 6125057697579801018376)) (node (lf 22542605918217) (lf 1008928926708908190) (lf 3506557) (lf 972854491231813644)) (node (lf 171527438139416) (lf 136905372803241) (lf 123158993305676) (lf 936857579513495584))) (node (node (lf 1543675923) (lf 1679437) (lf 16712130743) (lf 136355548954736)) (node (lf 156132798840852) (lf 119311307530389) (lf 3424597) (lf 1044909887320473608)) (node (lf 1400875) (lf 123709958062288) (lf 131951596797976) (lf 8781343814799604269076)) (node (lf 14161633475) (lf 130857655943338) (lf 1966192) (lf 8191327236412815376420)))) (node (node (node (node (lf 106663500726404) (lf 8560262135479863541828) (lf 106663500726404) (lf 106663500726404)) (lf 1630279) (lf 132507192090799) (lf 116560447045686)) (node (lf 116558232961156) (lf 7449731147) (lf 3195139) (lf 5460866824533992112136)) (node (lf 15235063971) (lf 136904298930329) (lf 3457383) (lf 6051198665889813790732)) (node (lf 16040452267) (lf 128108474179749) (lf 112161460944936) (lf 7453367393773962166294))) (node (node (lf 9740061028098951421956) (lf 5973352517) (lf 132507192074449) (lf 8855464088253328293964)) (node (lf 2214797335) (lf 7583965261) (lf 3277079) (lf 7674521149379438624776)) (node (lf 1368103) (lf 122060489179290) (lf 3408249) (lf 6125012663782550487052)) (node (lf 4228309031) (lf 7047258153) (lf 8412697174696010661928) (lf 7674728324857902694426))) (node (node (lf 113261375897744) (lf 120410416455883) (lf 135255098540210) (lf 9372026969911710318676)) (node (lf 1269787) (lf 6107603027) (lf 3359035) (lf 8191093033839028895752)) (node (lf 2751766537) (lf 1144036915530023070) (lf 3408255) (lf 8560172032700990390284)) (node (lf 172627486720026) (lf 136355549880488) (lf 1736788) (lf 1044949469739221024))) (node (node (lf 12013707411) (lf 44535388872717) (lf 13872496543863466164312) (lf 8855464095949909688410)) (node (lf 6375612447) (lf 118761551708308) (lf 3391835) (lf 7969876220142187741192)) (node (lf 15704899755) (lf 7181475939) (lf 8264961083723387158552) (lf 882786895388737556)) (node (lf 5704884293) (lf 7315742797) (lf 125358956118106) (lf 1044926379994890278)))) (node (node (node (node (lf 9463472261) (lf 8560262136579375169606) (lf 9463472261) (lf 9463472261)) (lf 1687751) (lf 140203773485231) (lf 9371954895824997842998)) (node (lf 1252030385236410391) (lf 14027448523) (lf 3178761) (lf 7305541231908302716936)) (node (lf 12013887651) (lf 136354006204568) (lf 3457387) (lf 7231790286609372577804)) (node (lf 1974447) (lf 125909249589412) (lf 125355600674856) (lf 7674755344256643710998))) (node (node (lf 630797) (lf 5973254153) (lf 132507124957392) (lf 119860995244116)) (node (lf 1677893641) (lf 123709085573325) (lf 3244321) (lf 7674539163777948139528)) (node (lf 100617059377319) (lf 123710025195727) (lf 3506553) (lf 7674539165976971395084)) (node (lf 100617260679318) (lf 991337) (lf 116560447045686) (lf 8560226083593100328986))) (node (node (lf 5436088337) (lf 129207314784459) (lf 2023543) (lf 125359358771296)) (node (lf 119857371898002) (lf 14698569923) (lf 3350935) (lf 7305658325498614562824)) (node (lf 128104447402149) (lf 53332689952801) (lf 92369177608216) (lf 675621310113693716)) (node (lf 5033746499) (lf 13355938164705535475786) (lf 128657088397396) (lf 8191120070829955956772))) (node (node (lf 14161207443) (lf 112713566560397) (lf 16712007896) (lf 9150666047623862812768)) (node (lf 6375858207) (lf 6510288981) (lf 3408225) (lf 7969885227341442498568)) (node (lf 164933992218636) (lf 15369789603) (lf 8855355973274968883224) (lf 8560036929110215540756)) (node (lf 125907840311491) (lf 925805) (lf 136354475212896) (lf 8560181054193896308774))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1044943972181000254) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 125908377182341) (lf 7584211051) (lf 131957099724906)) (node (lf 10182981044251920580612) (lf 1695823) (lf 1720444884563509310) (lf 9372026978707803340900)) (node (lf 6509830169) (lf 8120967257) (lf 3391845) (lf 8560226073697495678984)) (node (lf 4228243495) (lf 55531981545509) (lf 123155503644696) (lf 8781695095570539806740))) (node (node (node (lf 11074117765) (lf 8560289163674697580624) (lf 11074117765) (lf 11074117765)) (lf 4765294601) (lf 1144045712696787118) (lf 125358016593996)) (node (lf 86871620378770) (lf 14966972619) (lf 3244303) (lf 666607513789169672)) (node (lf 6778298373) (lf 1558297154224209946) (lf 3457393) (lf 8191020978444014092300)) (node (lf 131953073651856) (lf 7449665575) (lf 7822338313941447966760) (lf 882790193923620890))) (node (node (lf 1216014783430770704) (lf 7047159817) (lf 13651122103079349665842) (lf 136353669906516)) (node (lf 119307280507017) (lf 1080987069898670284) (lf 3309863) (lf 936823494652723208)) (node (lf 100067236438178) (lf 140202699612367) (lf 3416479) (lf 882782497342226444)) (node (lf 8120623145) (lf 136905372803301) (lf 139650191573046) (lf 891820483057057824))) (node (node (lf 14026940553) (lf 1053962173398221003) (lf 8523800631) (lf 139653278580836)) (node (lf 2214813709) (lf 12544308436063486623764) (lf 3457357) (lf 8560054936911655288840)) (node (lf 128104447385737) (lf 123709958062288) (lf 1245208) (lf 7305604288900155785236)) (node (lf 13624729795) (lf 131407411765419) (lf 1835104) (lf 7674737337554715590692)))) (node (node (node (node (lf 1335443) (lf 8560181070686570725444) (lf 1335443) (lf 1335443)) (lf 1026937276495052932) (lf 110621361578709332567638062) (lf 139654620758136)) (node (lf 954846693886673028) (lf 7449747535) (lf 17114775774) (lf 9372063010803357253738)) (node (lf 11208532131) (lf 136904298930389) (lf 3539301) (lf 5534689831825006821388)) (node (lf 1433767) (lf 128108474425541) (lf 139648178307096) (lf 972859988790198294))) (node (node (lf 13221798021) (lf 7047159879) (lf 1657386792662171728) (lf 8412724216084984234060)) (node (lf 1253401) (lf 16040845519) (lf 3162391) (lf 675614713043927048)) (node (lf 125355601207458) (lf 122610245001371) (lf 3506547) (lf 7453160222693544607756)) (node (lf 12282388627) (lf 7584161893) (lf 8412670153098246389800) (lf 999883785980084250))) (node (node (lf 1433759) (lf 58829979623499) (lf 1859795) (lf 9371972926716181774420)) (node (lf 972861642219094152) (lf 1080987069898670224) (lf 3211577) (lf 7231862342004387381256)) (node (lf 2751782921) (lf 1144037465621479582) (lf 3539325) (lf 8560036924712169029644)) (node (lf 1405189058061467672) (lf 136355549880548) (lf 125358016593996) (lf 999907975236206624))) (node (node (lf 1812127763) (lf 44535388921925) (lf 17114783927) (lf 139654083887216)) (node (lf 1302559) (lf 117112149942421) (lf 3473749) (lf 7305793433487435923464)) (node (lf 876587) (lf 15101264080) (lf 136349643374616) (lf 738671705165398036)) (node (lf 15235375299) (lf 129207784521898) (lf 2031736) (lf 8560289139485441769508)))) (node (node (node (node (lf 1409359877) (lf 7969930297422576746566) (lf 1409359877) (lf 1409359877)) (lf 13826056386) (lf 140203907735759) (lf 123157516910646)) (node (lf 116558434312324) (lf 6375989319) (lf 3350935) (lf 5682227753418909384712)) (node (lf 11476983971) (lf 136354476007636) (lf 3359083) (lf 6124985642184786214924)) (node (lf 16040452263) (lf 127558718603460) (lf 116559507521576) (lf 7674728322658879438870))) (node (node (lf 83572548509828) (lf 7047094341) (lf 16175194345) (lf 9150611993433217990732)) (node (lf 1677910025) (lf 62128917192781) (lf 3293463) (lf 8559964864919107715080)) (node (lf 3691323431) (lf 120410617757850) (lf 3424633) (lf 693631312589963276)) (node (lf 4228309015) (lf 8121098345) (lf 8634103139577201721384) (lf 8560172040397571784730))) (node (node (lf 1187857) (lf 129206509478091) (lf 991349) (lf 125358956118106)) (node (lf 745499) (lf 14698586323) (lf 3473723) (lf 8560027915313891016712)) (node (lf 7046766629) (lf 1843297) (lf 3441023) (lf 7674737324360576057356)) (node (lf 172626681348122) (lf 1117024664621449384) (lf 119860995244116) (lf 8191102056431446442020))) (node (node (lf 14161191059) (lf 12249124497688531386380) (lf 136905775456473) (lf 9371972930014716657754)) (node (lf 2080595991) (lf 117112082825364) (lf 3473755) (lf 8560172030501967134728)) (node (lf 15704875170) (lf 876643) (lf 112160387203096) (lf 891794094777696276)) (node (lf 6778626117) (lf 893035) (lf 136354072559706) (lf 7305793449980110340134)))) (node (node (node (node (lf 10000343173) (lf 8781695123058330501190) (lf 10000343173) (lf 10000343173)) (lf 13826056386) (lf 1144046262788374734) (lf 8634103147273783115830)) (node (lf 1252030385236402194) (lf 14027448519) (lf 3227913) (lf 7453115184498247565320)) (node (lf 15235113123) (lf 136354476007576) (lf 3285391) (lf 7305577262904345001996)) (node (lf 1384593) (lf 127558718357668) (lf 131952670539816) (lf 8560226081394077073430))) (node (node (lf 9664831620) (lf 7046995977) (lf 974965) (lf 123159530176596)) (node (lf 5972893717) (lf 132506252353743) (lf 3277089) (lf 8191047997842755108872)) (node (lf 819750800968704162) (lf 140202833862875) (lf 3187075) (lf 7969687071156861091852)) (node (lf 135252212596902) (lf 860201) (lf 1490998) (lf 999889283538255904))) (node (node (lf 9731940489) (lf 129207314800843) (lf 8523817079) (lf 136354475212896)) (node (lf 14631026843) (lf 14698569875) (lf 3547567) (lf 7674593206973476683784)) (node (lf 11342766217) (lf 1585320401457315920) (lf 92369177608216) (lf 6051225691885624573972)) (node (lf 13356277955) (lf 13355938164705535475754) (lf 131955623329876) (lf 999889283538468900))) (node (node (lf 12013756563) (lf 114362968260804) (lf 25502318700) (lf 8855491123045232099428)) (node (lf 10671579287) (lf 66526963769429) (lf 3440993) (lf 8560181037701221892104)) (node (lf 1433647) (lf 15772442819) (lf 116558433779736) (lf 8781415872393642328084)) (node (lf 125908377182403) (lf 7315693645) (lf 139653010145376) (lf 8560226090190170095654))))))
set_option maxRecDepth 524288 in
private def p15872 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e9612787da8ee714bc24c842a83af0fdc0b781d707be135e28b84d68a4f149c29747458a5e142c1c4455191c60f7a242c55109091cde39b892b0ee603a43a247378e6e1e9224dc49b05cd1cf607580e50e79226647982e48ec7115c44c47378ec603ac39b492b81ca039c38d474d81d21d32494c193022e05022d7c18f021e056c0a045a78b5e07dc2d3485f87ee05bc42f4927823a047c22a4925821e05740a0492388ca1212490c2ad0439247e21d829f059524760c688629237126429d49198a0215221edc3db081d245e029804d122b05040058038922703fc03c80ac8ab7063c0af81a689f313e42ad84f70a2e10241ee844109051e2e0db878a92230dcc1c5490f89f6141246fc46d11bd025e03980da8123025c0048090921b0b5c179451b832a218a109c3890a06146a104c209001a084a485c52f12131264219490783c2082a482c2d705e9240e275850707121114172490185ae0bda47fc2d711fb080417b41e3889e0e641cb802f03c6082a47dc25d066d23e6100839c91ef0b041b748f585ce23ce278854891e30de41f448ef84ba0cc225cc4b90a9123b61be801491d70df41bd801491d30b5c19848e788320152472c44b091d238e28b852e91c301fc06d48df878e11e246ec3c911b70de41cc4899913211d246cc5370a35235e15082c500a92356004812c91a700a402048d184ce09ac0f08284919f007402048cd832210e41518422865b03fc03c80da81bb0cb406e48cb836e0262464c065004612ca463c0db01be020419848c5834e014c16548ab870222aa0f5c1eb03d21152461c53f0415130620b848a800b042c00284c102712306156821e917f018443f48bd80c200fa45dc41b091513161bc8396896b131425a809c9173064421b81a6916f019400e8038916b104c02a48b380e202b2010c021007122c629f820e90c3002401b485f8a96074a2a9c2ab069d153e155821c8a9b0de41f7454b89aa150a2a3c01304191516156834e8a830ab402a453f83ca078c22a45398aa2120a294c5490a020d7a290c071014d113601080368387018c01f41bd837a11340e1451f803e00da28ec3ad10c1144e121885e85d3116c17442e788b60b9a172c45b05c90e3622c838c871311641c4438b88b20e2a284c5390a25140e29c850889bf151c2a244a38a7e128a26cc4df09b1132e26f84ca8a03140c28044f98a0613e2278c50309e112e628184b88a2f14a428e45158a521452273c52909cd142e294850a8a23154c28b44fb8aa6144226ec4dd0a41134e27d84d289a3147c26844bf8a3e12fa003c541000d11fe2a7847e8a93153423f45458a8a11fa2a1c54308fd14be2a5847e892b152423f44478a5e111a003c495000d085e0f38216915f019c42548ad803a017c01b48ab86fe005210cc011043114c6208849089b703dc001c1b90005130e261853109b522a61518280909b008442648438046210a453c069053e0152440c06905420152259c169007106062598108821b060408644e38a82138a04dc18d00a9011e02388810135222e0308885831e0152263c2a106a912ae0dd8002894b12ac02344a3894a011a002c14d003200d2001c4a309f6131c09c800500062212251c4a3096e222a452c43b034d228e0c884269143040c053489f822204b225ec191087912ce25984bc913b0bec1b4489b803e2246032803889d301844484497892e13a244cc47f0a6a151c2a2449b893613c227ac54709e914de29c853689d7151c2754897827a06fa44ac1ab03b20752449c2a300a9223e02f888e907b14c4261449f8a62127a04fc0471102027a26ac55309a914b6223847f107a14b2243c551090d21ce22b88730aa311fc41e85509123009c01f488f803a00fa24bc047092e12aa253c4a7008d223603784a8911700d40008098909700844254889853a0152254c4a9008d12ce29884b2910312cc29884a6895312a425a8098895f14fc2574519806a011c440849c8983146426048878a7e1302442c099006a12bc28cc53f093912b62a084ac826715542a38518825f04bc0058132821b043409c488380f2038a440c53f094921fe012803e8a4f10b424cc4990a4d21f619c836a906b20d423a487b801a004c09648798046211243bc2b104fd046608c811b08a9126e24d853c90eb11841de847481db035c076487388be121a438c46d08f521be233848689db14e4276486d88d61232279c55309e521ae0d2819d00a921a600780110705219e100827e8a47097413f44ff890610ac2a885530a450b461af85370a7213fa163c2c7009a0b42432c0090022082a431c11102e12186430870304561bf2430c85f0e0e08bc37d485f848208a437f44b58a3e12d242ec459071a216e23f85090a72152208ac113022a115210bc2a5042d2166153826a90af11ac1a54855887a214e0c882af00a92146235847a909f0a84167484d80ca058c01c484b82ce00e2424c191084921060f08840908f0a7c1a7c1df04310d2e1a780510695211603380389087019c01b484184f60a74131483f853e085a41ec5530a8520ee0ca81749073045c0b843e187ea093c1f048378a6a141e2a38506899311fc26485290a9520d629988338aa61542418c31508f5037604080dc905f0b6416d80148c0f0fdc303482d822e064c0a34617860e185a23ac45708e918c615a82b90c61) (q (ReplayFast.packedGroup 6 0x1dc22a4a09835e06fa503c1030379281616f83329407102427f48d1832212323cbc8b910d90c0e32383030b19094e14088d104a621622c1c301061a160a2bfc301061a15fa321c3010c851e4e16a83248d631e5c358822d0f25280622582f285770a2415d41df83be086a32cc2d50cb10c96192854293fb0c741b449fb93f605f24dcc04d06a913de1d7840713f90b0e16182bd00a90f764dc85c2864f0f7427b832693ff07ec17b499b881227fa2d1c99b0b4527fe1e089fd8802116429349e9867227a233fc3f70cfd0cee19d858486eb0dd41ef49fb8996143a4fcc1250ab927de09b83aa93eb21b4157897e93e7004c17049f183d6087a4f7c397005e04b24f6c04d06a524ae02882c890ef014c0ca892a8a5714ac1af42cd80a20b322eec24d10ed04ce2e485d70bba093c099432589e60c92295c5010a5526be4d7833693d70a9c13249e9880a122a310c40307ee18822e8c3f70ba1279e16a832493cb002c009820a93c7110c44c470b87ee1c2a4f0c3fd0ec5277e1be81290739277618389db860217624ecc2a706a5275e4eb82fd060e191a4ebc63f0602197a4eac0a70379274e1bb840707bd2086127882093a317c419d85e48617179c18585668ba3100c2e849cf809a0d32002c187000926764ce8282939b0784132468d87ee1a3231cc3f70c71271e1fb89c690430acc41049cb88160edc21549c983de0e5a4e3c3fd0d151a361fe868c8c730ff42018638938b041c1b049c383c209a233fc3fd080219fa4e0c4610ec5195e19d86569147228c21e48378676197a120c83708e908ee17d876281c70144071422f848208ec117880a92970b5c179890503c2252a4dfc2d7005e26f601582f685a30b4449f49bb8802137a4dcc1c90ad526de16a8898936b16740e385c2936711b40df49b1914626a2476c39f0732081447649af889611e244cc45b113126b6160836a934b11b44d2419b8346066c02a49ab804e01124a7c1ed129d26a61e3843c934f035419949a5879a11e24d1c013001a07bc0f0839d072e0f2409649a184160e724cfc29d06d5261641b893e9207240c4c248f3853a0992152c8f305d1079e0f382a504c9264642d838a928f0dd41f98946926f09ec14e82f305b20b5c13548d9926e23644c8499d84d60a741424919820e2462049c011001a024a4cdc1cb0ae1266600780e2932f07bc135450d89e21432194c4f70651265623781be932707bc0f083968267175c09985dc93230edc4a0488381fe220a099c1330bc5263e1b983af07f21d12328c4650816120a099c5df0266176231ec40b0ca1144e19d863c848f091c28945c1838e17023d6c7ad01a126361e38398931724fc2f8498988ae116c2f049238816248a41ac3a51069261e26f89858a6a24fa4c1c3f10d0926060e3856092ff11ac24746818d160fe4340497d820602b226dc14f09b50ea623283a88007053c001451d8562147239dc2330e7504ce2048132923f01a448f496b831e25aa1a8c10106a124de1f889368ab701942ad44b380ca12ca06ec10101b920e60c9883892f7099c13282d703c20bda4bcc2af032a0152216c525085925de1da8125080224424bac18f028925ce1fc8388892f125c23a47ad815622cc069474d8216052c09c473f80560252385c3fd0ca11c0639f874d0f591476116895e848f091c28e4513848e1c1c289870a848f1c0412344b5896a04e2467c10b030e04e202fc05f119d25c616b833292df040404b483588be20d4241496d8182016401a496b82c205121a8c2a7065e0d42210c37f04b60fa220fc41f00a610824b4c449089e058408c818f0281259e014803e92b301944ac4965801a087a4b1c3ff0711258616a82e4923324641b1473f81d6039439f495f92be08e411f881892bf202c122880e92bb03e4255491b872e1f3e22782f68d871b0c36382210d891ea611086b48e7708ac39d4497923610c215dc49705750ea620583a88e0308c41168233104900160a6800484e71c0413986a08ebb1f1c11687c88e931f4c11687ce848f091c12182451039091e40b824710311cee11286f28d730dd41f9838a8d4f0dcc1c444ab830e12aa352c6a50f5203a43a446a581d6039439d469988be120a128c25d07d107760ee82508d2f1a5c353869501ce1a9234bc6970d3203a435c469781d6039434b46af88d611e21c6c40107191aa635582210d511a8e05a86a281631abc05886a6817b030405e80b70eb9256e236847892b305a401d4957801604fa001c0b70005255613e895383c2098a4a8c46f0919232e07c806d0162232a4a7c1ef08a92536005808c929700b4106494985520f8c0f78264928f14bc28b83dc89ef145c27b494591a20a020ebc0d703ad250e2b580850bb52506230847492730dd41c444f988de123a099c3f1067613e4222844307ba04cc24144f986760fc427c8938927f117c23a493d83f2240a28dc3790a9a146c1f4493b84ba0a0a483c399072e00bc48344e78a5e139c13c421387f210241ba821307b924e619d8322926f101c1bb83dc926b0c444824933870a0f42498c31308f524be21c82ce925b116c42fc1ab03b2217a1c6c12507191cc615a842a8a5b0dcc22c852c8e5b24b4398826f0e5924b613882730f2d0d8648c8360888f111c27882e492570d3424848e3880a12323edc76f01ce1c52173c2d505cd) (ReplayFast.packedGroup 6 0x7420984bd1516040c036805480df153c00d805f045a1bb40db843d0826153c00d805f045a1b2c078805d051611e423680b510d60404360806f0952060c0c386e7105a1b8a02fc707087a11f400e8413151611e4225805f009201b64dc86a306a5017e3ea80c100b22154081810110121e7c3de806d036e01bc04c835711a623ec1a5401d8a9e006c00e873b0082204c1138706808308b411086f6803b153c00d847d1516019400e803710aa0aec08085230082017a00ec065003a2154080805f80be01b411087550f96039c3db406d8f7a1f54073875a80bf089411587c90f6a039c3a9401b887a104c25e8a8b00be206400d82470dfe257c02d806d015e0c54189894706a61ff408181010f36201c3dd818709b501b602f843d082612f400d82470dfe257c3e88a8b00da01540d18153128e1ff4060814f0abd054e187835280db017c00d86ff12be012408087bb0fa2039c4b387588037017c40c843d08262a2c032801b034200ea00dc84d11b6006c407847d05760c541a981010d89006e05787e9046a006c40e80c701921e6c23c878308da201c03681b703f2170a02fc43d082612f4545815300ca0154080869d0d561b14291805f09551b1642688db08f211f4225831311f6082235dc237102d1aae15d847c8d3b019401b8023115a12ae34e84ab0f9a08dc3e3469d8f7208dc3d944ab895608dc07387568957039c3a842bb862a0d2a0a9c43d082612f45458429048e054c37d86c5046e017437784ab06960d5c18789b906aa251c07781010dba1ba435d81870576039c34e42bb92aa00a402086f904da0aea255c4ab0d4710f4187834110aa0184351825d12920792351c2810412146c46d44ab951610f420986c5095604041a944ab8d7626bc12e894903ca0bc407286aa83cb241c1044153887a104c12287cd12be2a2c351815305e20d4c3c0810101ca1ee20a9c43d097a1f344a387fb02a612ac402820f00260792402c02d00521e04075875683cb083c0f281e1142d12ae25e843d128e1fec20987cd00b22a2c46d802f12ba2a5c0d180550182040c3cc80ef0956201254bc12d11b5257646d812913ca285412e834a8d4712f412287cd12be0c3c35187fb128f16bc46d895b028e002c009820e8d470c54122815300b2030423c846d0d461e644ae88048fb70c3c23e47a186ca11f23b5c34d09f11c06380876a8edf11644a34279807a09e23b3c3ad0466257a3afc7db0ebd1d063a087a101d21dba3a1c0e90e851a963528766952b004c00881b08f9f08043e788f895270fd426f4a9180220b7449cc33714560cc2120c24112712a3e142828103e20934109435d925225a41f540f586ba03d40844a8d857217b23a2c3c5076e18022fcc59b024a17e21f0c3f906770dcc3a2432987f20fec31343278676163a127c327049e0f842228328864f0fd41278326890b119c0ec848493ef11a44fb4a8b882221b2544c1bd14122282543c07500292a1616b82f515070cdc4b783308a8f002c2a34a8184020bca481c1f507fe0f144814a7f805a0bca27fc3af0816119427f4a7d858209fa39ac0eb01ca1cd253dc44b0b0d29e620f8423055e123a4b1c19502e51e9e0fb89628e8f116c26f47398e7203a407287468e731ce407587a68ecf1d9c38f47618ec21c5a41fc067107e003402a819900711dae392876b01ce1dea3b8c76501ce1dd23b3c77701ce1d9a3b0c76101ce1dc253bc71d04461c7a53ac1250b8529ce007808c94e30bc40684a6d86f229b2537c075011929b6517888094d7249c0b84a69854e254a069c31101a5273614e89cc94cf036c0c0c009030107560d581d49457040406d46a3820602aa05dc0bb017a1a8a0c0c011041902660788181013104fe033803a822f045c0c9813e90c301e451540a9815602a4024886094cb25a42d7839c8737177419b83330736298e0f089ea94c3065c0a24a5f805e04c252ec08505d10f061e083f911b311643b18441132117762278333066e07bc4f544b1854e098a256c5dd11b1021e0178a2680db232c03684b1095a021a08fc17502e2047c1f44a5b86f20faa52cc31310a120d61d3883494af089c409449b893611d252ac7cf07390dd61f9837492730fcc49c4a5388da20c2528c1b5119d26ee22c89ba811f21940474a4f805a082a526c46b1061292e1a2836a94930c4417a48e7882e239a523c31106d1291619f836a8acb15940e58596948708041cb4a4186f607fc1cb4a3f814a034251ec39f07320dec1054a3b88a211240e04a3986720da241bc1410379196e41b865a93430df44d0487d856221f251bc3070b3528d60ff82d905ed26664cc8170946706340ba4a3193460992517c18d03220faa516c18d02e124ae024892a945703fc0534a1586f20e6450a8a29805e0e5a4f7c11102ed044e228811313dd235600788d4944f078400a4a2584d20dec0f0839c9343002c00989a083db07b41314a2380fa02b2510c2f70896114c417810f037d26e602489b893b3276419b4a1f86f223c41f78111142d28764f5833692fb25f40654a1b82ee285c4784a1980fa1152152c45b054918260b78608942f0fbc20a8170942b0de41f7889f073128460d68a109427040c0684a11835e005231fc1970281144e289863e8b0f114c0df433b8676161a507c1b108a928362388454941711b4504407580ea))) (q (q (ReplayFast.packedGroup 6 0x1c5400680f50e3e1aac38b81b90312156c3a640f5800604e438740f3816a1c8c08585810e3d02d6001870f01e61c7c45780b481e70a7c4b284b28007000c00080a701e6031c39288c914ed03ce00080c70e4a03cc391829f107d03ce46482350e3902d609c8714808f011c0c540b383be1c72054c001110a1c4c06085af0e2a006438980690e46015c07980a902aa1ca401a8161093e24a4144871903061c6a054c069013f0914391408186f20e72035c3fd0ee501760008036808f05841568140806f01a402e40038002004401b871f00061c4403f8081008e0a1c14c829705220a2c39587270e421c8c197826b04c60f8c22a848906a206441614047808e02d439380fb00d5011e0238717006e1c7c0c8817e80d7011c38b81530e1e03d4035871b01f206ec04f4047831e011c01b871f0152003c0af8140808f02d439380fb02a61c3c000872305421c4c02a80f100ce1a5405981530e1e03d4035804681f7000402b805b00aa0a8439140b5816a1c5c01b871f001e00040cb871b00d6054c387818d01f603d404f40b5806e1c7c05a817f874e1caa05ac713032205fc0a9870f01f603d403580b5008d064e1f389628007086439581930e2e054c38780f701ea00040c8817f093a1a8c0018694893b086439580370e3e0a8c11fc3db0e45086601b871f03260e9c38b4193806e1c7c00780010326065e02b805b0e46063c02e81410e5605841d087288327065c0c9871903a21c6a0cbc1530e1e03dc07a819700d6003c0a381b3013d065e01b871f00020a6414b828b0e561c9c39181971101027614f8722806f004410f80370366054c387800f00a6051c0dc8716806f0864155872702a61c3c14380fb053e1c8c02d806b01ea12a4057804d001200dc04e418d8d8a054e03c871102a61c6c0c6823e889b0ccc135423f83a21c620bfc00100ae016c02a82a30e45054e03c87110e36003c0e8815281eb03d40bf800f028200040af8695047e12dc39143db845a1a7434a40f581ea1c5a156c01304350a6e14782990e460a4e453871e851b064402a82af09f108fe0b0818b848a1ca2085c2ad00020644351405d8322224a02dc05d0e250006000871f00a20872000c05b0e460004054c22d0d290006000871700b61c8c085870f0e26017414580ef0e36061c253883d047e031c0c581b3015108fe02d872304521c920c5c0010e2e0124226803b0e2a0524467410b8e36016c391822d0d2a000438b8049074a1ca4425810b0e29016e02d872900021c5c02883a50519054e0b8871880b7016c34a81098092013c0b488a480b71c6c02d872900021c5c07780510092061c0a9870f02061c9c389805907b610ec0c584bb02120d5c167418b81de0a4c251415380021c5c0c380ef0e260164001405b80021c5c02d83a50e3d03d60c3871a80b708fc423871c80031c4c000815301820004077816102be1ca434a86c700b61c9c250849f097e1c4c02c810901ea0d5c391829508721cac0c5829b094d0a560288049059d054e0af869480b700040a98001096a056c38a801900b508ce1a7871e80b700d402d823f04661c8c360871c851b087438f400180020a3434a84db014a012401d428d8e26030414a80010e26016408187270e3612d40778049009e00d424f849d022e1c640c1829b051a069c39584390e45127600084b5014a157a14ac04f00321c54087814080030004365409d816e1a52000c049001600e4389870f0d2a02cc000872b013a1272000c69501660164077829509a61464000801909521c540c2891d0e3114661ed84b501de01640c5851889b7012402784da896b12d40a48049009e245225ac04f0d2a1b34394892509691b360ac86948d97013c0a046c782061c3c04e8712893b127439443db81821c4a14ac299052a0f6a269c1b3009e051224ec0491171027634a81590e3606dc34a805901de16bc38a8019006a1274257809c8317062c38d44b78e36062c39580690546221225ac1550e2903d602d80c101e9054e0b0872882731c6c085c71301e212d4391828b00ba042c38b8139029201940c7891482731c4c05a81b7027212dc26981cc8273054c389410b836e042c0a581870272156e41e84a6896b06dc38980b501e2156c38b810b0296061c25a455b8ab61c740af88788ab71b1c21d855a8d8f089439446c5836e1c3a360c8470e3d1af6355800d007103ce079871a8d6b01ec50c46ab922e087a351c06500a9060e0c184a685270a5c14983da85130a2c14483db87b61c7a34ec22b0e52160611088c90e39068e02681a289b7255c01c44bd814a0702255c27b13990f6e10b872086a70d4c37a822d10210d4e11082270e05091e180830d060e160204ec0b3013908461e9843c8347004c10f415381e2027205ec02f042102ee01680948163008c01c4099830a0f6a037c06f0fb20564366406f82aa055c371406d822604ba00dc47900362a2c3d0844b0542215c1a9892b020223ea02fc45909bd007605e80bb0161006e545847d003a006c032802310aa00dc08086c50575006e2a7801b08fa007402f806f046608ac363806d02021af404c82f101ca1ab204cc54f0036017c037822b046612f400e8947074a1b7a036c4bd087a104c23e801d00aa2a2c036405f8132153c00d805f046608ac35a405f8132153c00d805f045a1ada04cc43d08fa) (ReplayFast.packedGroup 6 0x2c417b46f79202299c4b846f585ae2a0a2cec04913d915ae2b581cb0b391bce16b84548de302940de428784fe0a1c14046e987ee17aa17aca7f05e91b9e03980e08daf13e415789508d9b13e44a8819f10a505f6201817c8d97284422a46c785f628e226ac8e909560daa06ac1d910661354437833903aa03544b840dd85ae291c18880dd06de0cdc4a5825d126d1b1630b824285fb035c17e46c1873613e21edc46f09f20f6c35ec34910d51a7e1a283688a230c7c4824375833e066402a428b806e254213aca79091909ce282851106e909c634781bc84df24a41f740b7851602dc138827304de09d434f46bb868a108c24846b5868a123a355ca9513e11a7619f88ee80870184021469b801a216234ac00f13e507b622581ed0a9622ea348c33f06d107ee0fd82f28d1f1ad4053427184e21a6a345c2270ff11a263f68709029a20020aac155029e1f5a31bc2270f99143628689728c5b0ed435341b7836e06d43c644c989921fd22ebc3f1080e10aa1d7c373075e0e222d3c459131d0106020870714ae206228ec3e907de065453540418a3a010437f458f8402246a2c0c3fb0e6115a60b7867881d315a43af40e581ca03a4073877881cb0004072874a8adf176c0fa85ce8ad31d0407580e50e65157e4e885e6844b089435d455b902a207411088248a970cac15381ec8a8320bc17b42dd88aa0b7c16e801485171cb4145872f04ea1e7228fc48d06a914660aa896c80ef01dc39f44ff86f20ab2273c73f01760e7226ec46d1261136e1e5895a89af014413144d3861a162a1c0c37f07021202264c1b90f21130600f8a868717097c01a410b821615b205cc691075e1a2201ac33d0669005e00b8059017200d2167c069059d0e0e1c58382897f0b041408061097112ee185858d0612197a06ec0dd12de0bd225cc28112ce09fa25bc401080618da25ac43714b512ce237833f091d12a6540844f11f1129e1ea88da86b70f2c23c409985aa035c04c88f506b603b2252c2b912310c9619284430ec5128e1548262812b0044006809481fb03f42b443638ade02142f042fd8a962252152c74709fa116c0fa82b305fa0a941b180eb09cd127e1ce80810bb906060c08938893b0c042ef448380fe0382240c089011600521a8c46506a101061158040888f0964548442987f213fa148c04f10ed077614881dc86b301a41ac44218192147a1a9c14b14a10c0e22d84468487115c4c3423d8afe0c0a118c08d012200b4486420d8052078413e820c81eb03d41a982310452088c37940f581ea090c11e82350df5090e40582430ddd03d607a880c882b112422881ea881f137c15c84fd0ee627a41af43e7828216bc1be839887bf10dc4a843db868e13020c4c3fb03110f6651188b305e90eae09e8422864b035c19243a787fa12521d2c45907660dcc1ff885b0f4d0e8e16c813913fd0e86180890287370d141a1886a81eb03d440b438b8816103434543838d22101c3474359854624ba1a8c377081a0eaa1a7c8c706690b0e16180550692123a161c347117505f601e84c902f90ade32483050b1d0ab61f783e9032a1092049c2f101250aae46a873e811f00b4178808e853f22844bf423386b219420edc23303b50a6e09c838310d2253214cc2d704ba2a0c17b409d86f2027c040893b0222009c04e429781b60384080833084e31bcc13886f085171cb43ca428985120a2c2d54093805a024c1074293801e004c4f288ed041d0a2e0fa85a6851307e42d34287805222c2141c41112a103c60b780f0848b057c0de41d387be135c0e940ed897203b20f5c1eb0435090615c82b30c5908fe54685e6846705440374219877a077e1dc83b30d09076e037814f02961b5a0d1c01302e205dc0ca8420832f0bfc3b1418d8702027a0c5c9fb0715062615b842a8307105445a417f84060bda0b9c44311e9054e22b852682730044006808c821702142ef40fd810a175a07dc84114d20d9a07cc44b08a6070207ac35304721bf2079c2d708be241417b82fb03e20902078c3f113a502ce20383b9085502a646d839a813f09741f7409d807e012c031852302e5026622d879280bb196c241405b88a211240df4047836a076a001c41f084a0aa41f7400180020134001869500d21c8c11c871d045a08ca000c04700021c7a023c09d0e52011c391891f108e085c141404780061a5411c80b28003011c38b80010332017411f4001808e1c5c04e8729013e10a421b843b033a1cac3918189074e1c7c02d80010536015410b82ab0e421c9c38d848101fa129426e840f01320f645198718813f011c38b809d0e5222e40d3872b00a60e9c38f834f0e3a085c04f87230506247a04fc00304721a5202ec00100ba1cac1d38292808f02743948161031e011c4528722808f00040c78055008e0f6c38f409d80061a5400080f10e2e02a4023871f07421cac01b809e808f063c0018695008e0272078c00107460e94395871f0322150205ac1190281000e079871f00061ca405a83a50e2d02d6078872b016a18fc005889081e703c4085872a81e3000c39483a10e3e0e8c38b80b501e2012c0d1814081e3000c39480b507421c7c1d186bd0e2d02d60018729000202d4395803702161c8c115871e816b000c394815f07461c5a001c1690e2602d4391805b00061c3c078806501e61cac147884d0072)) (q (ReplayFast.packedGroup 6 0x17162ef85fb0e1a1712059c1a1016518a618385fa816702cc2f642a3860e17ca059c2a30b9617ac22b8a930a4a0ad40594623877a270229bc3110a3b04e434343b7856a18ca151c379010223741de8473076e11c4151851d0c52275c4a085350a6e13ac43289e503e2115c0d8845505a60b9431184948c530de416b86f30c26013c53580028c27238431a451d91ba0edc151837901020ef428e89e50d8514761bc875708e61ab40298003105a0144238846114d60bac511868b0ec60ff430942a3876e23740408379054612c64f2836783321932151c473076e11c446e808106f20a8c16b851d04be0ab44248a5a855b249c51642a383fe0de435682ad0eaa0a8c478884109620d9a151c2a3055e0d9a1dbc4730c520bec1db89d70d2218f21dbc629076e1d5e18385e6876f0bec34883b68c532374261c461077a1d8c20dc3fd0c510d4e288808d001e06640b840478e6e03a439583530986011a1dbc08103fe237404dc653076e23c420d819f01360b2c52546dd88061652314c4030c510ab635686c300a60474001422584ba09441568225054612e231ec08106f227944328751083a18f40b886dc8eab0bac5064621860218823a9c43706b9068e21a884111e1037e07080df001e068a25aca2d096916ae20185aa8ea3296c478817100a6254a166c04905991c3e38789008927124c0bb474d88de013c13a474b8092273a35cc2a3054212420ddc1bb0dd909ce13986b88e8f107420d80548aa305bc47185508c470ff42018622849f035c12746138806184a39ac1250e69018e47f80628c5700f4315474380a2036a35dc04f00a21aea148c29110c51a0618c887087e71a041f98982897b11bc25e47398692036450244a5840a0e72184c30909491b0e32680530d591a7609d813d0c9919d61f783e9083a218a32ac46f0382228424746538e4a07842a6451f8e721dc4000449382e2013c029841d0a3e124a31ec00d0016107420d817104c60fba31dc0df0202123a31bc40307fa18ea0e1c99d004a070c01f827f009a265a2ebca6907d1122624484b107d10ede1318a69076d156e35a88e68a5b060c1f544d782060cb44b841a389ae19d200ac8ab0346005226cc46f112d0ec622e876286e30dc41d844ad895a175a243c2af0559119e19f88e50d3907560d5846708b211fc243852d09b20ce416989a703a90cee22c833a8a7f085c2a788e884b71b0c3ae82390c6d08ae1578354830308ac0c0423794261eb211ac6b306d108be4be836a8457270c531853f12f5088e111840d0c7908a61bf81a38346096a112c04b009a1092111c655080e194a0dcc223045e06e44098229101d088e2ad8225102208ac40641b9846a088c40c416b837208da0a3c14702d50ec61f7820f07d102e61d880b88e830dcc39a473b92961bd239ac459132119d650b83e884c3004413043b78836124202ec46500b90ec61db83b08c9b05c4001426184c224e212dc25b07dd18d64ec833285cf1934173867486530ca420084030c691cce001867e8d0b0ff420086848e6320ac32dc65b0ce10b3e2c882ce8e1b118c0cb46b78d2e053c3954227844e1f9a359c2a105951646029804d034d05360a6869681cf1a9434b82270e7200042c880e70ec91ab64a982ac8d531aa435645918eea089c3bb414d81d20534395457d824a05f20ddc6b703761b8a2bcc57d0b220ad42bc46b1842e248447841b983721ac439887a90d651b7e41782f28afb0acc15c857c8dbb0204513854c8db71c340a788028da7052c370400380060faa107c19502e100b6016820e8d171a2c0dc81b50f1d1a2e3c587f2846f08dc34546d182b2053c3fe822d0ffd1b3e36886d304421b3a345c68b0dbd026622d80988d171b6c11086dc846f08dc11c822d0fed08de34587fa808308dc02047318472089c3cc465f80d223122c6c58d020e197a295c2b30c7510ce295843288470644211444588b614bc28581f90712111444c40638f9e080451a899d004e00fc026806304d6219a2c4c30d0b111cbe16b843f03c20cda223c447142105ce0b987628e5b1f3c47c8089011623aa381c1d912450f9e29b83e68def0ddc20689f68a330c042ea443f85ae28744b84147831e051a1d7c3f9075d0fc616082848033006428c43e788b212520c5c401031505ce21f81728527063c1f340b387e202ca0c3c00b0525011e0c3804686bb05841ae461586021852343c6f504ca014404b87028a7f014437b42ef88aa14fc1778a4e8c930c04324458b838e17121d8c3b10d0d0c1632283050b150bfe2fd82ff0bbd195e32b865c8e571d8439a87430f451bee43c839e8ddf00f42b9461f87ee100430f42378ece1cec37782370df51ca62c981c90ab919061808640891b11bc246470f87261c3a393c46f0382123c052834c891b12340c882748e4b296c2a6841b04c51c8e22881c0883310644a84721848a032a38fc2db0e3b04ac09480148e3320bc38c458f872e1c4c2c7471b809e01240d34713889211440e08071014e013c38947198902292238bc34106d51c56494863f07d5104e20989528e270df40a0805a8e23100c2e5470f85d61152384c19d0281044e08983988e0f2904100858f072e0df424046b588de1ad22bdc03d0af51c0e4b882a70de9047e08f83ec8dff0334068801f10890b2603482c88dfb0c441b746f98196) (ReplayFast.packedGroup 6 0x23da14cc2d704ba0a6449c81f1001e0dc41c44211834208421ffc2c10e2e069425c825510d50c3612e84be82f7172c1e2817a8317151c52f417b87fe00f409081f710b9034e1a28374807b062c01e80030b9e180419483bd081100f60698003061a062c2e7803d08060ef422b847f099605ec0b785eb050618143ab8242861b0c34001818b1369102622b84088467155429282331395062e18680d300060ef40c58307080227020c5c5f90b9a0dcc01e818a8ac7185c12143a592ee1662186c003061a034c2b1800308c206843a285bc861b0c3418380d3074a1732186c3c500060684230832907ce11d2139c273000606843a2427384e60c340018666861b0c3400182730c4d0c36069800304e60c342b1c3070cb90c36201824284e709cc069875684e70f141864235927e04f64dd853481a7000c239823504e6034c2b1813d09f225440c881a700d2019437e83d70412153c020413d8ac6034c1398003027a1bf452382a10aee1c6c1aa457786221cec49a413d8ac6000c09e4563846a1b040698273046a000c2b186fd148e0c4415f86ff014a0d4c4a583548ac7000c2f483bd0ac5034e11a80d306db1ad436640d3800608d413981a106da1bf45238311054215dc06880d3014a1cec1aa436d8006068409ec329077a04f428c898b04860db430645638a320c3620081f484e7000c139856b08ae16242ae857d0ac509ce13982350b760c322e1c0df00a916ee0cf86b508de254406f874704e909ce11a83bd00060c344a88283080a0684139856a8b13072c2cc430d877a000c18685e887431624121430d880207d4138c30d0acd07d612185f0827b176c0fa85ce81bf11bc4a8841d027a037c1384235846a0e8400187448b2b17ec2ca458b88ae242a269c19f033201541658716846b0e8400182350b560bec00183290b160f7622b836f0562242a1b6c3f907cd08d61d08003046a16ec1b683dc87c307242df43dd87ba134c1c581f707c10db637e8a47033e1aca11ac5bb05f60e840018473079e08240cf82350372153c1b6423585f608d22dec3290ec516ee00183a10b570ca44e0457780ce0b2a1d0c3bd0741105e43986c704850e862bb83a1082e10e4525886a8aef15dc1d0c1a10c5e0e8418886fd148e0afc37f810310d50e860d08003074216ac18085ac8743071c2dd85bd0b8e0e842e1462f8e52072c4c0426185ae098216cc2010dbd07ee16c81fa8b1f08042c743e188b20f8207bc0f7111913fe02984fe8ad317e431786730cf215a43d242738bd609cc2d9c1250b3109ce0b782728aef0e6c248418185ae14740c085768b03102c2c045ab8b66090c20085aa8c7b2a544a741f5860207d415b44d7867a097c474441386f20fbc2098a5a856f115c26f853513c611d207ec2e912c203f2059c3010445028e31c84de800702cc051895108de135c17d800308e60adc31e89d70d6e1b5c27c871b0b060d3231ec0b30146254423780030c790ade059800309ae028c343895108de0bec35b82b68d0f2544237863d8d6e1a42310c6f1014a057c0684583950a241448681e10d0d054e0ff82f28147135c3ab80a309ae000c05983bd08ae18f40a981a10c720e2c2698409856a242a0a9c4d705f6054c15bc65f06dd054e05984d705f61a2a051c4d700060ef431080a30b060adc0a983050342068a051c4d708e6275c26b82fb014606840cf823506dd028e26b80030c42135c32480030c860ef4051849d02a710240a940a389ae02cc17d89a1034a06740a086f106de0da421d86ff057e22240f180a312720d5235bc191034229e2356c07509cd001607487370d2e00143954691886e1a22345c36f08761a261cc829300b518f652386fd00d223341508951059628c40d0843b06a60a4c3784633873a0e7c532805a8baf0cdc53183328b8326e41b545778a3a24022b2c1bd035a050226cc39d0e26295226bc003077a115c23084750a6a174426f43538622291c37e8a85098d0b0e18f8a8481bf112422884d904e9026e19681c08007026c3ab83bd00062374022c41b1381000e46d847301020b0c1ea835305e20ef41bc81ff040e118423a85350006232421b804506ba037c22b86b70c650d4e1de809b0166236c239808107aa0a0c23084750006232421b835d0a6a0d2c22b855f0d1218ca001c4730166236c040837901360b0c10381ff1422135c46e86f308de0b5c51781610006159437883528acb18d419681bc89af0b0c059837911b611cc1ea843707d20d7412f81bd09ae21aa253c10312e10b0e04084a706f2279446e80b30aca28bc0cf857708de0b0a2bbc379145e19322b2c8dd010227941bc863d0d8512c641c8a7a87170c342bb41a38602159204dc379010202cc25881ff040e28440d188dd01361bcc237869d0715026e46e808103fe0de404d869d0d5a1b0c028800f13aa0c441b78a6d148d0e2e517819f037a0cb44b8838b068201520d1c08111b611cc1ea83790b82068c21b85d706d5170621b843b06d60fa42c2c71709d70a9c43544b58aca168c49f853509d6258417480850b0912c61bc80810166129c46e84b0894f11cc25388db134212d2258c4b1096618f2059c5bf0166071c2cc458b8b16167a2cdc5c10b3518ce36e84de8823104452d4617946e071c30b45fb838e16ea17cc065007602c401c831101160be206bc0d70bc9)))) (q (q (ReplayFast.packedGroup 6 0x2e2045c3850d0a07c404541df802a001c1c281a103bd047e028804f084a047c131801306fe193213dc6d70ed502e605c869d14f606f429082f68173116426f8555070a113c51d852105ee07c419d80b90ca2182a13ac34909f109b650589d484b30d044fe4247867a09541a740df84ea1d3406f423182c2281a112c04d04ae0af425c41f58332058402d864c83e70c3c438405f85ae23ec02f88611475077e1e78219063e12ec16381f510490776236858682f7218425380ec827707e42e440158342005409d8a53000e0e1434282190c8e07e419d4035867a267c01a413b8342001c00a85d50276256c1d6817a839707e42d3417b83f2100419d413b93ae0e1410c86850889030e2058772817f1f8c3f2822d0d9d00561c280dd0029022e10c833a802b0684061808b000e02bc0a481b3039e133c271801502f602fc23789510dae13e41d581bf0e9a111c1a640bf89ba107c1c1826d09ba0e1410c83cf017e0c8429f881f03ba208c12c8255090204ec044c6f106e9005606180890116001c0bd81cb0452005450881de839713740e580be83bf04ec4ca417b89ba001c1c28685043205ea061c1a1000e13741c280c307e6077c10c83cf083e0e0c0f9890103e20cea109c0db01d9030e0d080c303bf1b5c27c83c5069a029439040c389ba001c06180bf05ae23bc12e859d109e12e2061c4dd000e02bc0a481b3039e13342578385058e07d4061895103be0f3c3c2880911961e7c0528187833e1d1a061c2c7000e0e140fa80c304320f3c32d834b104d030e00383850186061a0fac6310a5619f20f9c34b0e6104064778251013e23ec2ce810112f1072e1c0822482f71164297850b067605ec4884187920207c41d9833a82f70e1c3d385d281db0b5c31a40c38652269425b40bf8cb6183c30585fd057210a202fc8ef04ba05ea003c40100be061c003857e80bf017c0c382fb000e11641c281cb03e6030c05f80ed0bc907ce003856683970b5c4868905150a0bd4118800f026200f413d836e830f061c0e5859900be001c1de817303e906be480824d0de9061e1de818703ea001c4fc805f0dae1ad41e0886b0585061e1de818707ce24fa0c3c00700be15c40b9c9510dae1ad40cf855b0b85017e2008007030e091c0c3800700be0ef42b381af0bb202140b941af89f20ce422c89c4830f001c18581af09f20ce40c383bd08b207cc19285f283e713e419c83bd08b214a446c8763092a150c15881210882110c28184f3007a0e240f8827f049a0c8c2f241af800e0c2c1de81af048617fa0d7c3bd000e061c0d78459020e157c1b041af848615c20c3c00708e6017c23784f90692144429081c1035e0c7c118405f83e60c2c003c40100be001c10982b70a32001c109838500be04bc01e82b7015e0ef423981b3048617c423789510dae13e435a863b10d60a2c146819107ae015c030806504a60a14114802d030e00160a08004856f1bf4523831105421bfc052828b06a9084e02f8385000e04bc01e813d0a32017c25981f3877a07d209ec311042604f2003c40100be07cc00382fb02470db41b4836f0542048a151c36d0c91001e02f836d000d07ce02f81f305f60da419e834106e907ce02f84b3000f0ef4121805f070a03740a480af077a06cc00340dd8dfa291c18882a101ba048c0e6c6b50515048e310835480bf100409189dd00bd056e36b84f9069a056c38d405f80be0ef42d988d882b71b5c27c815b069a06b438486f0824710043ab812282b71b5c3934119835a11bc08c89948247017c091815b00be048c1c2812f007a0ef40fa89510dae13e4141834d0e9610e44a280a5117e03e437c415b877a07d436b84f9024f1c6c1a64123877a07d41ed838500be11bc1de845911b217b420785f880bf100402f4083809e1bc4052883914760684399405f80be056c4ee405f877a017c29a8940800f23642f181cd056e049c09184cf03e6001c041817282b71d5c15183d90be2254436b84f9069a1bc405284bd034204ec0ad83ab0e4206bc01e808b00290f662f883c58dae0c3627c82ff86920dd215fc06900aa0afc0d342fd84ae047a161c56d0396167a151c3bd04850a662af834b103620d44004235809e01442134233814a032a0cbc1ad027606fa0bdc48707d103ce1e285bf032e08cc07985f10eae0bec0e48567148e1bf434f834302f508ce28c81978b7e118c0cb421384ba2a12108c25d058505ee06983d90dfd04f618886fd126e2a12079c40101e604f40bd824308b20bf4151417b827a1004362413d81e6116409e840105fa179209ec17b027a08d417d88f70802084437e82b10b16186a108c3e10ac10836200873483ab1014108413d83aa11cc09e89d7127d07560ea840103b2105a0eac6150469065e200876281e7065c0bd838503aa100410985eb04660b5c0798a8304860bec48689370c52083454742338bd610044cd85c4842710040bd825d0812065c20084590486137c17f823313b507560cb840103aa17ac14c82d701e62a0c126824305f617b448681f104250a6628c824283ab065c200817b04ba090c17d8a8507ba12720cbc17b0342065c22c83ff03aa217c2f541d5870a187c2b14197832e076420081d4832f05ec0d0830d0b36117c20081970532142c29d8617127d0a660bd829912ee1692204ca8505320bec4c24371863a) (q (ReplayFast.packedGroup 6 0x22e1fe83bb0816149a02bc3fd0a4d00660878714802f1c6c1364005800a005c4d288df025d005e0028017003221ec10d895b025e0e5438d88d508da24c406d884d09d21cfc073401982ca256a00bc005002e1c6c2d7826c802f256c00284db02ba1a04236819703ba04c452f89bc800b256c00283df08da001446f89a510e200644988017034a067404980a5018a0cb40638057016e06fc0f58141001600fc45880e680af21c404980c708da24c400382bb004a26cc0d480570116195c302408b83ea055436940578b7216dc1bb85b5081a075a012c1410d2a02d200cc005002e21c4236831911be26944ad8007146606940ce843b012601740bd80510206041c13385690b9e17d42af88210bd5005e1088005802e254436b80190846256c438802507a2056c38d80af09f225440d9841d0e8e0de40498057018a0cb4063806101160464002408b94f60cac137402592a211b4246841d01260a7c00781411411006600b848d12b6029c0454017802e0064012895b07a21c6c2368099016e06fc0518a64816f114c30940a392b621c41e8838f03e211b449882fb075a06fc22a813505a6028c34688990bc5028e05b80a30e160b94277851506a20ff433440b788b61752051c0a311321912051c89909be088c2164099804a256c43883d10e3611b449882fb075a18cc2c882cf03e2026431c80b9016e028c292866f0182242c4db8241076d026604c8945111606fa060c2230c4a062432540b988b604ca05bc0b7136e179205bc4650446144c29c4019802e0064126409983fa0814508401990e20c6426c887112b60e3c00c402592b611b42c8884906ba009453d82ac803311b410382eb03fe1b2a00bc871003202dc06f8473029206cc05781cf09a21284266888708da24c426d887105f6256c04c82bb002d02de062817f12b502663908161014a0cb453d8634808f22fc4ce40178cfe001c04d814903661c840b0816914660cb4023855f0406005c372810d0dc1011e2a484f1083e02641738047080e102c34140998a86152441984f105ce248c33d86770132193a04dc45b0bb5011e3bf81d10ed90066340895b03be037c26d809b08da065c0bb8007029211cc0d9834b008e04e4373829b0982199c32b8018808f0d2c236819702ee136c0a4895b08e6001c0d9816102d2010c505826d01c203bc00c8657008d026e05c868080b3060c21e4033820223ec228844901350056128825d089e112415683ec800f001c236805908f206b400a80b708f60c3c52985d5070a0ffc1048567080202441d682fb03f200cc49e84e10492092c10a82b1010a25643544015802a01640d680b708da294c23d830f08f20eb417d80f70802030207bc38507fe0a22060c5970aba021417484ef0a161a9a05bc0c101ee11b423d8479075a0bec05b81f905ca13bc285838c81ef11b402c847b061e1752074c46d14a61ad420c828300ba024a060c059018211b423c847b14a60eb418782fb03f203f4277850b08021a9a060c46d08f60c3c00a85ac816f0b542f24059802a016405b840112b60eb43a040b790e211b449882fb12b60eb40928401088a165a02cc871035a086402c8318812711b40e0405992b610dc4a8843b033a25645198015070a04bc2368093024a01640e0805d02f6040c2af82310f7d01664ad895912a211b400a8385036602dc39180590aca1bca02cc34b064e07d43df86d50fba1fac3f88789028201640c2828f001e03dc07087b0816f11b4196805d02f6040c19387b10fba07443ef4093833a256c4ac801508da15740498723003a01d4046800b106d024e00a895b0aba21c44ac8385025e02dc21b895108760694236832d00ba05ec028821d020e010c074809304b60304367423181821b52083c3a3046102de4ad8437087621c44ac838513f2041c00e8139117e024c14280b70a3a09a2083c9f9070a17e4083895108da01740bd8051020608742af87490d9107062b281c0849b0f444ad40e9870a04bc074423184d612e210cc1ad0423256c236819d086e0d740ee8a6b004907d60aa86d4816f27e405b81250b5106b64ad80151265060600781ad0ca900961f5835d00b500560d08015000f001c2f74015804a0054438830f05f6256c1d68385030e19fc2228180830f11b40cb895b02e607d20c0c5eb09ee177a06fc95b03ea05840d689b2804b009400a86810636275c003809106c616343bd40a792a209d40c3405d8d1e21a4053402580ba009423689a5002a037c00a802500ba0e1405c8181004a269400a805d017211b40cb817712b6052400381b3069605840b281691366120c2af80198032080c06086eb0dca074435f42038f8a1ebc0e887c280330b1c00c40b992b60e8c05c81df82f605fe0b081bc8173256c4d2834b033e05844d9826d03ba120c14a8051089a12e202ec02512b6017436b830d011713e436b823106990176012846d032e256c4d281f48033073c2bc84d10fa61fac38284a1003100960d08025002a001c02e846f01bd01761c283f308b20e0c26f855500ba0b5c2888a83049a1dbc335405d870601743384025802a001c0ef81a1011608441c280b908de13e411486850672040c07c81c11422080c0bf82f5004a0bec14282b108b214a42fe40b9870a196c1a58219079e0c7c25d882881170684108827b0422022c1c286850cb6) (ReplayFast.packedGroup 6 0x7840f7839d072e0f24044408381060992044c87b1462020e4f582a90921017e07b875080bb000423840478a9a13fc43140458d56087a021c6950229005634b8015045a1a9201ac7cf0005009600780090261005e28f86a50442005607287ab01ca1cf43b4400786221c644178152800b0c440534001800e005400080050216005c0128043008a146400380010006001400a8043055623541de8243109a08cc43580db006a043c2e84045800a005c36085f0808706740764025800a00540858017000e03a4012803b935a22f4006820514fa0ffc42c4025800e001400a8017021603a4447822510d622fc1194017802a001c38d810b000a0004239801708de12cc4a8828b0049005e0028015000e000402e85190216001c000847307aa005c003859110920ff430380c711b5005e3118000800f0684002801506da000400384610232115c00b80030986192424e83fd007602cc091403b82520de41b34017800a0054000800708c204641de8089002e0bec151849d0c860dbc1b483fd05620ce45014017800a0054003808906da000423083bd08ea14cc41986230d1a181c05a887d0ca1001e0d080070002001400a80dd077a19042d58001000a005400380dd06da0ef400b867f010608941ba40178c82270200ac005002a05cc4a8813309f100560008045002e168c1de8457008e117c00a4017802e00141ff8007000201142b58017000a11cc1b8803b0085005e0228001002e0b0c1fe85a308be0ef43b18457008f00f409080b6802f001c00080450ad60b0c1fe85a3077a11cc00b81a3048501160d08001008e01140028001008e017c1de84610182160c31c823a8183135c269405f8002011c02f8045877a11cc11e804480bf00040238273021604a40958121077a115c417846100be18e43b180b782fa0e2a02fc379023e1b0c05b82f6808f00140008473008e017c12c824706e9017e000804702160ef4053805f0bda118417d8201018217aa085c0070bd1011e02382e300020ef4089865908c20c14085849a82270ef4180810188c22782023c113000a040402385de820300140898001077a11cc2308047047a2782023c20102020e8c02341138002001c30080070c0a001c1de83fd0741016e12e8a14804b064437e802507aa016c08981be826711bc0c0863f151103be03280b081db1bf418882f9147e0afa074c9ad05820a04153886b0de21c5c1498945012710dc076405d8e361bf452382a106aa04f432f40438582080414284e910fe1f3a01dc2c50b81005e1ea858e800317bc002800111be03bc38d895b14a611b400b818f12d21a3c0494001800a03bc00380010c0603a4126400181de04cc00381350c0600140f9895b14a611b400389430122084402180010af60174024803b08760074081836a80bb256402e801c826b03bc09980070cca00141608211135a0ffc4dc825309721a6c45e4133800e0f444ad8602824b17dc2e985eb0c12093a078c54f042e086c0f4833081df068407740b78a4202da077c00501e203bc529811913120db409286370cda19c4232840b02450496529836d01120e0c33889c71312119433681238a5e14e424c833906d60ac4217408986da0de4112869d011104661888a47014e048c19e84d281df00140788a5301dd03c607884db0bdd041e1dc8580820308044ef817306f2020432680b70256013c2908a2081e300140788685030e19fa078c0070202026c0028665000e061c331852f0a2e03c43304101800a001c0f9866481db06741ae82fd0201031e48e8a5a818311d429d8499095902de34e81bc800b179c0028125060e0ef405b82830065006612e8938800b04941de830708c2001400ac7110ec500160028015024a0ef4183846108ea14d422b814106f2031a002c0b7002a04cc0928307077a00cc00280188067115c2308475028214d2002c125077a04cc00a80b7000a00cc18b8457060e118423a853509be0304002834b062e157c083859881830d2c18384b50abe030437482210d62206a019c005002a04cc092813505ae00cc00188d5137e03b408c821281db0c7c046890480670b5c540803301da0c7a09ac125077a0c1c05b801508c204cc3b181550ba20066092800310f6086c0028379021e006409a4155824a118418383bd0ec61ba400a8201026602dc0028125060e0de435880810032287c12b8101026b168c18f8298802b001c0998125060e0ef4002846107a604d418b8155002a08242b78814802b0ef43b186e90066097400a844b08a60d641434155869627444144135824a0ef4183846108ea14f42808533106614d40998007025e02dc22b8005007a04d416b803302831ba426f41358cce195c1af869905620752099c1a1016f02dc2f64125800a17ba076c2d70e5a018c4df8119012e03b208cc049014a1bc401c86f90b5e1a245388a64820f0de40a4810711b61fb40a587531001043e1bc887b143e006413186f100a60134086c8630a59011e0238062820f146c00c825702031bc443540fd88060a9207bc83b07ca064c50d40ef800e199206fc72d0005031e08084b1013d02de05b85e6818b0ff420740c18b46157c16840b98d261dca05bc00507fa02dc2f740b5927e14ec24c80b4816f0c1c1de82b910ea242429d40b5881610c2053c1fb09521c7c54040a387fa090a04cc37904a1))) (q (q (ReplayFast.packedGroup 6 0xfe0d28251007e113c00480188027004c0d0809a803b17ac02985f08027026c0478357010207242f780af006e02ac1e5835b0d5e1124009841b0bda007415c85f108160ee405c40ab8bda17a41fc84590612023a04dc0af0135023e0558599010207242f780af011e0f2c2f48081039217bc057808f079a17b41b980af011e02040e485ef0bce00dc18782fb075a17540fc850d14b902ae0e28080815302fc3678239044d024e1f584a307dd021e1b983b5041900de23e8037078e17a41b983cd0b3221c42df88510be20eb423d84490b660e9401784010a0a143c2f584fb099627dc20283eb02da05e201bc8710b7e024c2f6847b0896076438180370ab217a424c81070b962a0404385d4814b099449c409390a217c2043c5ed0816116c23e83ad00ad019e28c875704e2291c37e82a105f6021c05280930f5a019c02a819d0332030443c8a00814b021c07987570a320bec13883bd148e040c37e823702120be40b1815f00fe017430c408784e214643ab86fd05f6021c04980a5147e03e4122887905e5024e52386fd098e0d4c49b8582810f1d5c28c8271039a1bf2042c3a3038500de1e18037124501fe254800280d30e3c03a40518206288a026c4490911011e2018278807701fc376814f0fe900de1b983f9081615542ab85590a0e142424c83af07520884215402f876a25dc48786f68057241c02340298e3a0f52013c33f09222914013843900d200dc35d84670595009e19f8051148a0a741a7402391f2000a010c46b0639006e01480270036008c01d802b06620cfc011803b0056006c198833d0682066c011801b007600ac1988001005e0d941628021046e020a010c0210df500be011803b0056006c198833d018d006e4c9801a80570b5c0f14029804600ac011803b000600bc1e4887b003600a4155847306d60da41a78335115e0c7407f80ca803700ec00d89eb11e60daa017c1a10036008c01d8003005e0e5c2ee844f11aa24e451580b506d500be01d800307260e54014801b004621940f18907052e175a014c03b00460b5c00d802905e614dc17b4029804600a4015c33d010d00a6011801b09a9008e011801b0bd5008e011803b00520f241d6802b0002165423083f50ec500ae026889c8053008c013c3c70bdd008e041803b010a0c440118399072e022410581a110f5008e04283110076008c51e837d034204b2011c02300520e7c0158027005e105401180e6805f220c0654029810a0c5401d802f000600a41bd8311149e0df401180cb110602cc38480a8811328a41cc4085809a0da2011c04d00760214044884d07320e7c22884490046291c4614089887601341b54085809a02141e4813f06d50216026884d010a0e7a026c1a101260f1c044804d003600ec19c81248127024c1cd80b1087a040c1b286ff0105024e1cd801b0155022600d8089073602c411a8092818f006c45140b19372131c42a40ab846a08aa026c405009a0f1c3d089a8809b006c202809307360132049c19d0076000c4268089087a22041b2810301a2020a044c03b000610ec46a884d000218bc37e82ab045d0136338840d0cd500ee00d803b058226b400d82530b0a0a0200dc1a106f2013400d84e900c20e74102803e803701344d682c106de0de451783f10402006c044831d028a024c1494089809a26b40588379058228bc0d280550206292c1f8820101de0dbc00d81bd063a11c435680ca809b013404480aa809b02ac21d843706ba0dac02682a7010d02ae4788379086e236c48e83ee812329d42c9408f8106179a00ec083000224ac1cb80ab011e210c00e40838ace00042df81c90bde000404185be810b210c1b540838fb6024423e82fb0d5e020c2f885d5010a116c0d085ed0772102c3c380c712420ba43c1822100d5031e27683a6802711e423e844914860c62006c013001a04c2029c377081a014a060c8d1034d014e1fb816f0356014a00dc3c71352006c35782af136102de00080f3136902ce00081468163095c45488f081370204041c599038a159a040c0010b7d01b60e385ee80bf116404d400b801629ca02ec1b70991016635c834306d5014e0ec81d2809b0004029804d1346098a029c05900ba0e441e4887b04d2098c0298051021901765128081010601641e38953009a234c1e480b108260de4001805d00be002c007811d134201b404680a9829a1682036c06d08e20bba036c95300a228341758a23019d017602e8a250102254c209805300a2266202ec3c910f62354071826280b301744c9806d04d2098c026805100b101b602e806d087a2524483406d815226fc2d789ab00da022402e843d055225241cb8545109a21ac0d0832d01b202cc538808c8167032c00e855d037a1b4405983bf037502ce2b986ef0aea0acc35040a980ba0e644a4843c80db02a40368971120d02a64c9844f06f227ac199407f82a2056436c406d865e152c054805d010610f44a4839714c616bc2758103034201b422a81bd00fd022602e843d055225241cb895306d6021e1a0886a80ff006c238405d81060a7405a8379098a236c04489530166079416b897100fe0da4187805c80ff115408a807f010d02d647984ab139102261bc8089016628bc46b40b3853a0b22044c29d098a254c1a0892a8107020c208891d01060de429882a7073a1af44a940838106) (ReplayFast.packedGroup 6 0xde422a81b100ea23f446a80090cea006400dc01b02ca0e5a00dc0250016003c009825704fa034c31d847300720c5c3804019801e123a009c00f004a002c001800100260de433a81ed0c7a045424987248027012c0338639077a011c3b1401191aa010c00f8a0e801f003c005844b0032004c00880250006112433a801d003611cc0248906803b0c4407d82f2802300940098003001611cc4d5801d002204e451a80e1047a0084380401d804a004c00c801b08ba1124005801d0e4a00c41de80670ec5007601280130006002c4f78111041e009a009c019004a006c224847300260e5c024839c8027009400c81fd003a0e5404180130e3a067c0cc884d00b201541a2803a803b009400c801b08ba0ef400e834514960da424882b105f6101424b85ec803b009400c847308920e6400e803d0d720dd201ec36b06860dd200cc013001e112400c80250016000c1488653007900660098025001e012c224844b08e600f400c8201062d006654083bd08e6275c00c403d898a05941ce4033877a00ca013c04d09210096000800d81e617a2005c00b016e00341a382fe801b123c007849108e6002c22588ef007a14c4013800d118200944b8804e804b009409780db059a05940b1818b0081013e05e8317079e0b1c0dc400f8dd20ef403389c08017002c0138473062e003a016c4730059003e027805308e60de402b8003013e0264000819500a2003a02bc04b00ae009c2398395013a0b1c1ea81670d6203d202bc00b009e0de446d867504ba236c1bc89070ce9013e00580158dd20054023c4570882117402785ea808b012c00cc1010bd9003e0b88175001e0062005c02708e6011c005831f00fd002e4df804705ae01144828a8100162a0c046851d025a1ce402b4045808a011e23980df008e012c024c16507a9011e013804b0e0e0b1c06f82d700b6160c02480471202032454181e70081012616b887b11aa01243a1843e80b71314130801301be04a402384811209011e06f839303fe012c38e8739008e19d402bc25f06e9011e178820105f60ef431c872f11c20ec4387404588e6009c18f403f8342005c2cc403b8142041403980ca80730bec16c89d68063024c31c402f894a000a00fc87b11aa0b8200ec06d07a5005e040803f0292000400b811714c2050c08d83eb0039005e03480310292004c0178081038a00dc00b856700ae002416f83150e3618d404b88910195005e00f803708ee02040a48013005e0714000856700ae018418a871b0b220b3c06d8635008a01dc06488c9111e005a018c031029200bc000871b015900c6004807900e202040e285670062028403e8081038a159c0a48013007218d402b4039810207142b381490026071c418860f03b222f439b4031803e05240168477006d007e040801f02a2052c0da87e1109a00ea00fc02f003e00c40a4806f0102056402e80010e362354056401f877e1b8c03283bf02921b8c45b874f0072007c02d402f805e00fe0a48012805f01ec04081c50ace011c0a483d300c2017c2f4802f080214bc285862c805f011c03d8081038a159c02b814907a601842f481f1011200fc2f581f9005e178a044c1f7027500fe49d8523086a00fa03dc149000225d40408047029204bc0ed81a50072007c45b8137077e1d3c02dc77d01d61f02023c081038a159c02383c700d1011e02b8149008e0184357807a808f02040e38149008e004c30740478102071c02b801b0bce016c2f087070ba618ac159840301aa1394023827703e206ba02dc01b0bce02040e3814901fa174c02d892d0bd501ee1e38479089611244c68397011221ec46a812d113e082c0c6893904aa12ac4514061862600da02bc14900ae00dc01640578102015c034831305f617942f485d503f20dcc23482d503560c0a02bc069062a0c4c0308477075a0bec1e385e70bda175411f845b00f60ce42af848b080a015a03dc5e506be13f427a80d713cd01b600d83d480c301a418a86af0576157c0a4800112ea0182034c149005901860348151029601843f740699006055c0ac87d7109a1b82030c84d0db5013e1fb855080970684009404990f623540524015877a14643b14013805a1abc43684370026159c4fa897f002a2934093402d810201b42cc40158026159c00a80270002013c0248191005a1abc18b823700950126000886d09220c5c11b402d809e000400a8027032225ac1ac88b9086e248402480610f5a01dc18b847712fe00b40658913015a0cdc007800900f60b741f18a78805b00044b788b30556025404880bb00d200b2048c00102d60a14054849f012101de000844f05be288c065807709ce02ec054816b0121013e00a802700ca013c18b87970d5d013e0328039003e002400080cd015a013c1a4804b91ca026a00ac00105ae02ac00a82f301de08da00ac027068e0d2443582cf0162012c00a842101de240200aca5907aa03c416b8001015e010437c8967002902c652c8347069221ac01382cf000201543518061015e24040658553002b244c00a40af85ae0bc4541821707aa0102055c2d7004e124419980f103220d64489809b0156019421086f88157032c1788097009222e4020409b81360ccc48980d11136033204dc34706921a8c11b4051804e112c22782df05ae123c273831700a20332047c083072a0bda029c0130acd)) (q (ReplayFast.packedGroup 4 0x12c00883390bda000401b82fb07fa000a008c0010d5e0eb4235804b09161014035800e801b000401b80050d5e0eb42f3846b00960bec0628600801700fc005845b0be217b40458598801700fc2f8800108b600242f484db0bda16fc1fe8010801300240d080870b31002600385ed03961752003c001006e0c4c0294003857210ca000c5ef0002000a002c851062a014a001c013000600cc0338003801a00b41bc8015000a000c003800902ca0de401540078252002c2398007105e00640474005802a00b40068379001611cc00b8023000a08040948541003300242388a6e802f00242f883bd0a32028c2f64015877a17b400a84630bce0c1c4f040158bda0ef4016800d08ae005417d830713ba029c3088009056a0fec061861c802b17b41de810080270684016401188161212007c0170b61002e095802e80130024012801300160004007837b00220e4c00a81c300c500460088014801f004c0128009005a003c00a802300c6029c094807505da283a008c0230e5a00d410080848013000401283790012008c28c83bd00890026004800b001e010c012800906f2012c009812908e60f545214009802608a4012804b06f211cc004801114860b6c0144011804a0de4007800b0022123c012812b001e0de4356801b0ce900260128013001e) (ReplayFast.packedGroup 1 0x385d50002002422d800b08d600341ad8003000200142f3804b0572003a001c45b0002001435783ad0bce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15872 : (runProg 6 (evenMask 217) (s15872,get4 s15872 0) p15872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h46 h64 h88 h94 h96 h100 h107 h115
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u94 (R u88 Z1634 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u3 := (R (R (R (R Z4277 u26 26) u43 43) u90 90) u107 107)
  have u67 := (R (R (R (R Z4278 u26 26) u43 43) u90 90) u107 107)
  have u5 := (R (R (R (R Z4279 u26 26) u43 43) u90 90) u107 107)
  have u69 := (R (R (R (R Z4280 u26 26) u43 43) u90 90) u107 107)
  have u14 := (R (R (R (R (R Z4943 u26 26) u43 43) u78 78) u90 90) u107 107)
  have u22 := (R (R (R (R (R Z5199 u26 26) u43 43) u86 86) u90 90) u107 107)
  have u29 := (R (R (R (R (R Z5331 u26 26) u43 43) u90 90) u93 93) u107 107)
  have u36 := (R (R (R (R (R Z5354 u26 26) u43 43) u90 90) u100 100) u107 107)
  have u51 := (R (R (R (R (R Z5385 u26 26) u43 43) u90 90) u107 107) u115 115)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s15872 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z7627,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1755,(R u62 (R u22 Z2790 22) 62),(R (R Z5405 u26 26) u90 90)⟩,⟨(R u65 Z431 65),(R (R Z1974 u110 110) u118 118),Z3231,Z5858⟩,⟨(R u71 Z746 71),(R u36 Z2256 36),Z3762,Z6869⟩,⟨(R u7 Z1141 7),(R u121 Z2551 121),Z4861,Z7153⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7834,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u36 Z1819 36),(R Z2873 u115 115),Z5713⟩,⟨Z520,(R u71 Z2012 71),Z3355,Z6726⟩,⟨Z864,Z2295,Z3825,Z6895⟩,⟨(R u96 (R u88 Z1226 88) 96),(R u51 Z2619 51),(R (R Z5086 u26 26) u90 90),(R Z7293 u80 80)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u36 Z1835 36),(R u57 Z2939 57),(R (R Z5755 u43 43) u107 107)⟩,⟨(R u28 Z563 28),Z2070,Z3498,Z6777⟩,⟨(R (R Z966 u67 67) u115 115),Z2431,Z3868,(R Z6932 u80 80)⟩,⟨(R (R Z1390 u92 92) u95 95),Z2677,(R (R Z5320 u26 26) u90 90),(R Z7421 u80 80)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z1914,(R u57 (R u51 Z3020 51) 57),(R (R Z5803 u43 43) u107 107)⟩,⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R Z2131 u107 107),Z3653,Z6815⟩,⟨(R u88 Z1003 88),(R (R Z2477 u46 46) u64 64),(R (R Z4784 u26 26) u90 90),Z7055⟩,⟨(R u65 Z1692 65),(R Z2743 u61 61),(R (R Z5380 u26 26) u90 90),(R Z7537 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7789 u95 95),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1759 u100 100),Z2827,(R (R Z5413 u26 26) u90 90)⟩,⟨Z470,(R u7 Z1981 7),Z3254,Z5862⟩,⟨(R Z783 u32 32),(R u36 Z2260 36),Z3778,Z6878⟩,⟨(R u7 Z1148 7),Z2581,(R (R Z4870 u43 43) u107 107),Z7212⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7849,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u36 Z1823 36),Z2878,(R (R Z5722 u43 43) u107 107)⟩,⟨(R (R Z543 u67 67) u107 107),(R u71 Z2019 71),Z3386,Z6740⟩,⟨Z894,(R (R Z2320 u46 46) u61 61),Z3830,Z6899⟩,⟨Z1235,(R u51 Z2634 51),(R (R Z5139 u43 43) u107 107),(R Z7300 u80 80)⟩⟩,⟨⟨(R u71 Z320 71),(R u36 Z1842 36),(R u121 Z2955 121),(R (R Z5760 u43 43) u107 107)⟩,⟨Z587,(R Z2078 u100 100),Z3531,(R Z6790 u80 80)⟩,⟨Z970,Z2443,Z3876,(R Z6939 u80 80)⟩,⟨(R u28 Z1404 28),Z2705,(R (R Z5363 u26 26) u90 90),(R Z7463 u80 80)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z1922 u69 69),(R u57 (R u51 Z3033 51) 57),(R (R Z5811 u43 43) u107 107)⟩,⟨(R u14 Z657 14),(R Z2162 u46 46),Z3696,(R Z6849 u95 95)⟩,⟨(R u88 Z1015 88),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R Z4791 u26 26) u90 90),Z7063⟩,⟨(R u65 Z1700 65),(R (R Z2766 u118 118) u125 125),(R (R (R (R Z5384 u26 26) u43 43) u90 90) u107 107),Z7550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7808,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1763,Z2853,Z5457⟩,⟨(R (R Z489 u78 78) u90 90),(R u7 Z1990 7),(R (R (R Z3261 u95 95) u125 125) u128 128),Z5872⟩,⟨(R u65 Z843 65),Z2281,Z3784,Z6885⟩,⟨(R u88 (R u71 Z1165 71) 88),Z2590,Z4886,(R Z7263 u95 95)⟩⟩,⟨⟨Z141,(R u36 Z1827 36),(R (R Z2903 u24 24) u64 64),Z5736⟩,⟨(R u28 Z549 28),Z2030,Z3424,Z6756⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z2342 u110 110) u125 125),Z3854,Z6912⟩,⟨(R (R Z1282 u90 90) u93 93),(R u51 Z2668 51),(R (R Z5162 u43 43) u107 107),Z7317⟩⟩,⟨⟨(R u71 Z331 71),(R Z1893 u5 5),(R u121 Z2962 121),Z5783⟩,⟨(R (R Z597 u80 80) u92 92),(R Z2082 u100 100),Z3585,Z6799⟩,⟨(R u28 Z979 28),Z2451,Z3880,Z7009⟩,⟨(R u29 Z1461 29),(R (R Z2715 u100 100) u115 115),(R (R Z5369 u26 26) u90 90),(R Z7472 u80 80)⟩⟩,⟨⟨(R u65 Z415 65),Z1928,(R (R Z3069 u107 107) u115 115),(R (R Z5816 u43 43) u107 107)⟩,⟨(R u7 Z710 7),Z2177,Z3713,Z6857⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),Z2507,(R (R Z4798 u26 26) u90 90),(R Z7069 u80 80)⟩,⟨Z1712,(R u62 Z2774 62),(R (R (R (R Z5389 u26 26) u43 43) u90 90) u107 107),Z7565⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7825,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1814 u67 67) u100 100) u115 115),Z2860,(R (R Z5475 u43 43) u107 107)⟩,⟨(R Z514 u3 3),(R u7 Z1996 7),Z3335,(R Z6716 u80 80)⟩,⟨(R u65 Z851 65),(R (R Z2290 u100 100) u107 107),Z3803,Z6889⟩,⟨(R u96 (R u88 Z1213 88) 96),(R (R Z2608 u118 118) u122 122),(R (R (R (R Z5079 u26 26) u43 43) u90 90) u107 107),Z7273⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u36 Z1831 36),(R u88 Z2914 88),Z5747⟩,⟨Z557,(R u36 Z2047 36),Z3456,(R Z6764 u80 80)⟩,⟨(R Z938 u3 3),Z2401,Z3861,Z6924⟩,⟨(R u28 Z1349 28),(R u51 (R u36 Z2672 36) 51),Z5182,Z7378⟩⟩,⟨⟨(R u7 Z339 7),Z1902,(R u62 (R u57 Z2970 57) 62),(R (R Z5793 u43 43) u107 107)⟩,⟨Z638,(R u121 Z2117 121),Z3596,(R Z6809 u95 95)⟩,⟨(R u28 Z990 28),Z2459,Z3884,Z7020⟩,⟨(R u29 Z1566 29),Z2719,(R (R Z5375 u26 26) u90 90),Z7499⟩⟩,⟨⟨(R u65 Z424 65),(R Z1950 u46 46),(R (R (R Z3119 u92 92) u122 122) u128 128),Z5839⟩,⟨(R u7 Z722 7),(R (R Z2188 u110 110) u122 122),Z3739,Z6863⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R u121 Z2538 121),Z4852,(R Z7077 u80 80)⟩,⟨(R u36 Z1726 36),(R u62 Z2783 62),(R (R Z5397 u26 26) u90 90),Z7607⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7630,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1756,(R u62 (R u22 Z2792 22) 62),(R (R Z5406 u26 26) u90 90)⟩,⟨(R u14 Z447 14),(R (R Z1975 u110 110) u118 118),(R (R Z3232 u61 61) u64 64),Z5859⟩,⟨(R u71 Z749 71),(R u36 Z2257 36),Z3763,Z6874⟩,⟨(R u7 Z1143 7),(R Z2556 u115 115),Z4864,Z7156⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7842,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u36 Z1820 36),(R Z2874 u115 115),Z5714⟩,⟨Z522,(R u71 Z2013 71),Z3357,Z6731⟩,⟨(R u22 Z871 22),(R (R Z2316 u46 46) u61 61),Z3826,Z6896⟩,⟨(R u88 Z1227 88),(R u51 Z2620 51),(R (R Z5087 u26 26) u90 90),(R Z7294 u80 80)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R u36 Z1836 36),(R u57 Z2940 57),(R (R Z5757 u43 43) u107 107)⟩,⟨(R u28 Z565 28),Z2071,Z3501,(R Z6785 u80 80)⟩,⟨(R (R Z967 u67 67) u115 115),Z2435,Z3873,(R Z6933 u80 80)⟩,⟨(R (R Z1392 u92 92) u95 95),(R u36 Z2678 36),(R (R Z5321 u26 26) u90 90),(R Z7431 u80 80)⟩⟩,⟨⟨(R u71 Z364 71),(R Z1919 u69 69),(R u57 Z3022 57),(R (R Z5804 u43 43) u107 107)⟩,⟨(R (R Z651 u69 69) u93 93),Z2136,Z3663,Z6816⟩,⟨(R u88 Z1008 88),(R (R Z2480 u46 46) u64 64),(R (R Z4788 u26 26) u90 90),(R Z7059 u95 95)⟩,⟨(R u65 Z1694 65),Z2757,(R (R Z5381 u26 26) u90 90),Z7539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7798,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1760 u100 100),(R u51 Z2830 51),(R (R Z5415 u26 26) u90 90)⟩,⟨Z481,(R u7 Z1984 7),(R (R Z3258 u125 125) u128 128),Z5869⟩,⟨(R u1 Z814 1),Z2261,Z3780,Z6879⟩,⟨(R u7 Z1149 7),Z2582,(R (R Z4873 u43 43) u107 107),Z7223⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7852,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u36 Z1824 36),(R Z2899 u64 64),(R (R Z5723 u43 43) u107 107)⟩,⟨(R (R Z544 u67 67) u107 107),(R u71 Z2021 71),Z3390,Z6741⟩,⟨Z906,Z2332,Z3831,Z6900⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u51 Z2635 51),Z5142,(R Z7302 u80 80)⟩⟩,⟨⟨(R u71 Z321 71),(R u36 Z1844 36),(R u121 Z2956 121),Z5773⟩,⟨(R (R Z593 u80 80) u92 92),(R Z2079 u100 100),Z3534,(R Z6791 u80 80)⟩,⟨(R u28 Z972 28),(R Z2448 u107 107),Z3877,(R Z6941 u80 80)⟩,⟨(R u28 Z1414 28),Z2707,(R (R (R (R Z5364 u26 26) u43 43) u90 90) u107 107),(R Z7466 u80 80)⟩⟩,⟨⟨Z387,(R Z1923 u69 69),(R u121 Z3045 121),(R (R Z5812 u43 43) u107 107)⟩,⟨(R u14 Z663 14),Z2164,Z3708,(R Z6853 u95 95)⟩,⟨(R Z1020 u92 92),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R Z4793 u26 26) u90 90),Z7064⟩,⟨(R u65 Z1701 65),(R (R Z2767 u118 118) u125 125),(R (R (R (R Z5386 u26 26) u43 43) u90 90) u107 107),Z7558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7810,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1764 u100 100),Z2854,Z5461⟩,⟨(R Z490 u90 90),(R u7 Z1992 7),(R (R Z3263 u95 95) u125 125),Z6681⟩,⟨(R u65 Z845 65),Z2284,Z3787,(R Z6886 u80 80)⟩,⟨(R u71 Z1167 71),Z2596,(R (R Z5073 u26 26) u90 90),Z7265⟩⟩,⟨⟨(R u36 Z161 36),(R u36 Z1828 36),(R (R Z2904 u24 24) u64 64),Z5737⟩,⟨Z551,(R u36 Z2041 36),Z3425,Z6757⟩,⟨(R (R Z916 u86 86) u90 90),(R (R Z2344 u110 110) u125 125),Z3858,Z6918⟩,⟨Z1341,(R u51 (R u36 Z2669 36) 51),(R (R Z5164 u43 43) u107 107),Z7370⟩⟩,⟨⟨(R u71 Z332 71),Z1898,(R u121 Z2963 121),Z5785⟩,⟨(R (R Z598 u80 80) u92 92),Z2083,Z3586,Z6801⟩,⟨Z980,(R Z2452 u107 107),Z3881,Z7011⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z2716 u100 100) u115 115),(R (R Z5371 u26 26) u90 90),(R Z7480 u80 80)⟩⟩,⟨⟨(R u65 Z418 65),Z1931,Z3071,Z5817⟩,⟨(R u7 Z713 7),(R (R Z2183 u110 110) u122 122),Z3733,Z6858⟩,⟨(R (R Z1072 u69 69) u86 86),(R u57 (R u51 Z2509 51) 57),Z4802,(R (R Z7073 u80 80) u95 95)⟩,⟨Z1720,(R u62 Z2777 62),(R (R Z5390 u26 26) u90 90),(R Z7601 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7827,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R (R Z1815 u67 67) u100 100) u107 107) u115 115),Z2865,(R (R Z5478 u43 43) u107 107)⟩,⟨(R (R Z515 u3 3) u43 43),(R u7 Z1997 7),Z3337,Z6723⟩,⟨(R u65 Z853 65),(R Z2291 u107 107),Z3805,(R Z6892 u95 95)⟩,⟨(R u88 Z1215 88),(R Z2610 u122 122),(R (R Z5081 u26 26) u90 90),Z7276⟩⟩,⟨⟨(R (R Z192 u67 67) u100 100),(R u36 Z1832 36),(R u88 Z2923 88),Z5750⟩,⟨(R u28 Z558 28),Z2054,Z3469,Z6772⟩,⟨Z945,Z2404,Z3862,Z6925⟩,⟨Z1358,(R u51 Z2673 51),(R (R Z5316 u26 26) u90 90),Z7381⟩⟩,⟨⟨(R u7 Z341 7),Z1903,(R u62 (R u57 Z2971 57) 62),(R (R Z5794 u43 43) u107 107)⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R u121 Z2119 121),Z3609,Z6810⟩,⟨(R u88 Z997 88),Z2461,Z3885,Z7029⟩,⟨(R Z1578 u32 32),Z2735,(R (R Z5376 u26 26) u90 90),Z7506⟩⟩,⟨⟨(R u65 Z427 65),Z1951,(R (R (R Z3120 u92 92) u122 122) u128 128),Z5842⟩,⟨(R u7 Z723 7),Z2242,Z3756,Z6864⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R u121 Z2541 121),Z4853,(R Z7078 u80 80)⟩,⟨Z1743,(R u62 Z2786 62),(R (R Z5400 u26 26) u90 90),Z7613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7777 u95 95),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1757,Z2825,(R (R Z5407 u26 26) u90 90)⟩,⟨(R u14 Z453 14),(R (R Z1976 u110 110) u118 118),(R (R Z3233 u61 61) u64 64),Z5860⟩,⟨(R (R Z754 u80 80) u95 95),Z2258,Z3775,Z6875⟩,⟨(R u7 Z1145 7),Z2560,(R (R Z4868 u43 43) u107 107),Z7165⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7844,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u36 Z1821 36),(R Z2876 u115 115),Z5716⟩,⟨Z525,(R u71 Z2016 71),Z3382,Z6732⟩,⟨(R u22 Z877 22),(R (R Z2318 u46 46) u61 61),Z3827,Z6897⟩,⟨(R u96 (R u88 Z1228 88) 96),(R u51 Z2623 51),Z5092,(R (R Z7298 u80 80) u95 95)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u36 Z1837 36),(R u57 Z2945 57),(R (R Z5758 u43 43) u107 107)⟩,⟨Z576,Z2076,Z3503,(R Z6786 u80 80)⟩,⟨(R (R Z968 u67 67) u115 115),Z2437,Z3874,(R (R Z6937 u80 80) u95 95)⟩,⟨(R u28 Z1402 28),(R u36 Z2680 36),(R (R Z5324 u26 26) u90 90),(R (R Z7458 u80 80) u95 95)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z1920 u69 69),(R u57 (R u51 Z3029 51) 57),(R (R Z5805 u43 43) u107 107)⟩,⟨(R u14 Z653 14),(R Z2157 u46 46),Z3671,Z6826⟩,⟨(R u88 Z1009 88),Z2485,(R (R Z4789 u26 26) u90 90),Z7060⟩,⟨(R u65 Z1695 65),Z2758,(R (R (R (R Z5382 u26 26) u43 43) u90 90) u107 107),Z7541⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7799,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1761 u100 100),(R u51 Z2836 51),(R (R Z5416 u26 26) u90 90)⟩,⟨(R (R Z487 u78 78) u90 90),(R u7 Z1986 7),(R (R (R Z3259 u95 95) u125 125) u128 128),Z5870⟩,⟨(R u1 Z823 1),(R u36 Z2262 36),Z3782,Z6881⟩,⟨(R u88 (R u71 Z1158 71) 88),Z2586,(R (R Z4874 u43 43) u107 107),Z7225⟩⟩,⟨⟨(R u65 Z70 65),(R u36 Z1825 36),(R (R Z2900 u24 24) u64 64),Z5729⟩,⟨(R (R Z545 u67 67) u107 107),(R u71 Z2022 71),Z3413,Z6743⟩,⟨(R (R Z911 u86 86) u90 90),Z2334,Z3833,Z6909⟩,⟨(R u121 Z1276 121),Z2666,(R (R Z5148 u43 43) u107 107),(R Z7303 u80 80)⟩⟩,⟨⟨(R u71 Z322 71),Z1871,(R u121 Z2957 121),Z5776⟩,⟨(R (R Z595 u80 80) u92 92),Z2080,Z3581,Z6793⟩,⟨Z973,(R Z2449 u107 107),Z3878,(R Z6942 u80 80)⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),Z2710,(R (R Z5366 u26 26) u90 90),(R Z7469 u80 80)⟩⟩,⟨⟨(R u1 Z389 1),Z1924,(R u121 Z3048 121),(R (R Z5814 u43 43) u107 107)⟩,⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z2166,Z3710,(R Z6854 u95 95)⟩,⟨Z1023,(R (R Z2505 u80 80) u128 128),(R (R Z4796 u26 26) u90 90),Z7067⟩,⟨(R u65 Z1703 65),(R (R Z2769 u118 118) u125 125),(R (R (R (R Z5387 u26 26) u43 43) u90 90) u107 107),Z7561⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7813,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1765,Z2855,(R (R Z5464 u43 43) u107 107)⟩,⟨(R (R Z491 u78 78) u90 90),(R u7 Z1993 7),Z3319,Z6713⟩,⟨(R u65 Z847 65),Z2287,Z3789,Z6887⟩,⟨(R u71 Z1171 71),Z2602,(R (R Z5077 u26 26) u90 90),Z7266⟩⟩,⟨⟨(R Z162 u3 3),(R u36 Z1829 36),Z2910,Z5740⟩,⟨(R u28 Z552 28),(R u36 Z2042 36),Z3427,Z6759⟩,⟨Z917,(R (R Z2345 u110 110) u125 125),Z3859,Z6919⟩,⟨(R u28 Z1346 28),(R u51 Z2670 51),Z5166,Z7372⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1899,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5787⟩,⟨Z599,(R u57 Z2089 57),Z3589,Z6803⟩,⟨(R u28 Z984 28),(R Z2453 u107 107),Z3882,Z7014⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z2717 u100 100) u115 115),(R (R (R (R Z5373 u26 26) u43 43) u90 90) u107 107),(R Z7481 u80 80)⟩⟩,⟨⟨(R u65 Z421 65),Z1937,(R Z3092 u64 64),Z5825⟩,⟨(R u7 Z714 7),(R (R Z2185 u110 110) u122 122),Z3735,Z6859⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R u57 Z2512 57),Z4806,(R Z7074 u80 80)⟩,⟨(R u36 Z1723 36),(R u62 Z2780 62),(R (R Z5391 u26 26) u90 90),(R Z7603 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7828,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R (R Z1816 u67 67) u100 100) u107 107) u115 115),Z2866,Z5493⟩,⟨(R (R Z518 u3 3) u43 43),(R u71 Z2007 71),Z3351,Z6724⟩,⟨(R u65 Z854 65),(R (R Z2292 u100 100) u107 107),Z3806,Z6893⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z2611 u118 118) u122 122),(R (R Z5082 u26 26) u90 90),Z7278⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u36 Z1833 36),(R (R Z2925 u118 118) u128 128),(R (R Z5753 u43 43) u107 107)⟩,⟨(R u28 Z560 28),Z2058,Z3471,Z6774⟩,⟨Z948,Z2429,Z3863,Z6927⟩,⟨(R (R Z1388 u92 92) u95 95),(R u51 (R u36 Z2674 36) 51),(R (R Z5317 u26 26) u90 90),Z7390⟩⟩,⟨⟨(R u7 Z343 7),Z1905,Z3018,(R (R Z5796 u43 43) u107 107)⟩,⟨(R (R Z647 u69 69) u78 78),(R u121 Z2126 121),Z3613,Z6811⟩,⟨Z1000,Z2463,(R (R Z4752 u26 26) u90 90),(R Z7038 u80 80)⟩,⟨(R u1 Z1672 1),(R Z2740 u61 61),(R (R Z5378 u26 26) u90 90),Z7509⟩⟩,⟨⟨(R u65 Z428 65),Z1957,(R (R (R Z3123 u92 92) u122 122) u128 128),Z5850⟩,⟨(R u7 Z725 7),(R u36 Z2253 36),Z3759,Z6865⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R u121 Z2542 121),Z4856,Z7105⟩,⟨Z1744,(R u62 (R u22 Z2787 22) 62),(R (R Z5401 u26 26) u90 90),Z7616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z7780 u95 95),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1758,(R u51 Z2826 51),(R (R Z5412 u26 26) u90 90)⟩,⟨(R Z464 u26 26),Z1977,(R (R Z3234 u61 61) u64 64),Z5861⟩,⟨(R u14 Z771 14),(R u36 Z2259 36),Z3776,Z6876⟩,⟨(R u7 Z1146 7),Z2570,(R (R Z4869 u43 43) u107 107),Z7172⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7846,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u36 Z1822 36),(R Z2877 u115 115),(R (R Z5719 u43 43) u107 107)⟩,⟨(R (R Z541 u67 67) u107 107),(R u71 Z2018 71),Z3385,(R Z6733 u80 80)⟩,⟨(R u22 Z883 22),(R (R Z2319 u46 46) u61 61),Z3829,Z6898⟩,⟨(R u88 (R Z1231 u86 86) 88),(R u51 Z2632 51),Z5138,(R Z7299 u80 80)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u36 Z1838 36),(R (R u57 Z2948 57) u61 61),(R (R Z5759 u43 43) u107 107)⟩,⟨Z581,(R Z2077 u100 100),Z3505,(R Z6788 u80 80)⟩,⟨(R (R Z969 u67 67) u115 115),Z2441,Z3875,(R Z6938 u80 80)⟩,⟨(R u28 Z1403 28),Z2703,(R (R Z5326 u26 26) u90 90),(R Z7461 u80 80)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1921 u69 69),(R u57 Z3031 57),(R (R Z5806 u43 43) u107 107)⟩,⟨(R u14 Z654 14),(R Z2159 u46 46),Z3675,Z6827⟩,⟨Z1012,(R (R Z2501 u110 110) u128 128),(R (R (R (R Z4790 u26 26) u43 43) u90 90) u107 107),Z7061⟩,⟨(R u65 Z1698 65),Z2761,(R (R (R (R Z5383 u26 26) u43 43) u90 90) u107 107),Z7547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7801,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1762 u100 100),Z2849,(R (R Z5417 u26 26) u90 90)⟩,⟨(R Z488 u78 78),(R u7 Z1987 7),(R (R (R Z3260 u95 95) u125 125) u128 128),Z5871⟩,⟨(R u65 Z840 65),Z2280,Z3783,Z6884⟩,⟨(R u88 (R u71 Z1161 71) 88),Z2589,(R (R Z4875 u43 43) u107 107),(R Z7261 u95 95)⟩⟩,⟨⟨(R u65 Z71 65),(R u36 Z1826 36),(R (R Z2902 u24 24) u64 64),Z5732⟩,⟨Z546,(R u71 Z2023 71),Z3422,(R Z6749 u80 80)⟩,⟨(R (R Z912 u86 86) u90 90),Z2336,Z3840,Z6911⟩,⟨(R u121 Z1277 121),(R u51 Z2667 51),Z5151,(R Z7304 u80 80)⟩⟩,⟨⟨(R u71 Z330 71),Z1879,(R u121 Z2961 121),Z5778⟩,⟨(R Z596 u92 92),(R Z2081 u100 100),Z3582,Z6798⟩,⟨(R u28 Z978 28),(R Z2450 u107 107),Z3879,Z6969⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z2713 u100 100) u115 115),(R (R Z5367 u26 26) u90 90),(R Z7471 u80 80)⟩⟩,⟨⟨(R u1 Z398 1),Z1925,(R u121 Z3057 121),(R (R Z5815 u43 43) u107 107)⟩,⟨Z705,Z2171,Z3712,Z6856⟩,⟨(R u29 (R u22 Z1032 22) 29),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R Z4797 u26 26) u90 90),(R Z7068 u80 80)⟩,⟨(R u65 Z1704 65),(R (R Z2770 u118 118) u125 125),(R (R (R (R Z5388 u26 26) u43 43) u90 90) u107 107),Z7564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7823,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1813 u67 67) u100 100) u107 107),Z2859,(R (R Z5474 u43 43) u107 107)⟩,⟨(R (R Z492 u78 78) u90 90),(R u7 Z1995 7),Z3328,Z6715⟩,⟨(R u65 Z849 65),(R (R Z2289 u100 100) u107 107),Z3801,Z6888⟩,⟨(R u71 Z1174 71),(R (R Z2607 u118 118) u122 122),(R (R Z5078 u26 26) u90 90),Z7267⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u36 Z1830 36),(R u88 Z2911 88),Z5741⟩,⟨(R u28 Z554 28),Z2044,Z3428,Z6762⟩,⟨(R u51 Z926 51),(R (R Z2346 u110 110) u125 125),Z3860,(R Z6923 u95 95)⟩,⟨(R u28 Z1347 28),(R u51 Z2671 51),Z5179,Z7375⟩⟩,⟨⟨Z334,Z1900,(R u62 (R u57 Z2966 57) 62),(R (R Z5790 u43 43) u107 107)⟩,⟨(R u29 (R u14 Z609 14) 29),(R u121 Z2115 121),Z3594,Z6804⟩,⟨(R u28 Z985 28),Z2454,Z3883,Z7017⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z2718 u100 100),(R (R Z5374 u26 26) u90 90),Z7498⟩⟩,⟨⟨(R u65 Z422 65),(R Z1948 u46 46),Z3105,Z5827⟩,⟨(R u7 Z716 7),(R (R Z2187 u110 110) u122 122),Z3738,Z6861⟩,⟨(R (R (R Z1074 u69 69) u86 86) u93 93),(R u57 (R u51 Z2518 51) 57),(R (R Z4850 u43 43) u107 107),(R Z7075 u80 80)⟩,⟨(R u36 Z1724 36),(R u62 (R u22 Z2781 22) 62),(R (R Z5395 u26 26) u90 90),Z7605⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z7832,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1817 u67 67) u107 107) u115 115),(R Z2872 u115 115),Z5495⟩,⟨(R (R Z519 u3 3) u43 43),(R u71 Z2010 71),Z3353,Z6725⟩,⟨(R u65 Z856 65),(R (R Z2293 u100 100) u107 107),Z3823,Z6894⟩,⟨(R u96 (R u88 Z1225 88) 96),(R (R Z2612 u118 118) u122 122),(R (R Z5085 u26 26) u90 90),Z7285⟩⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R u36 Z1834 36),(R u57 Z2933 57),(R (R Z5754 u43 43) u107 107)⟩,⟨(R u28 Z562 28),Z2064,Z3472,Z6776⟩,⟨(R Z964 u67 67),Z2430,Z3866,Z6928⟩,⟨(R (R Z1389 u92 92) u95 95),(R u51 (R u36 Z2676 36) 51),(R (R (R (R Z5318 u26 26) u43 43) u90 90) u107 107),(R Z7408 u80 80)⟩⟩,⟨⟨(R u71 Z361 71),Z1911,(R u57 Z3019 57),(R (R Z5800 u43 43) u107 107)⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u121 Z2128 121),Z3620,Z6813⟩,⟨(R u88 Z1002 88),(R (R Z2475 u46 46) u64 64),(R (R Z4759 u43 43) u107 107),Z7054⟩,⟨(R u65 Z1689 65),(R Z2741 u61 61),(R (R Z5379 u26 26) u90 90),(R Z7536 u95 95)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z1971 u110 110) u118 118),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z5857⟩,⟨(R u71 Z742 71),Z2254,Z3760,Z6867⟩,⟨Z1129,(R u121 Z2550 121),(R (R Z4859 u43 43) u107 107),Z7117⟩,⟨Z1746,(R u62 Z2789 62),(R (R Z5402 u26 26) u90 90),Z7625⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15872 ok15872)
