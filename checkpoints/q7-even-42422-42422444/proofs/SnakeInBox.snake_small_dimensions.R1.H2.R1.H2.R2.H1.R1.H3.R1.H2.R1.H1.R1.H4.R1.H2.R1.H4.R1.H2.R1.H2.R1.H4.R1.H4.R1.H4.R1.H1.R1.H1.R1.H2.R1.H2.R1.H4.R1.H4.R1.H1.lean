import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s28997 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 1026930675263766600) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 1053944574903140410) (lf 13356277955) (lf 13356277955)) (node (lf 120410684874907) (lf 891813890416492552) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 614411) (lf 3522871) (lf 614411) (lf 614411)) (node (lf 401447) (lf 125353654616164) (lf 401447) (lf 401447)) (node (lf 5436416069) (lf 8634112164368642523208) (lf 5436416069) (lf 5436416069)) (node (lf 1859683) (lf 828750302298767380) (lf 1859683) (lf 1859683))) (node (node (lf 11879587985) (lf 3342703) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 1053928082228723740) (lf 12819226795) (lf 12819226795)) (node (lf 8707854107422429315212) (lf 1026940569324912730) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030076604459) (lf 6494001599448057430048) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1515669) (lf 1053936879865249836) (lf 1515669) (lf 1515669)) (node (lf 34638576050203) (lf 900819988549009462) (lf 34638576050203) (lf 34638576050203)) (node (lf 14430134419) (lf 7305541231908302716936) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8191291214212866113584) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1138823) (lf 3244301) (lf 1138823) (lf 1138823)) (node (lf 123708011454621) (lf 1117004866834595916) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042086981) (lf 954868681635692608) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241755165) (lf 8781541966586139164680) (lf 6241755165) (lf 6241755165))) (node (node (lf 112710479126669) (lf 3522881) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 9150359765465805717532) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829174317131) (lf 1008918474234003532) (lf 58829174317131) (lf 58829174317131)) (node (lf 125909316706469) (lf 8191246162823429537812) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14161240211) (lf 3539321) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 7822284272944942678060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040730831) (lf 9150621013826612281444) (lf 16040730831) (lf 16040730831)) (node (lf 7584194667) (lf 828753601907441700) (lf 7584194667) (lf 7584194667))) (node (node (lf 102815008792731) (lf 963870385144250422) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362575901) (lf 8634058111277509328950) (lf 4362575901) (lf 4362575901)) (node (lf 1761367) (lf 828744803935240200) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 7674755366246876266558) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 1117009265149542484) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 9150620994035402981440) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690001951) (lf 7231817308207136849932) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1187975) (lf 3342673) (lf 1187975) (lf 1187975)) (node (lf 59926403964941) (lf 7822320292945868685340) (lf 59926403964941) (lf 59926403964941)) (node (lf 129207314768067) (lf 8265123246295321624660) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143297191) (lf 909828289865531414) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1220741) (lf 136348502523915) (lf 1220741) (lf 1220741)) (node (lf 12550824099) (lf 954857686519414828) (lf 12550824099) (lf 12550824099)) (node (lf 53331750363153) (lf 909811794976522266) (lf 53331750363153) (lf 53331750363153)) (node (lf 1067481769849749676) (lf 882806693175001126) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 33537319477275) (lf 963872583899070522) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953575599) (lf 8412580091001303466042) (lf 12953575599) (lf 12953575599)) (node (lf 14430150857) (lf 6493974564656153624584) (lf 14430150857) (lf 14430150857)) (lf 1007677))) (node (node (node (lf 188423) (lf 3260711) (lf 188423) (lf 188423)) (node (lf 3691307043) (lf 1117012563684425818) (lf 3691307043) (lf 3691307043)) (node (lf 127007083520195) (lf 8634040106774604464200) (lf 127007083520195) (lf 127007083520195)) (node (lf 1585320401457348688) (lf 7453250294686092181516) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2214731789) (lf 3318163) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693858444) (lf 954848890426392604) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114897932) (lf 1117009263874408532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 991335) (lf 7231871359099246788634) (lf 991335) (lf 991335))) (node (node (lf 7896026205551422750854) (lf 1026906486276390940) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 8634112148975479734316) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229187940496) (lf 999895882152001584) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974965) (lf 7010555475006696325162) (lf 974965) (lf 974965))) (node (node (lf 990878240020267148) (lf 1026926277217255488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691389089) (lf 9150548933142830039098) (lf 106115691389089) (lf 106115691389089)) (node (lf 2040009) (lf 7305658325498614562824) (lf 2040009) (lf 2040009)) (lf 16577716415)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 1318945) (lf 1117002667811340360) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 8043681241621995257920) (lf 13624729795) (lf 13624729795)) (node (lf 990912328639266970) (lf 1071957875511640072) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1663115) (lf 3473723) (lf 1663115) (lf 1663115)) (node (lf 401417) (lf 1117019160485757030) (lf 401417) (lf 401417)) (node (lf 114912455614661) (lf 9150639012831959007304) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504023779) (lf 6494001592850987663380) (lf 15504023779) (lf 15504023779))) (node (node (lf 1543675923) (lf 3506545) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 7822239236948668891180) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 1053962167089184858) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261412394) (lf 6494019613846566944800) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1515657) (lf 1116987274648551468) (lf 1515657) (lf 1515657)) (node (lf 105015911276699) (lf 8043735279319965663286) (lf 105015911276699) (lf 105015911276699)) (node (lf 1744981) (lf 5534689829625983565832) (lf 1744981) (lf 1744981)) (node (lf 958565) (lf 936853188446388286) (lf 958565) (lf 958565)))) (node (node (node (lf 1204363) (lf 3211535) (lf 1204363) (lf 1204363)) (node (lf 123708011454609) (lf 981901276328181844) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289283) (lf 963875880890449984) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832853149) (lf 8191291192222633558024) (lf 14832853149) (lf 14832853149))) (node (node (lf 112711552966797) (lf 3211591) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 7379535384781250838556) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979607107) (lf 1026932872743518284) (lf 58829979607107) (lf 58829979607107)) (node (lf 125909249589412) (lf 7453178242589612261398) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 46731190509573) (lf 3391869) (lf 46731190509573) (lf 46731190509573)) (node (lf 105564995960976) (lf 8043681230626878980140) (lf 105564995960976) (lf 105564995960976)) (node (lf 14966972615) (lf 1053968764158951526) (lf 14966972615) (lf 14966972615)) (node (lf 7584194661) (lf 6494019616045590200356) (lf 7584194661) (lf 7584194661))) (node (node (lf 120409073885339) (lf 1026920779927552054) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244527) (lf 9150593966940080570422) (lf 35738356244527) (lf 35738356244527)) (node (lf 12618104422856248672326) (lf 7453160220494521352200) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781975) (lf 8191291228506517274698) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000343173) (lf 3195163) (lf 10000343173) (lf 10000343173)) (node (lf 55528357404707) (lf 1035945571099918422) (lf 55528357404707) (lf 55528357404707)) (node (lf 8412670170696942895236) (lf 7822338331533634011208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321431) (lf 828750301761896460) (lf 15101321431) (lf 15101321431))) (node (node (lf 1302667) (lf 3473749) (lf 1302667) (lf 1302667)) (node (lf 90673421238059478307602444) (lf 9150485866255372320796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8634058123378647646346) (lf 9150566961834990714964) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071983720075411622) (lf 6125039693076896153626) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14295474325) (lf 837755301926486044) (lf 14295474325) (lf 14295474325)) (node (lf 12416491669) (lf 963864885774172204) (lf 12416491669) (lf 12416491669)) (node (lf 114912858317001) (lf 101165808181280) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503521126143666798638) (lf 999900283486847014) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 33537319477269) (lf 1053944576715079738) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819325087) (lf 7822320309438543102010) (lf 12819325087) (lf 12819325087)) (node (lf 1843415) (lf 7305631303900850290696) (lf 1843415) (lf 1843415)) (lf 2105581))) (node (node (node (lf 1237127) (lf 3244331) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 1035951068926492768) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023109831) (lf 8412697192288196706376) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025212113) (lf 936849886958714892) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 3288473609) (lf 3490145) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 8412697168098940895260) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849541) (lf 8634103164865969160278) (lf 121509793849541) (lf 121509793849541)) (node (lf 925797) (lf 8781397861293667696666) (lf 925797) (lf 925797))) (node (node (lf 1237141) (lf 85771236016156) (lf 1237141) (lf 1237141)) (node (lf 9076653869361651925142) (lf 9150638997438796218412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704933443) (lf 111063023444042) (lf 5704933443) (lf 5704933443)) (node (lf 974947) (lf 855785095679164458) (lf 974947) (lf 974947))) (node (node (lf 4228128799) (lf 1053947874981527616) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695665) (lf 981886980865081402) (lf 141300197695665) (lf 141300197695665)) (node (lf 52232909840411) (lf 6494019600652427411464) (lf 52232909840411) (lf 52232909840411)) (lf 140753998954686)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 10625612834976808796176) (lf 963882479503720524) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 9150485886046581620800) (lf 15235375299) (lf 15235375299)) (node (lf 6241869909) (lf 7674701293364533772296) (lf 6241869909) (lf 6241869909))) (node (node (lf 24740957888517) (lf 3211583) (lf 24740957888517) (lf 24740957888517)) (node (lf 58827831877675) (lf 1117021359509012586) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614601) (lf 954875278705459276) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772475619) (lf 7305703368091958116372) (lf 15772475619) (lf 15772475619))) (node (node (lf 5570256915) (lf 3506547) (lf 5570256915) (lf 5570256915)) (node (lf 4362477613) (lf 7084387488397454164012) (lf 4362477613) (lf 4362477613)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (node (lf 131407411765419) (lf 855785095008075808) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 32437539397651) (lf 864791193341919286) (lf 32437539397651) (lf 32437539397651)) (node (lf 104466155454618) (lf 9150539923744552026166) (lf 104466155454618) (lf 104466155454618)) (node (lf 12544308434414017740820) (lf 828743704423596040) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147479) (lf 909835988728627270) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 1035944471588290644) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 9150566950839874437184) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 7453151215494289850380) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046286980775231620) (lf 3162443) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913990596238000266) (lf 837755300114546716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 113813212455107) (lf 9150621000632472748108) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449927751) (lf 6494001593950499291158) (lf 7449927751) (lf 7449927751))) (node (node (lf 1243039678521843716) (lf 3506557) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 3959840803) (lf 9150485875051465343020) (lf 3959840803) (lf 3959840803)) (node (lf 44535523156041) (lf 101164197568520) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315693613) (lf 7010528451209908797478) (lf 7315693613) (lf 7315693613))) (node (node (lf 6862900449933387776138) (lf 100064887177270) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 9150611981338590085174) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967038151) (lf 6493947543058389352456) (lf 14967038151) (lf 14967038151)) (lf 206716307161204))) (node (node (node (lf 11074117765) (lf 3375389) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 1117010364661170262) (lf 125905692565667) (lf 125905692565667)) (node (lf 47833655337027) (lf 918844282663174216) (lf 47833655337027) (lf 47833655337027)) (node (lf 14967070935) (lf 6272640659568023879692) (lf 14967070935) (lf 14967070935))) (node (node (lf 1433735) (lf 3424599) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 8265060165114212745244) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162635) (lf 9150593983432754987092) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584145509) (lf 7453205266386399789082) (lf 7584145509) (lf 7584145509))) (node (node (lf 47832447049751) (lf 954848891969896476) (lf 47832447049751) (lf 47832447049751)) (node (lf 12349374612) (lf 981879284283686956) (lf 12349374612) (lf 12349374612)) (node (lf 114912724066449) (lf 792727000757698602) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040943823) (lf 7305793449980110340134) (lf 16040943823) (lf 16040943823))) (node (node (lf 88521223397525) (lf 1116994971498381370) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 8633977048683239768122) (lf 1581121) (lf 1581121)) (node (lf 15101239497) (lf 6125057697579801018376) (lf 15101239497) (lf 15101239497)) (lf 17249001711))) (node (node (node (lf 9740205138888510980100) (lf 3375405) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 1117015861950873696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466157489704943750) (lf 9150566955237920948296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141302345490641) (lf 8191264172823892541452) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 5436219409) (lf 3424613) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 8486511165991677591580) (lf 7449468971) (lf 7449468971)) (node (lf 114912724033677) (lf 9150621006130030886998) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121098313) (lf 7453250302382673575962) (lf 8121098313) (lf 8121098313))) (node (node (lf 12416376969) (lf 819749699509993516) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 837769593765707830) (lf 12953526455) (lf 12953526455)) (node (lf 6107586627) (lf 936856482887630916) (lf 6107586627) (lf 6107586627)) (node (lf 1007667) (lf 8781541985277836836906) (lf 1007667) (lf 1007667))) (node (node (lf 4228112407) (lf 1116998269764829248) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231119008) (lf 1008908578629353530) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 104576584825608357357895706) (lf 7453250292487068925960) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105569)))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 1026932874555457612) (lf 10805813393) (lf 10805813393)) (node (lf 46734412128323) (lf 9150503900445091135552) (lf 46734412128323) (lf 46734412128323)) (node (lf 6510321741) (lf 8191237149027105013768) (lf 6510321741) (lf 6510321741))) (node (node (lf 81000833945388945089052676) (lf 3408193) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 6862963500321660567580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 8634058123372137234508) (lf 13490495625) (lf 13490495625)) (node (lf 15772442787) (lf 936849887495585812) (lf 15772442787) (lf 15772442787))) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (node (lf 4362477585) (lf 8412553061706957799468) (lf 4362477585) (lf 4362477585)) (node (lf 7449862223) (lf 9150639026026098540640) (lf 7449862223) (lf 7449862223)) (node (lf 1071986469458493610) (lf 7453340377673756033056) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 85232590831888008332066826) (lf 918834388870463542) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362575931) (lf 8486466144289054965814) (lf 4362575931) (lf 4362575931)) (node (lf 14832804037) (lf 7674512142180183867400) (lf 14832804037) (lf 14832804037)) (node (lf 7986667575) (lf 999910180299456586) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 116557561593940) (lf 12013838499) (lf 12013838499)) (node (lf 125907571875973) (lf 8634103152771341254720) (lf 125907571875973) (lf 125907571875973)) (node (lf 1826911) (lf 6125012663782550487052) (lf 1826911) (lf 1826911))) (node (node (lf 647185) (lf 3342667) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 8043645193033766928412) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 8412679184486756958292) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143526567) (lf 6494019608349008805910) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14295408787) (lf 100064618266635) (lf 14295408787) (lf 14295408787)) (node (lf 1466531) (lf 8633995055385167888428) (lf 1466531) (lf 1466531)) (node (lf 53331750395977) (lf 909801899774525448) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726061) (lf 828759099599880230) (lf 15906726061) (lf 15906726061))) (node (node (lf 8043618172539877081226) (lf 900822189115768890) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 9150639002936354357302) (lf 106115691405487) (lf 106115691405487)) (node (lf 122609976631495) (lf 7453178234893030866952) (lf 122609976631495) (lf 122609976631495)) (lf 1007707))) (node (node (node (lf 13221798021) (lf 3178785) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 1053962168632688730) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 8634031099575349706824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14967038111) (lf 7305658327697637818380) (lf 14967038111) (lf 14967038111))) (node (node (lf 1695919) (lf 3440987) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 8043735265026314502172) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 1035944470044786772) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121098343) (lf 6272640667264605274138) (lf 8121098343) (lf 8121098343))) (node (node (lf 12282159251) (lf 981870490002604060) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578662) (lf 8486529189186280128556) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8265082710607389065360) (lf 101166881923120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1076488969238724782) (lf 7674755353052736733222) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 121506840682637) (lf 963875882433953856) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806208975238779502624) (lf 8412634134196832010298) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 2040021) (lf 7674584199774221926408) (lf 2040021) (lf 2040021)) (lf 17248936127))) (node (node (node (lf 1138699) (lf 3522861) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 1053967666459263076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 8486529204579442917448) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248821457) (lf 828747003763834900) (lf 17248821457) (lf 17248821457))) (node (node (lf 14026940557) (lf 3391851) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 1026906484464451612) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898132676) (lf 1008926170815397978) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 891813891624452122) (lf 1925227) (lf 1925227))) (node (node (lf 12416458901) (lf 954857688062918700) (lf 12416458901) (lf 12416458901)) (node (lf 1581241) (lf 9150449851752004452406) (lf 1581241) (lf 1581241)) (node (lf 14295916739) (lf 6124949611188743929864) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 936849889374634032) (lf 2023651) (lf 2023651))) (node (node (lf 12819112095) (lf 954873081494143048) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 1026922977138868282) (lf 4765294659) (lf 4765294659)) (node (lf 121510733373595) (lf 7305703361494888349704) (lf 121510733373595) (lf 121510733373595)) (lf 17248821441))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 1035937874518523976) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 9150639005135377612858) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253867210) (lf 909828288926007304) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 1155211) (lf 3359035) (lf 1155211) (lf 1155211)) (node (lf 319497) (lf 1117018060974129252) (lf 319497) (lf 319497)) (node (lf 44535120437257) (lf 1035937872975020104) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181475939) (lf 7010483405318030360596) (lf 7181475939) (lf 7181475939))) (node (node (lf 14027071633) (lf 3408241) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 9150638988642703196188) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898083468) (lf 9150612001129799385178) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 58830516477995) (lf 828753601639006240) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12416458889) (lf 1053936880133685292) (lf 12416458889) (lf 12416458889)) (node (lf 94905178124558541550665770) (lf 9150485880549023481910) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14698569923) (lf 7453115184498247565320) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 882809992917844030) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 1117004867103031372) (lf 12953329809) (lf 12953329809)) (node (lf 112713432342723) (lf 9150539929242110165056) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101305051) (lf 7674755336560062316552) (lf 15101305051) (lf 15101305051))) (node (node (lf 112711552868493) (lf 3547567) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 7527091322972686172188) (lf 102815948431523) (lf 102815948431523)) (node (lf 50032947060803) (lf 9150593979034708475980) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307497435301) (lf 7674755343157132083220) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995961004) (lf 864785693971841068) (lf 105564995961004) (lf 105564995961004)) (node (lf 13893198023) (lf 1053967664647323748) (lf 13893198023) (lf 13893198023)) (node (lf 7315742821) (lf 7305658340891777351716) (lf 7315742821) (lf 7315742821))) (node (node (lf 120407194837147) (lf 981884783385329718) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094009373) (lf 981884781841825846) (lf 4094009373) (lf 4094009373)) (node (lf 52232641470487) (lf 7010438362724686807048) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023655) (lf 8781560010671462629438) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483200005) (lf 3293463) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 981902375571374166) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167502018) (lf 1053947873438023744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 52232909938767) (lf 7305604284502109274124) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1302673) (lf 3375445) (lf 1302673) (lf 1302673)) (node (lf 59926672416781) (lf 8265042150715703230492) (lf 59926672416781) (lf 59926672416781)) (node (lf 8043708269824413548682) (lf 8412697198885266473044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805189808295) (lf 936849887629803542) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1745045) (lf 774704907143184412) (lf 1745045) (lf 1745045)) (node (lf 12550824083) (lf 9150539918246993887276) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192721) (lf 909811795379175450) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 891813892429758502) (lf 1957999) (lf 1957999))) (node (node (lf 15944730714125) (lf 981886982408585274) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575583) (lf 864793390553235514) (lf 12953575583) (lf 12953575583)) (node (lf 1761493) (lf 828750301493461000) (lf 1761493) (lf 1761493)) (lf 893021))) (node (node (node (lf 319495) (lf 3309863) (lf 319495) (lf 319495)) (node (lf 3691372583) (lf 1026943869403299936) (lf 3691372583) (lf 3691372583)) (node (lf 127007486189767) (lf 963880278936961096) (lf 127007486189767) (lf 127007486189767)) (node (lf 1585320401457348640) (lf 855785093665898508) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 3288473613) (lf 3408225) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 9150539909450900865052) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 8412697199984778100822) (lf 114912724082885) (lf 114912724082885)) (node (lf 843849) (lf 7305658335394219212826) (lf 843849) (lf 843849))) (node (node (lf 10805764245) (lf 1035913685262712860) (lf 10805764245) (lf 10805764245)) (node (lf 105015642841239) (lf 1035922479812231212) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728595) (lf 1071953476190060592) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 7231916403891613597738) (lf 958563) (lf 958563))) (node (node (lf 990879889489035404) (lf 1026926277485690944) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 141300197744825) (lf 8412697184591615311930) (lf 141300197744825) (lf 141300197744825)) (node (lf 1117015867253227720) (lf 7453232278088559411208) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16040845503)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 53330676293663) (lf 1117002668079775816) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161600707) (lf 8265042170506912530496) (lf 14161600707) (lf 14161600707)) (node (lf 999919527894007962) (lf 7231979435594699227144) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1155085) (lf 3506491) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1117019160754192486) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1117002666804641864) (lf 13490512069) (lf 13490512069)) (node (lf 15772459235) (lf 7305658332095684329492) (lf 15772459235) (lf 15772459235))) (node (node (lf 1812111379) (lf 3359091) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 8043600165833586163756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376005711) (lf 9150639022727563657306) (lf 6376005711) (lf 6376005711)) (node (lf 109412288167125515646877738) (lf 828755800662294560) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 828750302433935496) (lf 1116987274916986924) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911211163) (lf 8265096208204882935862) (lf 105015911211163) (lf 105015911211163)) (node (lf 46734814781461) (lf 5682263782215928414216) (lf 46734814781461) (lf 46734814781461)) (node (lf 958549) (lf 891820490707484740) (lf 958549) (lf 958549)))) (node (node (node (lf 1335435) (lf 3244303) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624773776) (lf 1008922873824018516) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311491) (lf 9150548936441364922432) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305045) (lf 6124985642184786214924) (lf 15101305045) (lf 15101305045))) (node (node (lf 6346382602072256233604) (lf 3227975) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 7527109337371195686940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 9150611993433217990732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1062975421309026468) (lf 6125039690877872898070) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1243008891726479364) (lf 3416479) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105564995944592) (lf 8265042159511796252716) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040714439) (lf 9150639029324633423974) (lf 16040714439) (lf 16040714439)) (node (lf 7584194637) (lf 7453250307880231714852) (lf 7584194637) (lf 7584194637))) (node (node (lf 102815008776339) (lf 1053942377423388726) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356211759) (lf 8486529194683838267446) (lf 35738356211759) (lf 35738356211759)) (node (lf 12618104422856248672278) (lf 7674521149379438624776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16577781943))) (node (node (node (lf 11074084997) (lf 3244315) (lf 11074084997) (lf 11074084997)) (node (lf 6778363941) (lf 117656804786262) (lf 6778363941) (lf 6778363941)) (node (lf 8412670172895966150788) (lf 8043699260418551283784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321423) (lf 7010483400919983849484) (lf 15101321423) (lf 15101321423))) (node (node (lf 1433739) (lf 3490133) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 7822338307344378200092) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 8412724220483030745172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1108012517094375590) (lf 828750302701420570) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14295408773) (lf 864776899690758172) (lf 14295408773) (lf 14295408773)) (node (lf 12349489316) (lf 9150548925446248644652) (lf 12349489316) (lf 12349489316)) (node (lf 123709085573325) (lf 792724802137096230) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503521126143398363182) (lf 1071957877524906022) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 85837127663781805736280084) (lf 102263641997370) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292335) (lf 8043681238323460374586) (lf 12819292335) (lf 12819292335)) (node (lf 16711868617) (lf 7453205256490795139080) (lf 16711868617) (lf 16711868617)) (lf 2105565))) (node (node (node (lf 1368199) (lf 3260715) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1053965467436007520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7896134315035445444742) (lf 8486484168583169130568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101321425) (lf 7453340366678639755276) (lf 15101321425) (lf 15101321425))) (node (node (lf 5435957257) (lf 3514795) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 981870488190664732) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 1026938370301657174) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121000009) (lf 6494019610548032061466) (lf 8121000009) (lf 8121000009))) (node (node (lf 10805764233) (lf 1116978478555529244) (lf 10805764233) (lf 10805764233)) (node (lf 9076626847213796245654) (lf 1116987273641852972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107619411) (lf 114361558278224) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 909828291207708714) (lf 974931) (lf 974931))) (node (node (lf 2080595991) (lf 1053947875249963072) (lf 2080595991) (lf 2080595991)) (node (lf 141300197630113) (lf 9150566947541339553850) (lf 141300197630113) (lf 141300197630113)) (node (lf 50033349713947) (lf 828755799051681800) (lf 50033349713947) (lf 50033349713947)) (lf 140753462083774)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 10625756950164884652048) (lf 981896878281670732) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 7822338327135587500096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241869901) (lf 7305793433487435923464) (lf 6241869901) (lf 6241869901))) (node (node (lf 42333143932933) (lf 3277119) (lf 42333143932933) (lf 42333143932933)) (node (lf 58827831894059) (lf 1117021359777448042) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490512009) (lf 9150539935839179931724) (lf 13490512009) (lf 13490512009)) (node (lf 15504007363) (lf 855785094202769428) (lf 15504007363) (lf 15504007363))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 7583703085) (lf 7379535393577343860780) (lf 7583703085) (lf 7583703085)) (node (lf 7449731147) (lf 1035951067114553440) (lf 7449731147) (lf 7449731147)) (node (lf 129207851638955) (lf 891813892027105312) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 50031738724379) (lf 900819990092513334) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155389082) (lf 8043744286519220420662) (lf 104466155389082) (lf 104466155389082)) (node (lf 12544308438262509764628) (lf 7231790284410349322248) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147447) (lf 936857586492899398) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 3422904355) (lf 1053958870097805396) (lf 3422904355) (lf 3422904355)) (node (lf 112713432342661) (lf 1008911877164236864) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832803997) (lf 5682272791614206427148) (lf 14832803997) (lf 14832803997))) (node (node (lf 139275) (lf 3195211) (lf 139275) (lf 139275)) (node (lf 8633913991695749628042) (lf 9150422815860589019164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416455883) (lf 1053954470507790412) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449927719) (lf 828753600967917590) (lf 7449927719) (lf 7449927719))) (node (node (lf 10537312403) (lf 3539325) (lf 10537312403) (lf 10537312403)) (node (lf 3959840787) (lf 7896125292435443646508) (lf 3959840787) (lf 3959840787)) (node (lf 53331750412365) (lf 891787500862357512) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 7305676356389798494246) (lf 7315497005) (lf 7315497005))) (node (node (lf 8043492070650799079562) (lf 1116992772206690358) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 1035927977370370102) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967038103) (lf 828747002958528520) (lf 14967038103) (lf 14967038103)) (lf 16712130745))) (node (node (node (lf 13221601413) (lf 3391773) (lf 13221601413) (lf 13221601413)) (node (lf 15369281699) (lf 1008926172358901850) (lf 15369281699) (lf 15369281699)) (node (lf 47834058006599) (lf 9150503904843137646664) (lf 47834058006599) (lf 47834058006599)) (node (lf 122610245099679) (lf 6494001588452941152268) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1695879) (lf 3490135) (lf 1695879) (lf 1695879)) (node (lf 130304007577765) (lf 8412634117704157593628) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921869) (lf 8634103163766457532500) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121016421) (lf 6125057707475405668378) (lf 8121016421) (lf 8121016421))) (node (node (lf 10256632915856606773254) (lf 954848892238331932) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 9150566939844758159404) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 101166479220778) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040943791) (lf 7453376409769309945894) (lf 16040943791) (lf 16040943791))) (node (node (lf 88521223397517) (lf 918839886428602432) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 900822187572265018) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711950549) (lf 6493992579054663139336) (lf 16711950549) (lf 16711950549)) (lf 17249001695))) (node (node (node (lf 13490004101) (lf 3391789) (lf 13490004101) (lf 13490004101)) (node (lf 1035923583015338118) (lf 1117015862219309152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 8634085142770878251080) (lf 1646665) (lf 1646665)) (node (lf 123710025113761) (lf 8781559983183671934988) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9731940489) (lf 3457381) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 1008892085954936860) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323533) (lf 9150639020528540401750) (lf 130306155323533) (lf 130306155323533)) (node (lf 991345) (lf 828759098794573850) (lf 991345) (lf 991345))) (node (node (lf 1237129) (lf 837764098019508268) (lf 1237129) (lf 1237129)) (node (lf 1515703) (lf 9150422830154240180278) (lf 1515703) (lf 1515703)) (node (lf 6107586579) (lf 5534653800828964536328) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 7674755355251759988778) (lf 811091) (lf 811091))) (node (node (lf 6375596055) (lf 1116998270033264704) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231053472) (lf 9150593969139103825978) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 104576584816600607743361050) (lf 828759097586614280) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2105537)))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 1035940073810214988) (lf 12953329821) (lf 12953329821)) (node (lf 46734412161093) (lf 7896161332227578953792) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321693) (lf 7453376393276635529224) (lf 6510321693) (lf 6510321693))) (node (node (lf 81000834017446539126980612) (lf 3440961) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 7084324429206577840156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027399305) (lf 981896876469731404) (lf 14027399305) (lf 14027399305)) (node (lf 1876069) (lf 7453340371076686266388) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 7583834161) (lf 837764096207568940) (lf 7583834161) (lf 7583834161)) (node (lf 14027448523) (lf 1117015860944175200) (lf 14027448523) (lf 14027448523)) (node (lf 1062978719843958954) (lf 7674755349754201849888) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 85232590957989897477251082) (lf 954863185621057590) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094124077) (lf 963870383332311094) (lf 4094124077) (lf 4094124077)) (node (lf 14295802005) (lf 8191020976244990836744) (lf 14295802005) (lf 14295802005)) (node (lf 2040055) (lf 999913478834339920) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 1117009263874179079) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1026926275673751616) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690034775) (lf 6272586616372495335436) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 647215) (lf 3457357) (lf 647215) (lf 647215)) (node (lf 59926672416811) (lf 8412580074508629049372) (lf 59926672416811) (lf 59926672416811)) (node (lf 129207314784459) (lf 8486466160781729382484) (lf 129207314784459) (lf 129207314784459)) (node (lf 127008828350631) (lf 7010555464011580047382) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10537312389) (lf 117656804573195) (lf 10537312389) (lf 10537312389)) (node (lf 1466515) (lf 918828889500385324) (lf 1466515) (lf 1466515)) (node (lf 62127843418185) (lf 747674511809495052) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906676941) (lf 7010555472807673069606) (lf 15906676941) (lf 15906676941))) (node (node (lf 1286173) (lf 900822189384204346) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 1116992771199991862) (lf 106115691405471) (lf 106115691405471)) (node (lf 122609976533143) (lf 7674539163777948139528) (lf 122609976533143) (lf 122609976533143)) (lf 1007675))) (node (node (node (lf 7231862348606289805445) (lf 3211553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 1053962168901124186) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 954873079682203720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8265145767599913156766) (lf 7453232280287582666764) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 7600842271574581133446) (lf 3473755) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062946280693907620) (lf 8265096193911231774748) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928820162573) (lf 9150621005030519259220) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584145481) (lf 6494001596149522546714) (lf 7584145481) (lf 7584145481))) (node (node (lf 14429642899) (lf 1008892087498440732) (lf 14429642899) (lf 14429642899)) (node (lf 11437512784544503578646) (lf 8634103141776224976940) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 941365585509941392) (lf 855780694075883568) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7584211025) (lf 8191264187117543702566) (lf 7584211025) (lf 7584211025))) (node (node (lf 720662262378037388) (lf 981890280943468608) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047604256) (lf 918836586081779770) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16711950537) (lf 6494001586253917896712) (lf 16711950537) (lf 16711950537)) (lf 17248805055))) (node (node (node (lf 106507) (lf 3359031) (lf 106507) (lf 106507)) (node (lf 2617548809) (lf 125351842578439) (lf 2617548809) (lf 2617548809)) (node (lf 5436416071) (lf 8634103157169387765832) (lf 5436416071) (lf 5436416071)) (node (lf 15101206689) (lf 7010456383720266088468) (lf 15101206689) (lf 15101206689))) (node (node (lf 10805715081) (lf 3441003) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 9150611967044938924060) (lf 12819243183) (lf 12819243183)) (node (lf 8117504253868195217548) (lf 9150593986731289870426) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 59930565173291) (lf 909828290133966874) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1319061) (lf 963864887317676076) (lf 1319061) (lf 1319061)) (node (lf 16711688377) (lf 7527172402059630149686) (lf 16711688377) (lf 16711688377)) (node (lf 14295916691) (lf 6493884492663606050824) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 1071957878195994672) (lf 2023635) (lf 2023635))) (node (node (lf 14966595743) (lf 963880280480464968) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 9150611983537613340730) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066955) (lf 7453277314084833198088) (lf 122610245066955) (lf 122610245066955)) (lf 3162371))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 109960223391816) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1116994970223247418) (lf 14161584323) (lf 14161584323)) (node (lf 999920078253867162) (lf 936849886690279432) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1269899) (lf 3391803) (lf 1269899) (lf 1269899)) (node (lf 401445) (lf 1117018061242564708) (lf 401445) (lf 401445)) (node (lf 4899512329) (lf 9150620998433449492552) (lf 4899512329) (lf 4899512329)) (node (lf 7181492323) (lf 7453205263087864905748) (lf 7181492323) (lf 7181492323))) (node (node (lf 14027202705) (lf 3457393) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 1116978477548830748) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 1035947768579670106) (lf 1695823) (lf 1695823)) (node (lf 109412288176133265261609034) (lf 7305658338692754096160) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1319049) (lf 94567060602924) (lf 1319049) (lf 1319049)) (node (lf 94905178124558541550665754) (lf 918834387058524214) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569875) (lf 7674476113383164837896) (lf 14698569875) (lf 14698569875)) (node (lf 135255098540210) (lf 891817192172601406) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 15100813457) (lf 963886877550231636) (lf 15100813457) (lf 15100813457)) (node (lf 117111478853827) (lf 8043744292016778559552) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832853205) (lf 8191264170624869285896) (lf 14832853205) (lf 14832853205))) (node (node (lf 95118293049477) (lf 3457347) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167038635) (lf 9150404801462079504412) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979623499) (lf 8486529206778466173004) (lf 58829979623499) (lf 58829979623499)) (node (lf 129757741859012) (lf 6272586621870053474326) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 97318457409680) (lf 9150449846254446313516) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966972619) (lf 9150639028225121796196) (lf 14966972619) (lf 14966972619)) (node (lf 7315742797) (lf 7453232293481722200100) (lf 7315742797) (lf 7315742797))) (node (node (lf 102814874558611) (lf 981884783653765174) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 9150566945342316298294) (lf 1564735) (lf 1564735)) (node (lf 47834326425623) (lf 7231799291609604079624) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023639) (lf 7674737355146901635140) (lf 2023639) (lf 2023639)))) (node (node (node (lf 4630683653) (lf 3326231) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 1026938371845161046) (lf 15235113123) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 9150639008433912496192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025195735) (lf 7453178237092054122508) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1433745) (lf 3391829) (lf 1433745) (lf 1433745)) (node (lf 90673421238059478307651620) (lf 8633977032190565351452) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8634004080183119200394) (lf 8634058127770183745620) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1108016365720846534) (lf 7674728322658879438870) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10537312389) (lf 819740903148535836) (lf 10537312389) (lf 10537312389)) (node (lf 12416606373) (lf 8043744281021662281772) (lf 12416606373) (lf 12416606373)) (node (lf 101553310987325458780586000) (lf 999883787524096026) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856929895) (lf 909828290939273254) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 33537051025429) (lf 1008908580441292858) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325111) (lf 9150449853951027707962) (lf 12819325111) (lf 12819325111)) (node (lf 15101255881) (lf 7010483398720960593928) (lf 15101255881) (lf 15101255881)) (lf 761917))) (node (node (node (lf 581639) (lf 3162411) (lf 581639) (lf 581639)) (node (lf 6912663591) (lf 1026943869671735392) (lf 6912663591) (lf 6912663591)) (node (lf 127008023060679) (lf 9150548940839411433544) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401323032608) (lf 882806691430170636) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 5435957261) (lf 3440993) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 9150548916650155622428) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323595) (lf 9150566962934502342742) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121098341) (lf 7453232287984164061210) (lf 8121098341) (lf 8121098341))) (node (node (lf 10134659209) (lf 1053928084040663068) (lf 10134659209) (lf 10134659209)) (node (lf 7010591510958326464662) (lf 9150620983040286703660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167571) (lf 1071953476592713776) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 7453277332776530870314) (lf 958547) (lf 958547))) (node (node (lf 2214846491) (lf 1035933476472012864) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 8486484160886587736122) (lf 106115691323553) (lf 106115691323553)) (node (lf 1794139) (lf 7674593206973476683784) (lf 1794139) (lf 1794139)) (lf 140753999085790)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 53330676293661) (lf 954875280248963148) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 8633977051981774651456) (lf 15235342531) (lf 15235342531)) (node (lf 1810525) (lf 7305766411889671651336) (lf 1810525) (lf 1810525))) (node (node (lf 24740957921293) (lf 3522875) (lf 24740957921293) (lf 24740957921293)) (node (lf 32438747504683) (lf 128651921064042) (lf 32438747504683) (lf 32438747504683)) (node (lf 110514274869385) (lf 8043735291414593568844) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369789635) (lf 7453232284685629177876) (lf 15369789635) (lf 15369789635))) (node (node (lf 1812127763) (lf 3391859) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 819749697698054188) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 1117012562409291866) (lf 7449747535) (lf 7449747535)) (node (lf 131407546245291) (lf 7453250305681208459296) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1269787) (lf 837769595309211702) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 8412670160794827784246) (lf 102816351084699) (lf 102816351084699)) (node (lf 12544308438262509879364) (lf 6124985639985762959368) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 936856486981271620) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 3260687) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 1008922874092453972) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 8412697187890150195264) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101305037) (lf 828743704692031500) (lf 15101305037) (lf 15101305037))) (node (node (lf 7526974222789667537028) (lf 3260743) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 8264979100320919928860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291179273090748661770) (lf 8634112166567665778764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129757741613220) (lf 828750302432985110) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 10182981046450943836164) (lf 3441021) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466419) (lf 8633977040986658373676) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 1117019159479058534) (lf 16040845519) (lf 16040845519)) (node (lf 7584194605) (lf 909828290805055524) (lf 7584194605) (lf 7584194605))) (node (node (lf 120409073901723) (lf 1053942377691824182) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356211743) (lf 8634103147273783115830) (lf 35738356211743) (lf 35738356211743)) (node (lf 103367511432038389123694614) (lf 5903651732698609958920) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16577650871))) (node (node (node (lf 13221568645) (lf 3277083) (lf 13221568645) (lf 13221568645)) (node (lf 55528357404677) (lf 117657073221718) (lf 55528357404677) (lf 55528357404677)) (node (lf 8412670172896167501956) (lf 8265060189303468556360) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15101321375) (lf 7305631306099873546252) (lf 15101321375) (lf 15101321375))) (node (node (lf 1695883) (lf 3539285) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 7896125283639350624284) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 8486511196778003169364) (lf 1679437) (lf 1679437)) (node (lf 1108016365720617126) (lf 7010483408616565243930) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1237015) (lf 900805696441352220) (lf 1237015) (lf 1237015)) (node (lf 12349489300) (lf 8412697176895033917484) (lf 12349489300) (lf 12349489300)) (node (lf 123709085573321) (lf 909818392046288934) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943847) (lf 7305766428382346068006) (lf 16040943847) (lf 16040943847))) (node (node (lf 85837127663781805736280076) (lf 102263910432826) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 8265042167208377647162) (lf 12819292319) (lf 12819292319)) (node (lf 1761481) (lf 7674566185375712411656) (lf 1761481) (lf 1761481)) (lf 1941725))) (node (node (node (lf 1630343) (lf 3309867) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 123154362925152) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 8634058121173113978952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17248821471) (lf 7305793435686459179020) (lf 17248821471) (lf 17248821471))) (node (node (lf 3288604689) (lf 3375461) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 9150566931048665137180) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301381) (lf 9150611998930776129622) (lf 121510062301381) (lf 121510062301381)) (node (lf 991333) (lf 828755800259641370) (lf 991333) (lf 991333))) (node (node (lf 12416458903) (lf 1116978478823964700) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651826838) (lf 8043618185729653817398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839151171) (lf 114361558327376) (lf 5839151171) (lf 5839151171)) (node (lf 1007715) (lf 936849888971980842) (lf 1007715) (lf 1007715))) (node (node (lf 4228112411) (lf 105562176880704) (lf 4228112411) (lf 4228112411)) (node (lf 869299194036617376) (lf 8412724206189379584058) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 104576584825608357357961290) (lf 7010528434717234380808) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 135255903944894)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 1008918475777507404) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 8043699256020504772672) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 7453367386077380771848) (lf 6241869853) (lf 6241869853))) (node (node (lf 42334217805837) (lf 3350935) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831861283) (lf 136348502524016) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027399365) (lf 9150548943038434689100) (lf 14027399365) (lf 14027399365)) (node (lf 15504007331) (lf 891813891221798932) (lf 15504007331) (lf 15504007331))) (node (node (lf 12013707411) (lf 3375481) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 8043618180232095678508) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989319) (lf 9150621011627589025888) (lf 6375989319) (lf 6375989319)) (node (lf 1071986469458690250) (lf 909828290536620064) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 50031738740763) (lf 900819990360948790) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816283967642) (lf 8265105215404137693238) (lf 102816283967642) (lf 102816283967642)) (node (lf 14295916741) (lf 7305577260705321746440) (lf 14295916741) (lf 14295916741)) (node (lf 7986798679) (lf 999907981276201030) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 1053958870366240852) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 9150593972437638709312) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832738461) (lf 828744804203675660) (lf 14832738461) (lf 14832738461))) (node (node (lf 253969) (lf 3260747) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 7379562406379015110684) (lf 1417261) (lf 1417261)) (node (lf 129206509478091) (lf 9150639015030982262860) (lf 129206509478091) (lf 129206509478091)) (node (lf 6912794663) (lf 7010510428015306260502) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220755) (lf 3383707) (lf 1220755) (lf 1220755)) (node (lf 1499315) (lf 8043699245025388494892) (lf 1499315) (lf 1499315)) (node (lf 53331750412361) (lf 891787501265010696) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726117) (lf 7453250308979743342630) (lf 15906726117) (lf 15906726117))) (node (node (lf 8043618172539944263818) (lf 1116992772475125814) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732412989545260630046) (lf 9150620988537844842550) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14430036119) (lf 7010456377123196321800) (lf 14430036119) (lf 14430036119)) (lf 140754200477880))) (node (node (node (lf 11074183301) (lf 3440925) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 1008926172627337306) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 8043735289215570313288) (lf 56630687899719) (lf 56630687899719)) (node (lf 14967070927) (lf 828753600296828940) (lf 14967070927) (lf 14967070927))) (node (node (lf 1433759) (lf 3359067) (lf 1433759) (lf 1433759)) (node (lf 130304007577741) (lf 918820093407363100) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 1026937270790029396) (lf 42336231399437) (lf 42336231399437)) (node (lf 6913040457) (lf 828752501724708890) (lf 6913040457) (lf 6913040457))) (node (node (lf 10256777031044682629126) (lf 963856091224653852) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 30239992635415) (lf 1008900882047959084) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085524113) (lf 909820591069544490) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040911055) (lf 7674737338654227218470) (lf 16040911055) (lf 16040911055))) (node (node (lf 121506572230797) (lf 954868683179196480) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047702576) (lf 9150485882748046737466) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843413) (lf 828752500516749320) (lf 1843413) (lf 1843413)) (lf 17249001663))) (node (node (node (lf 13490069641) (lf 3440941) (lf 13490069641) (lf 13490069641)) (node (lf 1035927981061849222) (lf 1035953267949748324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 1008916275210747976) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101305041) (lf 7453160227091591118868) (lf 15101305041) (lf 15101305041))) (node (node (lf 10805715085) (lf 3506533) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 9150593952646429409308) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 1117010363386036310) (lf 121509793800333) (lf 121509793800333)) (node (lf 925769) (lf 7010555466210603302938) (lf 925769) (lf 925769))) (node (node (lf 1515671) (lf 864785695783780396) (lf 1515671) (lf 1515671)) (node (lf 16711622839) (lf 7822284278442500816950) (lf 16711622839) (lf 16711622839)) (node (lf 14430150867) (lf 5682227753418909384712) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 891813893100847152) (lf 811059) (lf 811059))) (node (node (lf 10805829787) (lf 918844284206678088) (lf 10805829787) (lf 10805829787)) (node (lf 1153027619828400288) (lf 8486529196882861523002) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 122610379350219) (lf 7010555456314998652936) (lf 122610379350219) (lf 122610379350219)) (lf 17249018081)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 15100813469) (lf 1053954472319729740) (lf 15100813469) (lf 15100813469)) (node (lf 55530505183301) (lf 8043735284817523802176) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241820749) (lf 7674737322161552801800) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000834017453136398098442) (lf 3473729) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 7379472334386467536924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936859236700815496) (lf 9150566957436944203852) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 107598678076771388835266596) (lf 7453367392674450538516) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14161207443) (lf 3473785) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 9150422824656682041388) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448519) (lf 8634112179761805312100) (lf 14027448519) (lf 14027448519)) (node (lf 1071985919098699946) (lf 6272640672762163413028) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 85232590957989897410068490) (lf 954863185889493046) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094124061) (lf 9150548930943806783542) (lf 4094124061) (lf 4094124061)) (node (lf 121510330671253) (lf 5903633718300100444168) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 1071971072872398928) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 1117009264881107028) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 9150611986836148224064) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690034767) (lf 828747003226963980) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 81605370723245044590002182) (lf 3490125) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 864776897878818844) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416439491) (lf 963886876006727764) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805726941383) (lf 855785094336987158) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1286293) (lf 9060614155) (lf 1286293) (lf 1286293)) (node (lf 12550856883) (lf 9150503889449974857772) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192781) (lf 765696606900404250) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676909) (lf 7305703377987562766374) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143888236565) (lf 918836587625283642) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575611) (lf 7379562422871689527354) (lf 12953575611) (lf 12953575611)) (node (lf 9076798001593970114710) (lf 6125039683181291503624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007725))) (node (node (node (lf 1105927) (lf 3244321) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 119856096477274) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 9150539933640156676168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1843297) (lf 6494019602851450667020) (lf 1843297) (lf 1843297))) (node (node (lf 1187857) (lf 3490139) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907596) (lf 8412670146501176623132) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114947140) (lf 1053958868554301524) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 925799) (lf 828753601236353050) (lf 925799) (lf 925799))) (node (node (lf 12282224791) (lf 1008892087766876188) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091735) (lf 1026915280557473836) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229322190992) (lf 909823889604427824) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7583965233) (lf 8781559997477323096102) (lf 7583965233) (lf 7583965233))) (node (node (lf 990879889489084564) (lf 981890281211904064) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1441187618913386528) (lf 9150503897146556252218) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1843401) (lf 828753600028393480) (lf 1843401) (lf 1843401)) (lf 16577847519))) (node (node (node (lf 221195) (lf 3408183) (lf 221195) (lf 221195)) (node (lf 319525) (lf 125353386180708) (lf 319525) (lf 319525)) (node (lf 44535120453641) (lf 1026930673720262728) (lf 44535120453641) (lf 44535120453641)) (node (lf 141302345375905) (lf 7453178241490100633620) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 11879456905) (lf 3457387) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 1035913683719208988) (lf 16040468655) (lf 16040468655)) (node (lf 8707800064226900869260) (lf 8486529214475047567450) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564976683) (lf 936849887898239002) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 12416360585) (lf 981879285827190828) (lf 12416360585) (lf 12416360585)) (node (lf 2039993) (lf 8265042165009354391606) (lf 2039993) (lf 2039993)) (node (lf 14698602707) (lf 7010393326728413020168) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 7453340386469849055280) (lf 2023603) (lf 2023603))) (node (node (lf 10671579287) (lf 981894678989979720) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 1035930176393625658) (lf 5033746499) (lf 5033746499)) (node (lf 122610245066907) (lf 7674638242969750470664) (lf 122610245066907) (lf 122610245066907)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3260675) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 109960491827272) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 7527172407557188288576) (lf 15235326147) (lf 15235326147)) (node (lf 999920078253801626) (lf 999900281473581064) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1400971) (lf 3440955) (lf 1400971) (lf 1400971)) (node (lf 303113) (lf 126453166243942) (lf 303113) (lf 303113)) (node (lf 5436416009) (lf 1053952271484534856) (lf 5436416009) (lf 5436416009)) (node (lf 6913024067) (lf 6272640663966070390804) (lf 6913024067) (lf 6913024067))) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 7379517379178834346028) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 9150621008329054142554) (lf 5436465227) (lf 5436465227)) (node (lf 109412288176133265261609002) (lf 7453232291282698944544) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1515681) (lf 94567329038380) (lf 1515681) (lf 1515681)) (node (lf 94905178115550791936065562) (lf 9150503894947532996662) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8043744303020015894674) (lf 8190984947447971807240) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991349) (lf 909831590682116158) (lf 991349) (lf 991349)))) (node (node (node (lf 1597575) (lf 3162383) (lf 1597575) (lf 1597575)) (node (lf 15101075617) (lf 981901276059746388) (lf 15101075617) (lf 15101075617)) (node (lf 125907571876035) (lf 8412679173491640680512) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832853197) (lf 8781559980984648679432) (lf 14832853197) (lf 14832853197))) (node (node (lf 112710479093893) (lf 3162439) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167055019) (lf 7084387479601361141788) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979639883) (lf 8634103159368411021388) (lf 58829979639883) (lf 58829979639883)) (node (lf 129757741858980) (lf 828747003898052630) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 46731190509587) (lf 3375485) (lf 46731190509587) (lf 46731190509587)) (node (lf 864788446912544912) (lf 7527172396562072010796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714443) (lf 1117018059967430756) (lf 16040714443) (lf 16040714443)) (node (lf 7315742765) (lf 7674593222366639472676) (lf 7315742765) (lf 7315742765))) (node (node (lf 120407060603027) (lf 1008906381418037302) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 1008906379606097974) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232641372183) (lf 7305586267904576503816) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023607) (lf 8781560015069509140550) (lf 2023607) (lf 2023607)))) (node (node (node (lf 9463472261) (lf 3162395) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 1026938372113596502) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1116998268758130752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321435) (lf 6125039685380314759180) (lf 15101321435) (lf 15101321435))) (node (node (lf 1695889) (lf 3424597) (lf 1695889) (lf 1695889)) (node (lf 90673421238059478307651596) (lf 900805694897848348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8634058124478226456714) (lf 981901274516242516) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1108016365720846502) (lf 7674755344256643710998) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 117108525670533) (lf 819740903416971292) (lf 117108525670533) (lf 117108525670533)) (node (lf 12013838485) (lf 8412679162496524402732) (lf 12013838485) (lf 12013838485)) (node (lf 101553901283135817486237712) (lf 792721503602212896) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856929839) (lf 936849888703545382) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 18143888187405) (lf 1026922978950807610) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 7527172404258653405242) (lf 12819325103) (lf 12819325103)) (node (lf 16711950551) (lf 7231844327605877866504) (lf 16711950551) (lf 16711950551)) (lf 14020074998952721350716))) (node (node (node (lf 1122439) (lf 3195179) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 1035951068658057312) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023044291) (lf 8265123239698251857992) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321437) (lf 909828289194442764) (lf 15101321437) (lf 15101321437))) (node (node (lf 2214731785) (lf 3473761) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 8265123215508996046876) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 8486529212276024311894) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584129097) (lf 7674593216869081333786) (lf 7584129097) (lf 7584129097))) (node (node (lf 12416376981) (lf 85770967580700) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 1053936878321745964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107603027) (lf 107764488560708) (lf 6107603027) (lf 6107603027)) (node (lf 1007735) (lf 7674638261661448142890) (lf 1007735) (lf 1007735))) (node (node (lf 2214846487) (lf 1035933476740448320) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 8634058113476532584506) (lf 106115288670369) (lf 106115288670369)) (node (lf 51133398212635) (lf 8781397851398063046664) (lf 51133398212635) (lf 51133398212635)) (lf 140753999085758)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 53330676293649) (lf 954875280517398604) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 900825486107148352) (lf 14161633475) (lf 14161633475)) (node (lf 6510321755) (lf 7453340364479616499720) (lf 6510321755) (lf 6510321755))) (node (node (lf 42334217707533) (lf 3162431) (lf 42334217707533) (lf 42334217707533)) (node (lf 32438613270563) (lf 128652189499498) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027399367) (lf 8265096220299510841420) (lf 14027399367) (lf 14027399367)) (node (lf 15369789603) (lf 6494019607249497178132) (lf 15369789603) (lf 15369789603))) (node (node (lf 5570224147) (lf 3424627) (lf 5570224147) (lf 5570224147)) (node (lf 35737416622125) (lf 9150404810258172526636) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 1026943867859796064) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962027) (lf 7305703374689027883040) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 32437673631771) (lf 837769595577647158) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466155454634) (lf 954863184077553718) (lf 104466155454634) (lf 104466155454634)) (node (lf 12544308438262509879316) (lf 6493920521460625080328) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147495) (lf 999906881764573252) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 1026937272601968724) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 981890279399964736) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304989) (lf 7010429357724455305228) (lf 15101304989) (lf 15101304989))) (node (node (lf 7527046280383705464964) (lf 3342663) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695816810634) (lf 8412553052910864777244) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385855918090) (lf 1035940071998275660) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1892455) (lf 7453205264187376533526) (lf 1892455) (lf 1892455))) (node (node (lf 1243039678052057092) (lf 3473789) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 3959873587) (lf 900814490990870572) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 1117021358502314090) (lf 1712209) (lf 1712209)) (node (lf 7315693645) (lf 828755801064947750) (lf 7315693645) (lf 7315693645))) (node (node (lf 120409073868947) (lf 100064618741814) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 1026920778115612726) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14430134423) (lf 6125012661583527231496) (lf 14430134423) (lf 14430134423)) (lf 2039929))) (node (node (node (lf 10000375941) (lf 3293467) (lf 10000375941) (lf 10000375941)) (node (lf 11611185315) (lf 1117010364392734806) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 8633995070778330677320) (lf 1630279) (lf 1630279)) (node (lf 122610245099727) (lf 7453205258689818394636) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1302663) (lf 3359063) (lf 1302663) (lf 1302663)) (node (lf 130303739125925) (lf 8043699236229295472668) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 1008922872280514644) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 7305631313796454940698) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 47832446984211) (lf 918820095219302428) (lf 47832446984211) (lf 47832446984211)) (node (lf 11946721428) (lf 8634058105779951190060) (lf 11946721428) (lf 11946721428)) (node (lf 123709085556937) (lf 909818392448942118) (lf 123709085556937) (lf 123709085556937)) (node (lf 131407411994831) (lf 7453340380972290916390) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 85837127663780156267462668) (lf 1116994971229945914) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7084410014100092207262) (lf 8412616119798322495546) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2040023) (lf 8191075019440519381000) (lf 2040023) (lf 2040023)) (lf 17181802716))) (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 123154631360608) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 981894677446475848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101321377) (lf 7674755338759085572108) (lf 15101321377) (lf 15101321377))) (node (node (lf 5436088337) (lf 3391845) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 8412724189696705167388) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323589) (lf 1035945569556414550) (lf 130306155323589) (lf 130306155323589)) (node (lf 827465) (lf 7010528444612839030810) (lf 827465) (lf 827465))) (node (node (lf 1319063) (lf 819749699241558060) (lf 1319063) (lf 1319063)) (node (lf 9076653868811560468630) (lf 8633913996089433210934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839151123) (lf 909831586185822270) (lf 5839151123) (lf 5839151123)) (node (lf 1007699) (lf 7453340383171314171946) (lf 1007699) (lf 1007699))) (node (node (lf 6375596059) (lf 105562445316160) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231119024) (lf 8634085135074296856634) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 104576584825608357357961242) (lf 7305676339897124077576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105593)))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 1008918476045942860) (lf 123705863954589) (lf 123705863954589)) (node (lf 42336097181763) (lf 918839884616663104) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510321749) (lf 7674728314962298044424) (lf 6510321749) (lf 6510321749))) (node (node (lf 80999653353768227677749252) (lf 3375425) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 136348770959472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 8265123241897275113548) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772442819) (lf 909828289731313684) (lf 15772442819) (lf 15772442819))) (node (node (lf 14161191059) (lf 3408249) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 8264979109117012951084) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731143) (lf 1053965465624068192) (lf 7449731143) (lf 7449731143)) (node (lf 1071986469458690218) (lf 936849888300892192) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 85231410240267290920763402) (lf 918834388602028086) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 8412679167994082541622) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 117112149942421) (lf 7453151213295266594824) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 936859785516154954) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 872488965) (lf 3227925) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 116557293158484) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853765) (lf 8486529200181396406336) (lf 117111478853765) (lf 117111478853765)) (node (lf 8265136760400524181660) (lf 7453160222693544607756) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 385041) (lf 3293515) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 7527136358968959959068) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 1117004865827897420) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143526599) (lf 7305658333195195957270) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10537312403) (lf 100064886702087) (lf 10537312403) (lf 10537312403)) (node (lf 1532083) (lf 8486421102795223040044) (lf 1532083) (lf 1532083)) (node (lf 62128917192783) (lf 909801899371872264) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726093) (lf 8781415882289246978086) (lf 15906726093) (lf 15906726093))) (node (node (lf 8043618171440365453450) (lf 864793392365174842) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405495) (lf 1053942375879884854) (lf 106115691405495) (lf 106115691405495)) (node (lf 16577650839) (lf 7305604282303086018568) (lf 16577650839) (lf 16577650839)) (lf 1007723))) (node (node (node (lf 13221666949) (lf 3522845) (lf 13221666949) (lf 13221666949)) (node (lf 15369347237) (lf 1026940571136852058) (lf 15369347237) (lf 15369347237)) (node (lf 56630151012419) (lf 8265096218100487585864) (lf 56630151012419) (lf 56630151012419)) (node (lf 14967038159) (lf 7010510422517748121612) (lf 14967038159) (lf 14967038159))) (node (node (lf 1695903) (lf 3391835) (lf 1695903) (lf 1695903)) (node (lf 130303739076749) (lf 9150503880653881835548) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 9150611997831264501844) (lf 59928820162629) (lf 59928820162629)) (node (lf 843877) (lf 7453223280784909303834) (lf 843877) (lf 843877))) (node (node (lf 10671546515) (lf 963856091493089308) (lf 10671546515) (lf 10671546515)) (node (lf 34638307581975) (lf 9150593961442522431532) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322191048) (lf 101166881873968) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040911023) (lf 8781541983078813581350) (lf 16040911023) (lf 16040911023))) (node (node (lf 88521223348365) (lf 954868683447631936) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047702560) (lf 8265060181606887161914) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1745097) (lf 7453223270889304653832) (lf 1745097) (lf 1745097)) (lf 17248936159))) (node (node (node (lf 900799099506311300) (lf 3457325) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 1053967666190827620) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4899528773) (lf 9150593976835685220424) (lf 4899528773) (lf 4899528773)) (node (lf 123709890896033) (lf 6125012668180596998164) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11879456909) (lf 3359083) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 8486529180390187106332) (lf 11879702699) (lf 11879702699)) (node (lf 130305886822541) (lf 8634085152666482901082) (lf 130305886822541) (lf 130305886822541)) (node (lf 991305) (lf 855785094605422618) (lf 991305) (lf 991305))) (node (node (lf 10805747849) (lf 900814492534374444) (lf 10805747849) (lf 10805747849)) (node (lf 136902151184567) (lf 864791191529979958) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698586323) (lf 5903588682303826657288) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 909828291610361904) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805829783) (lf 954873081225707592) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 8634103149472806371386) (lf 1597507) (lf 1597507)) (node (lf 122610379350171) (lf 7231916385199915925512) (lf 122610379350171) (lf 122610379350171)) (lf 17249018049)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 112159515082828) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 8634031095177303195712) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241820701) (lf 8191246156226359771144) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293082253) (lf 3506497) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 774704905331245084) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 8412724216084984234060) (lf 1663051) (lf 1663051)) (node (lf 130307497681061) (lf 7674737328758622568468) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 12013756563) (lf 3506553) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 7379562415175108132908) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966989007) (lf 1035953266137808996) (lf 14966989007) (lf 14966989007)) (node (lf 1941613) (lf 6494001601647080685604) (lf 1941613) (lf 1941613))) (node (node (lf 87421711769747) (lf 963870384875814966) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362575917) (lf 8412697182392592056374) (lf 4362575917) (lf 4362575917)) (node (lf 990909030104334484) (lf 6493929528659879837704) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130775) (lf 7453376422963449479230) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 2483134469) (lf 3227927) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 1117009263874179083) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 1035933474928508992) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690001999) (lf 7010456379322219577356) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1187979) (lf 3178833) (lf 1187979) (lf 1187979)) (node (lf 33538124898317) (lf 9150449837458353291292) (lf 33538124898317) (lf 33538124898317)) (node (lf 129207314800843) (lf 9150548947436481200212) (lf 129207314800843) (lf 129207314800843)) (node (lf 135805726941351) (lf 882806692101259286) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14295474325) (lf 136348770959367) (lf 14295474325) (lf 14295474325)) (node (lf 12282388627) (lf 8634031084182186917932) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 101165405478938) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906480301) (lf 7453277330577507614758) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143888236557) (lf 954865384644313146) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575607) (lf 7822284280641524072506) (lf 12953575607) (lf 12953575607)) (node (lf 15101255893) (lf 6272613635771236352008) (lf 15101255893) (lf 15101255893)) (lf 1007709))) (node (node (node (lf 73735) (lf 3277089) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 1117012563415990362) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 8043744296414825070664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332689952801) (lf 828755799320117260) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1140957193) (lf 3539291) (lf 1140957193) (lf 1140957193)) (node (lf 1062944631225090188) (lf 8486457122796149047324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 9150639019429028773972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121016393) (lf 7010510430214329516058) (lf 8121016393) (lf 8121016393))) (node (node (lf 14429905047) (lf 1026906486007955484) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 9150611975841031946284) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229322158224) (lf 936845487368699952) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13577312605488510795824) (lf 828759099868315690) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 990879889489084556) (lf 1008911878707740736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691389105) (lf 9150539925943575281722) (lf 106115691389105) (lf 106115691389105)) (node (lf 2040033) (lf 7231871349203642138632) (lf 2040033) (lf 2040033)) (lf 16577847487))) (node (node (node (lf 352267) (lf 3424567) (lf 352267) (lf 352267)) (node (lf 3288653833) (lf 125351842578443) (lf 3288653833) (lf 3288653833)) (node (lf 4899528713) (lf 9150611991234194735176) (lf 4899528713) (lf 4899528713)) (node (lf 9445746397716005126304) (lf 6125039689778361270292) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 14026940553) (lf 3285391) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 9150620974244193681436) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132620) (lf 8634103167064992415834) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076801099) (lf 7453340374375221149722) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1220745) (lf 1008900883591462956) (lf 1220745) (lf 1220745)) (node (lf 1531963) (lf 8633977046484216512566) (lf 1531963) (lf 1531963)) (node (lf 14430134467) (lf 7231754255613330292744) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 7674755358550294872112) (lf 1859795) (lf 1859795))) (node (node (lf 12819095707) (lf 981894679258415176) (lf 12819095707) (lf 12819095707)) (node (lf 97322144410151951708749891) (lf 9150620990736868098106) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122610245001371) (lf 882806691161735176) (lf 122610245001371) (lf 122610245001371)) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p28997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f42158c087056111b6036846c82c301a40b040ad810602b2055c083015501de03380769f8302147e041b3810a06ca0d8c085036106de04281b688df01b4237446b80da11aa7fac4091fe93f960258fe4a1871fc43e750c18e761f3a85fcd970386360a85ec07d021606f40cb50bb8d2e00d2185c753061521de4838876a17321241084fc98ff23f22470c8e1037e06f471848e19c9e070c742486d80fe0e0414e886d11c2209483d8003012d42de0b88efaa16b05c40b28e96a13f3c540de8e96a0f701fc0f6838120f6065a424c07f10be216c47f892510d6212484f50b39d3605f47c350a78c6a429a841c1831f0d219e0c18efa907f07b40318357210520a61a48f24817b21a44338913124a20fc41480bd02a9190e1a48e8c88e301b423840bd8c8602f283dc29d109b41ec42650b18f960fba857cf4506ae3b0245cc8951171211e4918846a15b04240a950ab8062112a0fbc1f701b542a611a825ca0c7418c14e4fd3810e3f4a853c17d03b94296033804b00ed428e2f585e71fa920b641680bca11f018c84750a18aca3f5241cc8ff1071413e45388149167249445948ab810e0bdc06d44c78112131a415c0bd209e0552413c0bd104e20ac4918913102a22ac038800708b1132e04484caa13f0a740078196a13b1a6c12e48bf806e026a2a3c8bf0a8d20c641880bca137017c0aa509988561aaa84bc827017942560a4859e921b24ac4868776a1270dcc1b4489391fe224a848c3d1056a0c82847c10d03d601fc1c08357032e420c828884a900b005405e88050ffd4236470886c915f2254457508b905202f2844c03900be039c0de8071106a04aa843d07507b9421602f80df012e01c440cc8191041420e0868152852f0e0414b50818c1e15ac31d85eea07f01ac81f507f80fe0a5a83ec39f06220f72442c92b110941ee47f886aa0f321b44708824a0ef03dc1688320a0bf020c07b82d120bd41d648c889aa0e7091c1a7507185f209c2837c7c7122e24ac49447b18f0e159c30887b0901f203c465503f85f240fa2b0c5610cc5235e49588d6a0db0c6c1ea4897a0a221a2441c883126a225a48cc91b123120be41780bc918b24ac462506b827a0d32834c3d51027204c4414835906a249440b50678a42036a82cc0f320b1419614c9063817a201443348659246219240cc9131031418649a8882903f249440f4fd58eee1f1c7ea890aa0bf0144055505d924a219a82dc22107e9416604180470155415e41580bca0ab244c455505387fa169c22f504da09a02f2828c913107d413e41f891310554136416884102a520ee491883a8ffb01843fe504b91fe2132824c3d10421411e0f58152a087249442448a79246229a402c925105120061e88505042202f48218858836b02140da47fd821a02f4413882910561ff4400880510b2212441f8213033218ec0aa5045842204ac42d8863924a20d2157c087055d2026404886291f324ac47c42af86020aba0dcc085023206e2821c923104d41060358305207f08d4138490586ea1ed2406c06b060a08d41394497901a2412026c04d092d220604281b8902320444404241847e09043c247b18b1e232c3d8880f901e247a44bc89707ad40f60af836aa03b028428145a9a03a220a22ac79508aa16a281dc335069940e611d80349027204c44b50378cc61e2c2b288e5118e163a81ac23700a20972817c13d205d40ce1eb835b2063225c43dc93510f540be19b837d069940ae1bc902aa05b0cdc815c143069940a63c387b0a04f189c3e7490f921e1dda42ac855118f246c46348d591aa24d442850258f361f9a081c10307e9408e46e88eb11154086461901f926a235280ec9351229202e405887f06b5406e2f7877711b2246c48748cf926a233a80cc39107260d041565017848a0c0c156501586020aaa809c2ff05594046318873b087613e2807c6610ac3246448d88e48aaf155c0638560a01b1fbc3da500b8f1615942c65009803600c42225007847208dc1ca500587220e54801c087046e0c041565001877a0e4233bc4090ced3ffe04485230812132a652cca51ffe1b443728cb09fff32dc3698cae994b32ac65486d919493ff63708bfc8b7714a410285bb0cb5223e491888e9ff71fcc3e7484191fe21027fcc33706953fb63d28fec9fef03340698034847708e411d87849feb01b4291846a9fe714b406d4ff1822e161a7f7c62d09fd3fb60fd865a9fd70304067822a9fd31cfc3e74fe781aa08aa7f2c06701fa01da7f1c135049e00d233bc0890a46130a338c67d0cee1f3a334c6710cd21f3a28ec51d1fc5125e03380ff092e01da7f1c4910abd3f863e383d5125224ac44c4fdf84b6094c01a4fdd8e7e3f6e31a87ce9fb3184c3dc84a50e4a3f5e2f687c711aa3f5649a89269fa70c0c1574fd1847a0aaa384c7b90e4a129438448ef925623ba7e7c7b90c261ccc1628fcd8f8e21dc483892e9f971cfc7e4c62d0f9d3f1e3dc8613094a17ca7e2c60f0bdd15362a6855501b53f0e3c387910f613f0609081b29f7f1dfc3bd86cb0d8a0c1c1384fbd8f0e3eee3c987b0957b2af41cc83a115612af655e839d17853086610839f16813ee61d083a316453ede55e839f153d3ed62bc857b00693ece3dd832f074e0e641c14fb18c1e1ee431d856b0bd93ebe395861909b93eb618b872d05893eae29d853f1945) (ReplayFast.packedGroup 6 0x1faa1dac04700ee153c05643af81aa08ac79f82fd00fe0ebc298848d1c1e0ed4713448d8cba0bf482c8047056a0b5403b80ad053211cc266862d10de13e4460848d0a8a14342848fa6875f3cfc7d08e231cde0ebc1c0816b03060b541b290af07262dba1f3c31d07ce399c82c8e028a6301fc7358e73076b0e040f6850d20c50ebe71190591cdd0a3679f8d4d1dca353c79a8fb91bc620a472d803701be0ebc17d83b50a623c1c0f2888f11220ca40828f59090e01c44928815102e206c15f82c1051a211c40f885f032e066c04c82130222184c32f8fd691233cfc7728fb91bc620a472d85311e0e07941da80df006e017c03e8891020a3d642438071102a205c40d88b1103e217c04c85330425224679f83af0a32223e1ef8f448a633cfc1d783e50202146617d8328876b06fc0e18f071d1a05e47a243af9f72378c4148e5b01be00dc79a8ee51e7e3d3c177838103da0ed487a8849103a205404b809900e20ad42668473090e3d641d781051e0e3ebc10983d10cba0c8406c8558875f3ee46f18f351e9e0bbc4148e5b01be0ed401b8ee521ea2054038881d0132025c15a90fd1d1a121c7ac8473099a07b402f807d1e7e040428c80d90a0a0c844168893075d1466080855a876b3b947a781ed1e6a0e041778fb91bc620a472d80df006e017c03e8f3f037606fc0e18f071d1a0404447807108e60a1c79283b50a320c8415a82d305364174846908b104a141445f84cd0a623d6433885588a333b9472d8f3f037e3c1c1f38f44876b3d3c0f6838105de017c28c817902c642bc1da45199e9e07b41c082ef00fa2244449904320ba20b414e8519001e17940ce488f837e3c1c08081c31d1a06ec7a781ed07020bbc06f805f00fa20544238865111e22c414e829b001e0ad40ce85e50a320c841d7c3d107ce0ebc0b190ae8a33141408080d505fa3d7428685191eb23d6c3398fed045643ae3f987e690533ee46f18f3f01ee20a417d828721d63c92414d0fb1e6a3b947a790f71dca3cd47a790fb1f72378c7a290fd1d1a0a1c41450fd821643d484250fb9e7e3ee46f181bb20be0a1c79250f9840e0f3a87bc003000a24b287ac38105de211c43290f3001e0a72879c38103da065a7e2c33d0729212e0cb8fc510952dbe38c8b6ea1e30eec06d50ef85a61c6c3c0834ca1db0bec07e90eb85a20c927f9c2071fe542e6348871a9f5f079485c4f3f9e7e3ebc7bb485b8426026440f885aa1d3101c2244ff386123fca873c68b0e35439641b882089233e5c2488f90a1c70594760403f857a00fa870c15321a7434c09550df88921cec7f74f3f83123ebc79f82831bf543764208014a1b70b5c3e750d9a0c2244286bc5b108d5435611d825ca1a720ec41945479162151a865d0cb079d3ebe1408faea1a30cdc1ca50cf8fe60fd2426c197109a0a72866c3cf0f4a432e18487e4a1930fe422d50c589e602ba742ce4f11c2431474250c7807a070c04b50c5807a025a85ec0af0c6a0772856c1871c05425e285850d212d426e39b87cea12f38943f18e26a1131cec7ed4faf9f723eba469c8d30eed4216419812aa0f7025c0028298a0a7025c7f1c8211f8b20dc095422fa03e18f42f6403f807e08bc04b907905313ee60c48f449f6f1f1c45083d69f5f0a246f14407880e10143c24fad8c5a430a49ac7f10f4a19243f2493383860db2498c8e90cc1218645e89288767218444983b286db042c496436586ca1df41b640bd83e602f23fec1ef0ff921b6177886c925f05047f1492d85de41ea14bc07f052d24ae2889052924f042c844492580f64212491c1e72159246e0f3909a917f01ec45f407180be01c2385c7b70e151c1e3db87068e0b1edc38245f18f7217c22f6c7b90bd91a763c4869c832f01f40cb409b80f6026a14cc07f0531066603e8198833b01f40ce445b80ca116a04bc07b012d12b604084ac88b3019422c445f80ca117a22ec06508b9066e03e819a84d7018c135415580c205520a9c06102a512ae04084aa895f0204257409980f6026204ec07b0139244e29e8fae8b231e2c2c845938f16164a2c7c78b0b1d0a7603f829c87071eec1c145f38f7217ca2f7c7b90bdd243e3dc8fc4870f1eec1c343858f760e122c6c78b0b190a6e03f829a920f3ee47db4901873e3eb247fc91b121d234648d88d090ff246c43f48f1923623c2475c92b124d21ce495887290a724ac42948039226200a41bc913106d22c649190968ff7248c3fd48a3924622c2450c8a311412236451888c90f3228c43c48579146215a474c8eb11d1237647588dc91a723ac46948cb91d6232a45ec8eb11790ffe48383fe91fb241c47e48bb920e22ea479c90711e5201e49a880691ef24d447b4895912a2402460c8951181217e47f885e8fff24943ff47c792661f1a494c9310f8d249e49487c69223249c3e3490b925e1f1a452c92d0f8d1dde4888776900f242c3bb43ff914a0ffa00ac8070029200e40180148fff1ffc00a47fb8ff600521d7c38103da0bbc1d75047821a0184823508183ca42f2838c06b20e1405e3dc9080a02b021c80b5013810e404a28ec087202903fe07f851c8987022426140b1810602c2057c083015d09c60358270898b022426244c98112132213cc06b04f109d6035827484e701ac139427780d609da159c08705650aae04382aa855b021c1564fd1810e)) (q (ReplayFast.packedGroup 6 0x380a1f3c23107ce18f20c1c16d030618f61188e0f1b520e0441f889705390f9e7339059056a0a644348f8707ce3b022ddcd97037a372a2b4ceaf037a39d2298ce9b037a3c6201fc28d050600fa28cc335069500fe01f8df10a0b06247b5449180d2080c06d448d8f4a1fc432487e888af00dc24184d900e2206404c403f807e1066141828c81ff1cdc38d40bd8e6e3f6a01fc28d1e7e03fc01f8db901fa0bec05e832885db1c6c4b241e590ce3b4205ec3df1df500fe1768231007e030c07e80f7020204146c18dcb1c4606fc0f280bd1b52380c0b3835d1b2e0dfc085884c817b079417d82ed046201fc031810d109a0dfc05e83cf06a6411c4209097105902f61ef8e02807f00fc05e42bf9b52380c108c16706ba365c1bf829d10d6412c840816d1b9502f605e8e0282f30ffc0bc90be817b0f7c28c4041857e0c8201fc2fb017a022c20c8041040605c422b816503b600fc0f28f14807f0bb401f8067046201fc0318f2d1e2a123442c821107a20c8415a90ef0532259482e80db0a0a422a246c8650ad1115e0b8848c80831064176823100c6115c020848d007e14c41038ec11e5a3f9478a82ed00fe1242298c08b0832018c11882ed08ae0104246803f00ce0bec298817f03b616ea298c45705f60bb4118807f00c6036c28288b12116216482e829d05320dfc15a85310642412475745bb92ca3cb487783248a671a2c352448d837e3c52020c08b05f601fc1ef817d0642238415a829910d64174846885f211620947428097013a084c01e80410a663a740268ea28833060c1f282fb05da08c40bb8321056a0a648468825218e3a5a0cdc1c302ee3a5a05ec2ed0462106405e819b1c9e07940b288e11c62042c426837f1cce0d7610182fb07be0d741e7419b8406019c17d82ed046201fc031808302e2036c2828f1503ca066c417882d0376423442f821121220a6205ec2ed0462018c22b848d1c6e399c08682fb00fe0f7c19082b5053221a4828904706a605f4470884d017a0dfc87c8e70891b115c0c4848d1d82020c03382fb05da08c403f8063021a21341bf8531040e3e6405e856985320ad4192453185da01fc03180db0a0a415c828904706a614c478a448d83121232248cf990ffa142c28a84908a63036c40083ce891b3c540de817f1d2d02f6435904b021a02f40cc445783ca07ac757441982d610640dd83ff03063b021ffc1f907ca0bec176823103d60434426837f079e0d4c1ff9046883307e417d81831d820bb4118806303d6066c73343ff907a0c8482e82bf856a0a620cdc06700fe020c82c80db056a141483240ff851a0bb4118807f00c63cfc07f80fd01ee04040828db91c1e372c6c188291c460e040df8849109a0a7487a82130006417440e908b0a66026207fc28d1e7e03fc77f8db9045e066c72288671da207a46a18d4105da08c403f806306ae044473e803d038e248c084883d1086210400a881f10c64174404882d20f60264096826b057e0b0430e84190ad21a1c22b83ff1215066e11788671da2075c0cd8ed71df6011c16890a7015d066e1ab81d70376066c1d8c0631246010c08490d283af0bb41189059056a0a64434905103ae08be85b8ea883af018c1ab8923033739f4088c17d1df503fe14682ed046201fc03180ff03ae20a41d783b11a6e34e47078dcb070224b443690f510920a740018111057e0b0440e821310d6417404c86192096422c488822f03350ec624682311266423c1d843af81160bb411881bf11c2372c78c8381053a21a4828883f02ca3aba0ebc2310a1a075c7078933211e0eba0ebd083046224cc84781d68a1b022c176823103860ed470790bf07020a744349051107e058c6d443b5a1060bb41188381053a21a4828883f03af05ac0bb8e7481ff0a34176823100fe018c79f80ff03ae20a41da8e0f1b06372c1c0908f0106212414e8da9042621ac82e80690cba412c845819b0a0a179431e8e25040a16ec06d8e1b05fa145c71343b5851a0ed4246c1891f0d0ed6118892d211e042c1d8d0b51cea05f476041d781fe0a3411881d71c1e24b4847810b075f36a40b18d9683af03fc146823103ae39ac496908f021638dc0b28e3083af03fc1468183075e075c0fbcf87046224b40858e9681ff3cfc14682ed046203fc0fb848d05da08c41da832904620bb40dd9059056a0a64435889310520f441d88f19037a42ca1d8c2ed07020ec20fbc0ff03760a34176823100fe018c1d78e0f1b060e040f68083053a21a482e9051211620fc2828da900d207da1d7c28d05da08c41d78e6b07020a744349051107e05ac71b43af85da08c482c82b5053221a4828816b03063e1c41f8ec081ff06ec14682ed04623cfc1d780ff091b383c6e58381037a0a746cb886920a220fc6d481671c0503fe176823100c6123407f83b58ce639aa07fc82905fa06ec03f905f20b20ed415a82d501fe0a641c98719009a4174356908b0a1a0e047d185171f3d143660086e917ed123617e82ed0462018c24685311cdd123641482fd03760bb4118807f00c6416415a82d505320e4c38c886920ba4144845867d091a1432414c1ed03ca3c62286c50d1f460e04600853717dd19f67d08f1b107e06f476381651d4519ce470838102ca0a7471b854590d20f9e828883e875f3cfc176823100c60f9c1d78f3f05fa0354115867d0ce6) (ReplayFast.packedGroup 6 0x3ef284bc089010e1c9c3989097135942b62af84fe938b058c01480c902ce39c40b089a512b227144ee50a78112021484fc57d0c1122fe01b881980e2206445f4e9384363a4a84bc1d9135140ce1cc9032a123020c042862f043a077a819c793065e0e9c8194e93827a076a4c7c98f129239c6041808502d205bc0ed498f931e00a40648161029a05d474985cf13a21e4c3f9816902de40a448a887b211e39c41ad508f865a0d32841c6f31399420606580bf064941ee2b388939126229273dce370b1938fe73d81c71c7d38be0de81bf1c5d3a4e4db898f005203240b080cb079e3a4c4e250798afa19443054e9383760324014816101960f3c05f848d0455398e77b8e6303863a4a4e2c08320f23c441d389c49e23398c0df8f10938b41e4041848d138a083472481c302d23a0283cc0851d963bdc10683a7091a271283ac2ff047a09ca824c101209208d483887ab05f20c841f28335069a058c1b4504985f24122832c053015d418e3938291122241841c14243848609143c2504f8f0a09141ca482f80fe0b944175049846a09ca81bc1050ab93b8677284d51dc13fb607180ed1aed3f5e0ff838b036107ee08081fb01b53ee617b82cb1f5f08dc155401383f2004a7d1c6eb0dca320a7d0c6d90dbe1b4c63e48e18afa23827cfc6830d393cfe79f80db010a0e527ccc7871f0f3ef41cf906e9ee70e7c18b8fe0881b103422c4f5b8e3a1cdc2614835825620d403842f18bd212aa14ec2b9012e41e483f419583d604340cb401385f60f3a004c5130e020bc407284d30132207443288a3095a12bc00480130b76065414e4f5991d224a279fc0870602036a79acfff0cee1cdc38b4f2d8c520782795c11f110120ae030882a9e37016401a4f198fe21f9278ac69307671eac3c2426b85de08c41ab83b304d5116e28b86b108b53c362da8f0783fa04640b0444d8a46113276bc1ff07160c041e74ed187161472763c6170cc2238c46284770b253b061d2828b071d3abe2df85c508890cae07b80ae86470cac0628322876f0edc19e838e9d5318d405481e29d4719fc2ee855a9d3b1f1481b4e9b8aca163a74bc37d20d53a3631587ce9d0b18ac3394e7d8afa181273ac113036139ce21886a49ce30e941f8444d881211b2221c443003e1132737c0f9015d39ae02984eb1c9f100c2224e458f021aaa71bc8cb125138c630786629c4f15dc2cf4e2584ae0d3a6d4c337069d353e1bc83509a9b10ec2cf4d4382be1eb42de4d398f5a0da269bc90b11fa1c2a5fbc77f0d4e1a9402c840508892fbe21d86aa96df1a2c38a49338c4e12ec301492d8c522382472c8e30cc123860d4860491831a3c01a48979196247c8144893918e163a448c13d069d223e47188e5118a21be48c858f0ed640a20a3c1470b3d21b6347868d006921ae47b891090d3163c2c68125082a078c28182090a5e1992433c5770c05217e31187ce8c9f184432748598f2240a410fd07507ad085e10f821701b521360a4834e86130c243ac4849854a1c5a421c18103b920a63e387672051209645d88da90130cdc1c7480186061ff611b82ac8d7b1f841c846b787421a6610681cc8d0f405c46c867d923240a2339c7f90f9d19c61e085270eb1193e2b385f28c7b1e943f645bb8102144c45845af8c4e18222b4c401091611aa298c053015914360e380968a0b1a4438a449b8c5e078a20cc03b08f2116c206d04f00e10ffe02380ac87d30bf4290875887cf0214325864701b6008c0d943b58c9e0ec62be8602875f07f408c81b086a71cfc28042d58bfa3f0215fc11f066e06c2146c161042216bc301427b83e20d5c0a9422f8afa188c3228602842316cc0b041f7822607d40e881b083cb097419c834c83b31cd487341d7836206d40908602833719e43e741838d3242ea0bcc6b70d7a1e12088c08303c103be3ec87ce816718d405740438f4e1f92020c40d08161e1201fcf3f051a00fc06e804101de37c407380eb01be3c347b98e6104f63cac82f8051008602ca077c0410a0902de20384448083106402040b383b202cc05ac3eb0f9d02ce338832906560364054855c808300fc1468f3f008236e405a80b31dfe43b413e8ed68167044405980b59c8a03840f240b39cfa03744338ed103ae06ec2988ed7045e0d5c1d84041807e03741468f3f0306010405980b51b0603846e58e0302ce05e46d440b582fa05dc05a40b3808202cc70182fb07be41dc13e8dd6816705f4876827d1e59010e16a90c4808308c405b80dd0082010c85f8d8301c2372c1ff82be8087010c05980b59cce038478a40b3808605ac06e8e6703360ffc760404385f603741ef8328808307dc6cb90ad0b76380c05b80b5016642b46e580ef1c46042c118884d06fe0bec03183df042241dc6d48dd70762010c1a983cf01ae081c712804120a2200c0aa83f70b42169c70d848f08d5010605b80dd10d201020fbc0dd008e06140c48f1500ee03bc24d8f968307060c0fb828d007e02dc1d783b51c050ebe0be8f87211e438a0c1c28d007e07dc1f48e03016e04940c183af037605941f343e9816e05f41dac1670c790db61f487ce83070ed40c18e0283ef0a34118803f016e14341b6818903ed14c6023905f05a242f21b6ce0f06da365a286c2310a1a14c41c0829d10d2414441f85690b7605c484f450d837614340c183e702d6))) (q (q (ReplayFast.packedGroup 6 0x76438d86810d2209e401f822f0e6602547ea8e3d0bd6284e52e86e514ad08be1178a0f1faa159c5094e418842390287bc60d0f9a0cbc3c9839b0f0e1eec044808712ba28b487b862714aa159c0c9911914d6076438d8a650d021cc47ea5119865e0e6c39390d8a1ef0de44ae8a17012a28b40448083005a006404380851cbe38f414890f703b22994853c44b084239927ddc2911ed712947b547778eee232c2c64e8191961dda26cd1111d020de48538fbb09b1445e2528fb09cf302240438e789f77222c1cd87870f760224043910112b2183c7dd891711d639e6393873112ca07644b044d99d261362731c63509fd13661bc90a712a6185c73c88cb11d2398c26c82090fe60cbc1cd87870f76022404383f1074a296c4b281d9222e258226cc6170112020c04286650cc614bc31c860712b2159c2c6841509f613644a74e6392a6185c73c88e911961e4c1cd87870f76398c31390f5129d398e3e587cd12a6185c32e80890106256431b85670b1a105427e852f0cca1984104863b07e2255c1d28e629d27020c0428e92a14f0e6c3c387bb212e251c880899d0c2e24a446588e90c2e020c04291190412077c0ed8629214d446630b8089010619943318639223218d43148999134a159c26c858ca233185c0448083010a078430390a7824a429a88bc73120dd42c68588095061a0b1a88ac0951c793a0630d911107361e1c3dd8e81222a1e4c814891711d61cb43988a80a22b186c3c39097135223ac48b90290f221bac4d085cd1329444e348874d0e393a06044808703b2186c1cd87870f763a047de8917130623aa740c6f3136139e61cd87870f76247c4948fbd212d38b67408e79037e38b226cc4d9099e399a888c6f3130d443e30f8793221b1eec885c78721dd442628084ff0a9e1122883c42f0abd44163108615142540ce04180870e7a40ca881c6f30dda2a02880c083010a43fe31990fd82920782862c083010a431287dc623218d29d637086ed14e943de306839b0f761e1c4d689910f26189c50e90f58e6643be33e88a49d1f020c0438e5d03863a3a876c6f314b9439e39b8ffaa1c7253c0c98a12a1b30a4469e50c7811202143238606932326444b250c58c5e08840ef486f8c2e1e1c49488a5119621ba837d06f1f7508be04480870e4e1cc411750bf894a17b2853c58f0ace2692445c089010a18944454eef874a1232738c5670b1d38be3dd8e36931f1a0c14884a50e15222e2bb86088ec31f340ef45b785223bba0a6ce2f0192263c738814d214e1fcc0148161138a1e943dd85cf12da26d4530839d065e18540c983851116223446e85b70ec21dac3cb85ef151618e43f2874d15262a5c39087c68b6f263c8538e71029a032401481610b9e25b41ce89b5065e27142db8a60a17b1fcc3f44ef78c7217ba717d0a7029a39c44c780290192058406583cf1dee38bc1be896c9def173c4b68085138a29840c98ef69c5f05b40b38e2ea14f05344c780290192058485385cf136a0e9c4f950a7874a00a406481610fe6429a69ec7bb010e02141c38d3d21b1222647e8888a16f2a5c176c6e91509053617680c9005205840a683a50f96429e3d285b30fd1423e1d38998a0f31e04365506381060b7405f8328a067095c16f4f118dca2582741c29110d721ac383414d9ce2053437989689cc725a44a3832f0f76032c0448087005602141cd872d14b61f1c4b2888d0e361a441c2868104f23f5401f89c50bd6256252dc7bb0736418a0a6c16902990d7648584970ebd08be50e81d9143105364c782ed045e0d740a649918326296a0a6c0290192398c0b089c50c1a05341ce87870f7623ac3e3887d111a0e140c989911349398e1bc908e938b0224042907886bb0bb44c7822f138a0d740a6832f1c9538fe3c0834e930738fc547872d130538fe3908727130d0d763e680890106021c84b897105ba0b7c1ae89b121de1c844d649c5938a1f2c0b3816382c60fc24e2ce2f02da020c0428e6293231e4c1ad480b8f76418a15dc2bb0e521c8c54742bb94f21c84540422f85da39c44c780cb01920f3c117894713220e7430687870f76020c04282bb11d622641eb82091c5e059c7888ef685771f340418087212e25c416f82570dda26a2117c2ed0c1a1f343c38e71131e1eec0a68083010e0cbc3c9822f12960e641ad887d10fe2214475889b1f660f5418682bb05ba250a117c0c901960f3c738898f0052058405f80890106202c4e2822f045638bc0b38f11010a3bda717c083010a38bc71f49c5938a40ca405c39d0f260cbc2dbc14d10150bb6853817502de05a4738898f05da42f44a342ed931e032401481610b6e429c0ba816f02d2170c738814d217a0bb22dbc029019205842d981750b6e05a4738814d0fe6423c85b8e83128d42de4c7816902ea429c0b790bca14f00a406481610b6e05a42d990a7131e05344d290330fe60cbc741ce4b074a1fa2725c793216d38be7178e830386392a819c98f1ce225641ce89a50f260cbc0a680cb0192020c1e789dd074e40cc1ad8e2f070a3b36442887c85db1e4c19787870f76022404389531296159c3088399074e0d6c43e8885121a23ac7d986810e3e1bec1764e3f9c7e3b3285ec1932177020c0428ecb1c7a071c73c50b786b640a44088920a16b3f941fa480b83260e144058886a16708c43fd50af923e) (ReplayFast.packedGroup 6 0xae441181970006003c14e4823909e412c8468823052e001404b429d85ca0a721f0c3e1071d390620887848967189c25983b49c6703cc03b4d45918e226a10bc217146934f648588fd0e0929ae47e88da91ab18543dc832f0326406a0e6c5ef11aa073252bc7a30fc929563d68784946b18bc33f4a2986e640ea50ec7a7077e42f2226c57d0c0611342de458b8ee6162c34e49a9874626a250bc4bb0a01283e34486a4935b1a9c35280591c9d26a6399809509c3242c45d84e0934f0cec09c834e934b1864430891293431d143428704933b1cfc05482dc9333109c21c8034932b006c85549918e620e7c12583110591263e02980b092c3022404390b892bb3cbc7a287011e9525661bc895912ba04a44b086f312cb1b745454961950e1b8454b495d92b2257454386e10f362a5a4aec6f312b21b743cd8a8a92b31e8c01f83790252256454b86ed20662a024acc6f306f204a401f89478dd224de8198a8490af1e7409447478106021410d81da807f00fc2f5c2bd2106274226cc22707e100fe26c85df007d02360448083005a006486f84fa807f1364862808d007e0de44c5896d0bd618b43a390c714c11d1e4c58a970e5a0e6c862896d065e064c30a874721b22a4a3a3c62d0ff2426a2f5c083010a288c04a90fb0e8e298226cc03f057a0de4046832f09b217ac4458a611316020c042885721fe25b242bca230106021404a8747832638f22f5ca73019a02fc04480830c6217ac54987370a02441c27f45eb91162984307898b0e4e0a44318888b14c20e6c04180851a7a064c87e896c89b300fc15e898b073629cc046832f0f760de4520878b0c2e13642f58a970e5a242c47e874715260a4452d83a50fe6215c54587a30fce1d0c38386810d062a1439d8a9714e6033405f89371ce6157a49bc0890106021c27e84a9086214fc50548578f2e1a147ea47478112021c39b871b0d021a447ea8797151517ae04480850ac6159c2d78a6089b3136406680bf0ab9173e3538781069513661bc803f057a262c5398a9714462904044802d0032021c29e84a915260764542844b08423e32254c2911ed9128e392898e8667022404286290c0d0cc61fe8804858300ac13842bd8fee0de43cd87b482531fdc3da4091812a0a4472f408d807e1eec1bc8089010a26d44b8839b212e02344d38091134a222c4ce878b0c2e24a446589c5134204a474d8639024a182c147c783069904a63dd90970736185c3c589291196020c0428565039e08242c7812503b6251c0de90ba8123020c0428091128e43fc09441cf9eb2198a094c091128e269c3078971212e0e6c3fb87bb010602144ce878b025226840e781e1024a38dc74d41cf934e268431d899d0ace1e2c3e6863513321ed404480870ef21c6c7ec89ac825326744d380cd017e00b400c85cb132a04a431a89990ab2111429c841b1f1904a63c5860f212e0e6c3dd8083010a0784092907a8123064c2e789a70c1e17944b8909707361eec06680c9010a196c4d090170c7623746a28928811b00fc4da83790122174c8628947032625c40448083005a00640438085133a02343168999012a38ec14889ad03b226a42258e40811b1fdc862894703260af44b8403f86f2053488884d91d2600fc4a389a705820234048d0fb134902364ce861f212e24dc1cd87870f76020c03c8087010a064c2b387c71222215c80f88f70c9e17bc0468999012a128c71d8e33039e07341478129024e4374491408d8a22064c4ce861f212e24dc1cd808300f2021c042862d136226444d68291095238ec7528d3d011a02440f9877506660cc438387ff0e8e422a160c7f9111618ac4d28193057b020c04380851dda38f41488095135a426c4cc403f829a0de488884d91d2600fc44585eb057a0b047428a5485831e1c0658083010e00ac042861503260cbc1cd87bb1dda38f475382c10f8e22341c2835704e23b7215ed11109b205341bc8e93007e17ac197839b0f0e1eec04180850e3e1f244ac861503261f1c69e8e3d1d4e223415c82bd070a3bcc76a83a506ae0fc48248edc92b3136401f888b0baa29522f5c88b12ba1fcc4ac8e8d06f2022404385eb129e1bb44b081d91f7625922f5c73b04f33c444b4422f844e0fd201fd11109b23a4c11785eb007e283c5168a170c2a09e250bc2910e4e0cbc1cd8a1d1a79283e1cd8727221d00fe88884d906f23a4c11785eb007e29ac50790e7142d283e5168089010e29ac0ec8a65010600b400c84cd012a429a01fd11109b20de4749822f0bd6020c042803f146a264450780951c7a28760c98279a18e28a201fd11109b23a4c11785eb07361eec30f803f0f261e1c4c190ee807f444426c83791d2608bc2f5861f132200fc38f82789433287c3728a1884f3187c13c403f8112021c042871b0efe182401f49918112021c0ec8083005a00644c845eb92ba17ac4a949918e6e44222f5c5eb0c22431c4ac45eb9cf209e63c9839b221908be1bc911109b23a4c044808721ee188c316822f052209e44ac8f6b129d09e6197878705221c9c306839b0f76296c3e38d3d074a21e485890e2845f444426c83791d2643dc31686230c1a1f34197879307361e1c3dd803f0112021c73c895312b225942b3871b0d023f5201fc32f07361eec0418085007e28744c89114807f1e4c3c380cb0112020c043802b010a)) (q (ReplayFast.packedGroup 6 0x1f3a726c5870f09387e1ee86651c3b23a444f467b80ce364433d90c71c0919ee23980d3018219ec2af4153807a01ec08481e71b2e0384410881d20a2200c458826702a519ee33d806700d20bd4092818a89e3034c06084f10ab5364623f819a8e93009c00b84f51b211b360f985a702a9066e366806d0e92061c0cd4dc9862e0e7c1ee44ed890a13b20cdc6cd03363722709c4ef0ab13726035806d05063c120cdcdc90335369632e8da48337066c7dd86cc9b93121c3664d918b3211124adc62709fd15066d2895a83371b340cd828301a6030423985590d9a01b417a806b0a82396427884851ea11506034806d00d63adc08480d30182156426680e70072365c2a088210b12414448d85a11daa178a29ac1c71fc6365a0cdc19b08e613be33a8d9083370bd4092849b0336177c37b896a8337033c0dd802300da0bd43668dc90a6a06cc31181c708e6066c27784851cd937260dd80c1002e02b431684731b21369632f82689b2f071c6cb4d9b80fe08c43ff4d99807a365e070809890b7071c42d46cd8d9a36562ef86f70dea2a526c5c0e10a811b36239901b0d9929c635287b38efe167a366c06700da38040c38dc908e6009c00b8e1d14e2197c36687b30bb2364c2248e9321611b36033806d1c3a38040c38dc914e2197c3664d818e9a1b3a538ced504d21b3653886f114d90bd6036806705ea1b346c08d8b030236526c0c6cd05ea01b40338d809b2701b40338895912a384c2408e1c9b0336047004d918cf21f3c06980c109e6156a6c5c067030211dc6c94d8988e6034c060855a925701a40338da508ea36aa44ac47b112917a623b8da489db121c7d242f585ea366c276847f00ce11cc0138017088a166c06980c100d2362485e85a71b32156475785d30dee293a276cd910302387c17a8d9b1b2211fc03384cd0a2a033c035806900ba008c6cc8d891b1a13b427184f11b2e0ff435a892b115222cc25585e50bd2362c0d98e43830e078a70fc47b1b3701b40338d9b1c3e3a7c2438d949c3f06046c84e1b85223eca6d9c06d00d21dfc3bc85bc9b3711cc6cd86751b65366e239901a9b23366c23984ef1b22066c80d4db389de066a6cdc0671b3636cc23f8e049b6711ec6cdc06700da38042438f929b2311cc17a806d004e005c3e687cb0b32111431684ed0c4e13a48718d9108fe3a547c98f911df217a40bd8a530cbe3c4a6c8c0670f9a009c00b8599088a1f2c31390e309d213b43168e051b22380c6d985e902f6294c32f8dc29a9b1e0c3be85bc93b3083433244ef81a60304277855a927b2a5418b89f08e97292c4ec831712f50bd617a8d4d00ce366c3a5866b0302381a3a5cd4d1b361d2c033847b1279385e3d38f269bc318447384d9b890a0bd46a6847300da366c33586670cda06042ea8a3121563e326d3c027002e112439d84449b3701b423f81811f2928c601380170892430422242f58e9628c46a6847f1daa019c17a81811b0311dc6ff42f594e211cc2cd85e30dbe0bd23a5cd4d00da019c0c0874b1c01353603680671a9a36546c084871d3d36066a6806d1d4211cc06980c10cd6157a6a6c47f1a990bd63758a6705ea298a6a6c0671b3636043358d4c9b03019c239901b1a9b42f46cc4a3188e6034c06080670cba09a43668a310abe3662456c8ad20aa210482b800b02a928c632e86cd00da019c51881811c0128c60c0847300ce1b34134806b1bba3b54013801708ee1ad46ff859b0bc6112417a8ec7146134d634486a69a6725ac10689f0927b0604702489588ee385a366c6cd03022252366c47f00da01ac1418e8a8d931b343bc86c8912b11fc3a5c06d0e9301ac1418f4284d301b4033847b04d215b62438e0084d3121c1344541838e436229ac5351d9e070c7264535838e06f472144558aea18c46a642f58f523a4a179c4bb0e2909a629f853908f6019c0368e1f127a34cc0358de11a6a01a46d385350a8211cc76a80d3019e01740138181030e36546e4810903ce0bd42d085e30cb617942bb86250b3e0bcc8269057211620c41aa83571166225470687e31c421d243a586f90d0a09a422a856d100612ac01e8e1b1b0213ac26242f380d601b403382f31bc10bd6033806d00d2369c0f3810900d6378441582f385ea0bcc71087e31c19439639f80a90a0542563199094a1c7033c0118fdb0365437e31287cea1bb0d5c8264d759aea35dc0e18dac9aeb071c0de8d74a1b30264872812c927720ac2e1893aa18f01b4033847b1c0142f6036806708f6365285dc6170cc542e6036806708f63722858c6e314cd42ae23e84831f15429e39481ce86ef1e841bb8128a1371cf43e7441987f2106284bca3104ca266a83dca4904ca267a80dc0d30182157a806c629035207727ddc06d00d611fc1418f549eeb3dd46de82811b813dd614182891e013dae31487ce9b1f363c1418e889e4f01ac03483c5067a0dba6ecc06b00ce3dac79382831bb13dae035806704fa0a1c6f24f4b8f364032788c73d04ae3bce722834a9ddb01ac034833506d53b563cd8ea586fa4032749c06d00d63a3634486ca91a701b40338e0104fe3dd222ac79511a61152742c06b00d20efc1b24459903622b423e8459000e01c273cd03107ad11b67fb846c9c9f1a4438e484f8e9e1a4436248238806130a2fec7a70fcd0a762fe8880832f0904138400f8702) (ReplayFast.packedGroup 6 0x2b3e3d290ea946308d413a4a158d161cd4353493b9eb61c5a495c78306d5248e19b83909167149c18187110eb1216e3288e7c90571fc43f446758c2219d23ffc6e50db22fd23a4c4211f3d19ee33d87490e561ca465347498cf6348c3978cb28cf71c843928723195119e659f872d19b919d630f861d159d19b637386db0de234822f4c7ab0d121b122acc6f30dba32122a0c6f50de631fa29ac6d10dce1b9464244f198fe3e8463c429d82420a721ffc0f307fd139e11b825c899f15dc3024453840239d21fdc785080e0db634a803485eb0fec26784aa85cf08f4809404380860f3a133c37d0f6908b639b869709721c520cdc07d021a07ac40240b980d2019c05c867b033608b423f81871b3908b60cd847f0412365405c819b05ea049423980d3018201a40338027002e099c6b981c705ce15641168dab088a15042cc81e285cf0bd405c806900ce099c6b981c704123654092847301a6030413485410abe36aa134c63503c5099e03380b900d2066c133847b1b55099e033806908e613c42f4422d80d224ac23c847d1d890656318859e82a71cec7d6412d8c22159c2c640bb8f463a4a05cc19b05ea19ec6c880b902a611ec239818701a2019c0138017025a112422385990baa170c26680bb032a099c7118dcd1b0a13dc11680ed04d108b608480d100ce08b4134cdfd06da41dc6ec422d83ce0ff4287808101a6033c033805d05ce3a7c22985a7116608b4714426788e6061c0968027002e11242ea85c30176065422384cd0212034c067806700ba13c46c18d770102143c1fe867503ce35ec07682e71d3e114c2d388b31b0e08b611684aa832b01ac0338de509e235e205dc01708e6009c22384cd08921624084806b00ce00f405d8d8b1b7902ee00b8473004e111c26680d30182019c02e80bb0abe3732096c187021211cc035806700ba009c00b819500f600f41348e231bca373428783fd03ce071c07080bb099a11142c485d50bb204b46d3883310761fec133892284d3065423981871cda133421d867504d111467ac866484d300f4084806b00ce09a429a8dbc84d300f4045810908e6019c02e80bb1b82372c7f682e70a1e0ff422881f303d607c46e78dad1b8a19ac76a85e30b42139c454826889cf019c02e8023103e366c04c8dbf03763f5a228c05d017600f4045807b0212019c011904d08a60d5c40f8d9b1b8a02646df81bb1fae35d205dc03d00f604240f380e10176365a0cac187021211cc06980cf00d6019c02e819509e239b46c18d771af21334040850f07fa079c33a8d7b01da0b9c74f84530b42169c4598d87095619ac116c5e50cb506562398187021201ac0338e231bca37346c2850f07fa079c0ca8dfd045a055442288af04d31ad422f422d80ce030400b85a10b4e38a41168ed50bc610ec05782d11bb108b63a485d50cd90656239874903ce019c711850f010201ac6f2810900ba03b41738e9f209a16842d383571c5238440ca85d50fe228c20cac7490182005c76a85e30fb610ec84d80ae82a702e46c8867b030e0bd4084819b024a11cc06980c100d6019c0138017032a054c22284c30b1216642ea85c304d237946e681e708a237f411682e701da361405681dd0bfe38a428a85a7127511460a9801708e602e4013844701a6131422285d50b8609a434587350b3206546c8867b01a2019c1b684e71b0a41dc35342698336114450a8a110b4e09a2273c01708e602e4013815301a611142ea8589098606546c8867b030e066c17a8067045a19e4228c5390a7629b2116c03d0bca04246e681e7038e04b4419883b108e1b340cc8e290bfe36ea0a9c473017206546c8867b030e0bd4084819b00d6019c02e84cd09d6139c11686791bca37340f381c701c2366405dc821103e41442298155017611440a9467985ea00f46c8867b030e039485c81e71b4a216a116cd910336019c11644e780ce01ec116c47b1b0906562718e6c8173364433d818705ea04240cd847301a60304035806700ba19e46c98e13032a08b40f380b90ab2133427384771bbe37dc6bf82e701da071c6cc881f08a513be2de85e28173061c709822d0212197433584ef07f201146c481e700ce133427387ff0172145442d8d868fff01ac033805d0ffe376c0a98d7a8fff079c084806b00ce03b442d8d791ce2361a277c1e700d6019c6ef8df71c320b9c07685a70a2a20aa116c06708ee371a0cac19b1b22364c70986790cf6061c17a810900d6019c02e8195045a143c23b8ddf1b8e37dc70582e703ce03b486e422d80ce3a520cac19b1b22364c70986790cf6061c17a810901a201ac033805d004a13bc6e58de31c2a37ec0f383f9008a03b417384532086207c3ff8d9b045a37c46eb8ea11da20aac6dc837f037a0652750c2b5059a14346c14e9f83ce03b441544ef833619ec6c88d9305ea13bc0c383fd0a1e3624266847700d6019c02e8ddf1b8e054c6bf4e7183e6169c07682e7105513be23984ef2035384e738808100ce384c2738e9588ee3852709c47301a603047094e7180f6019c23b8d7e88a720f4229908a9b2736446c9482fa0fe42344174da7821220ac45885a11066369a229c45302a919e66c88d930ceb11cc06980c10ab6157c73886750cf23fa2738c0d101820c92736c0d30182009c00b85590baa11126d3c12d0b12178a336cda70cda)))) (q (q (q (ReplayFast.packedGroup 6 0x243e2b3890ea26b328c8948cfb1f8e346267bc1dd03c203d40574cc18ace3f1a00ec01d00661112647c7b90f6e33da646cc8f0c32183c6464c8f991e184c660512fa25e401435343b38d120eca624cc490c32315a899c68f0d1a441a470c65111c136ce3c0868f071e441c3ed8db28cf319e43908727168133163dc87b7198944c631a873b003e029c21f8e0aa25f1e043478f94a25b185c3088cfaa2570c441ea512999f6159c66850ad8106022405f80cd2159449e663901719794496017858720ad448e873838ea243183c664511ba236441a88fc08500563e52832c60f2239384e7098441085a10ec319833702920d341a78253030e419288ed0170c762392709c633066e05241a6859f02220d3c2bc857b0aee094c12d9005006a3fdc70980c1030e175c2af81e3202202ba88ac06700da03040699114a237034415651198d52063480251158aba1272888c1f903b9443e07b832487270e441c9808721cd44360428087072544262ba8e10a20f439c01a90ff834a3e5287ec63b19e943de5a990171695419608881e303ba41940d280c1006943ae685863b19e5439e1a08343006904460428110a0330e4c1c880870efa4062872c0d9018e0c92871c3bd07e143767e3901719294366697831716d1431e3dc87b71a152e863dc87b7174120a649088289c17382c28050c185ee0ab280cc7f3077a40641c983030fcd2e563c8879317293e7e19e83c50f4e3e7c1b750bd8f921f9a85cc33d194e0f143d390b1871e1c3c3c250778f06329c1e2838f060641da855c7f3077a1fa2843c911203e3f1a83bc7830ef61fa41c787c91711415e1a0868f0f092ce659c872520ab1c9c3908b3aa0a314f429c8c6ea04b14f429c8c86969f2d3c684872716a12d3e390872d169d3f467e887270e422daa810d0210e4a1c9c59e502196d21ccc65a501d8e421c9c5aa501b8d961b1c295846a9b831cec6e0487590ea226c1ea83dd074a08241c781e30516022c1635015862e21d444d890105920a2c045838f03c60e9410483d8a0270cf41e283909fdb0cf41e2838e9d8f1ee47634fe391d622641ee44df8a7a025426f4fd19a5e1cb45b44cb38f460fea59ccb3919661ccc5b34fbb8806132259cc72b0e5a2ce274fc7ef1d3d31e663c86e50de231ea63ccd230dd6321a459c8b30fe631e27d2cfa50e5a1ca45ad4fa59a461cc45b341cb8c36072a7d1cfa30c26183c6514fa399f6186464e46958f561a543c24fa19f4233ec30a8af49f43183c30d8aec9f3f0b9c1c74f95872a0e4418082ac9f2315848144f5b8f521e1264fcc9f15ae186457a4c9f8c42186c6514ad3993e186430d8ad2993f327c3108aee9b4b18942bb805900aa167a5c5c3111fc12e266d282ac95b72e243078b8a95b32b64307861515b52b66660861b15b10e5e19e83969b4f18446d34f598ace3d462b28ce495cf187c5734f278c6a40726d3c4211b4d36963478da49e0b184430b8cf69df31cbc2108e7a95cf184430b8ae69d9f01642244ec78ace39ea762c39f1251325e308861d0c2e325a63cc3bd18f1230635686a7087e230275bc20d07b93abe3d5836a9d4318043c24e7b8f1639ea74fc79b0fc9390602880b091e3103c720474991e21d2274ac70f0d952b465688e951596186456d4e958c3618846474ad18c3a185c30f8ad09d2701440564e7195c618846494e6d841a3eda16dc30d05b538de3928723195538ce1d283d49c5316140d786048b1740a448b88ef118a162c2c64e239c6e164a70cc7a90d8938562048523098931e663c87e89a7b1edc34187231a79384e20781211fee132a42ac8551afd38463d287849c17132c28d85029bf71b943738c88828f18c421e81469bef1fbc6c44df1817228226f2d023070d378e3c890ee91cb235c47245518aa2036a6efc57f0069376684390289baf085406d4dcf8822132a653c3c5194d21a631a8917123e231447488689b9b1fc452b4dcb8fe61f92653c7a70fd923d646588f48e17329c3b187650e16371e53585f2994f244469b901f194d37163d186ce9b8310c45074dbf882a1a9208cc36903fa04640d94dbd8f461b12459c3bd116536ee08283289b7308345814dad806a0d0c6d5c5810f09369e2b3864f20421632466c8cd11420f5244bc8970b2522ce3f988b291f723fc47d870a9b4b08dc3554d459a8a35fa10fc21f1f79096621f82590d5534de3db8d369b3708342284d998e42349a6cbc2f70651253605c894c93ef02e44fb41cb841a072a6cac7910cf9364e11e82ff056522ce3f587e90f4622ca6c8c48f0d91362e06a81b09b131e6c3f44bf5841a311a50bc7210e462be24d4cd2f0e5234920e6c6150399003e174800e88b318844d44211840a0842135c0eb08b107c60f8826a87cf08041f347498e461d22046c62d011914363138a1688af1b4c7d142ef807a1432072c0e508ad0a5e1778296924b00dc49245078c4a2fd217ac50705e9361e01e8d969b0b18d48724d838e463e7a4d0c721134135fe30b8e9a91c318a4470400d8fe600325b7c73516dd0a76100829c9aef04f45144d75808e38ca16ac20105a91c3e38790149ae71fbc8124ca985fe3f42263c4c7098a15dc201859e994f1dcc2f94c7f8a7a198263cc77d071d203e4078fc297eb06a42674827846a09c22fec33d06cd00361df85fc8003209c000800d0819) (ReplayFast.packedGroup 6 0x3f52513c6830e0d27a68278f94827704ec05381e093bf185c3078cc293b71ee43db8d0893ab1ee43db8cfe935714bc27d49818fde35cc2968d8882cf059c0b681dc92ff149432d4551985a0e7c5a645278a4e23c426545498a9215424bec64f14d61c124bdc4a509b91d263a488a492f315ac3cc8fd491db407c476474b80664492385c307032d0096012867983520cdc802889083a31edc3938ec4804b384c0e890890fde009433c8cdd0de6337a33cc02503a219e452c91548cf319e401281d121121fbc54891548cf31ee40128f050f16074484487f312f6385c4c08a8d135627a43968f86804b074470980250e1619e451391548e17074470980251456455233cc02503a2384c84487ef0cf228f48aa46798c1e19e43db90890fe61e1c8aa8e1712f2266c7c389d4804b0744012870b03a2294c8aa470b8e1625f48aa470b8c2e2d3c3c587b721121fcc3f7915514be385c4d18f8713b500963db81d10e964074012897f22a90096308878b03a2422419b911f0fe644c44bd8025004e29b44ef911b062e0e7c385497ba2aa07423a5c1d10e961c84393898522a91d2e3a581d121121fbc19b911f0e7644c48aa912f004a009c4c4818d22361ec405c897b12ee36cc73947b18f221a1a3a5c1d10f6e0cdc88f90890fe61fbc39d913122aa44bc012802700d601b40c6911b10121f64364874b073e27b44f886d913c91d2e0129131004e446c308878b21121fcc31a873b1d8e24443e38415203e21e435286ad1c16405c6d9824701161d2c164470b9fc20e9440443f3877a202456782ac83a3384c19b81d107e61c2c3d886f31a2d1ec61f9870b1c261ec43798cce8f630fcc38587b10de633e23d8ce13191a1c2c1f98c8f0de61ec2484c57f1fbd1ec63c38337167232845aa8c33073e244480f8cc1031a404c8028ba7069e1e4c09287b087e70cdc709890903a31fcc80c83bd034220241738acf055a00cc1228237069e07441f98325018e3dfa567c0d906062b3a484c70b12121bcc3c38b391c2632346848cdd16ce310c3dc839f1f0e41dc5db49098e161bcc3db870b0f0e2ce47098c8d121230bc5a88f871aee2e8a484c7b70e161e1c19b914f223e2ce47098c8d1212324451b8c21094a44cc4758911122e407c7d88cbd1c22158c7e3818d20263ef45c749098f6e1c2c3c38b391c2632344848b3b182e0e7c7c39077170924263858909066e04f46bb834f1c662c32484c70b066e242409e8d77069e2ddc719d0050f26063433e88d9198124267098c8d167244f438585670f6e1e1c1cf8f871fb241dc5c0863b0b9a2e6a385ce130e1624243f99019077a0af40c688091a36346467d8ca3226a0a2c25288db11fa1c244d087430eca3452484c70b1c2640bc473cc8f1672323468d8b5719a230d43c58317073e23ac4888899203e44d40c68e3312451c2e38588e7205e342a473c70b066e453c88f8b391c26323448487f320320ef415e81a1101232745a98a5f1a1a0c4c173853d2266239c1f982f7064a0ab406380331eff2b3c3ac87a321561e148928dbd8b721b2a567c7f3159e196c3f548e784120744332834f11ce094c24b82ad0ebe0c0c3a287e70f46341a484c7b70e160cdc8a7911f1672384c646902f193a2d4c6648a5f1a1a30c429e878b22660d743a18745027a341c1a787a30d8a094c3c2840b220d1c2e59c8e13191a1c2c6de9019077a0af40c68d2f16d232d4189853d223a33cc3d28acf21561d0c31c875f121219826dec7b9066e2ce4709902f19be2da465a8c450f1643641cf813d069e091c7f091191f9d1c2e19b91570e15269636587588ecb1e8c3f3470b9c262694385902f16851c2e4d291510f720cdc59c8e13191a40bc6118c93062e0e7c09e84a5069e40140c6870b051620241d283d51fc222643b288d71f8d26968a88337229e447c59c8e13191a26948178b25167a2624252913d0a7a44cc09e8b31069e4014129831b031a441c66088db11fa125c4d0875f1efe2d924d2c78b22a21ee419b8b391c2632348178dbd134a306418b839f027a1f1c1a78879048e3f844809119874a0a2c40449a5866e453c88f8b39094a14f44d289f1226604f41a7900504a60c4c0c691071982236c47e849713421d7c6208f7f8e861e8c23086c4934b12943c587b9066e453c88f8b39073e26944888415203e44546609133223136f68a8902f1c2632342ab8dbd0dea314a6dec78b0f720cdc8a7911f167244f429e8c1114120d7418b91330e861d141918f7f190a19dc6de4f7f894a14f47bf51519c2645448178ce0a2a30cdc8a7911f027a40bc1a78a9522a2094c899863b220e33d48acc57f1c210d7618b839f06b9239630788e50bd9455e1bc906aa2a3159c3c58c4716d6454465b5155866e1cec89781a5229e447c89986a50d4e10ac7ef48a990c622a28a9d01f0bdd45461cf8fd8a29f051412d834e968b30941cf8b44921323a4484514d8a7a1d7a8a5c4a51341452621c86a89087061c42151478c3a32828a2c2350d9540661de9018a28714942624c978d12325a70cce1922830c1c1384f9f82be3e7a860c237218142e634486a8a0ef1ee47098c8d2026063459c89291d8e237420a890f0c7241dc85c4c9788ca3862646cc97191944fe3d290aaa27b159c252913b883614e42c684dd227322ec4645137862e0f72807d00f2051)) (q (ReplayFast.packedGroup 6 0x15cc81445518aa21ec4613839f168d237e1228577169d0fce0e8902f004a2d7c39381d1205e009419b824502920d3c80281a91a0606840c6824716be0fcc61e8311073e170c676901711b6237c43b88a1058a3b041ea41d1866e07422f8c70514d617c2275c6330b3e078427584c690eb1edc309908690e71ea43c2836d8d260db234ac695006920be0d483908f1b05241a7900503420fca214c4290b3d074637681d08dff15d42cf85c10d0f0164223803304b907460e8902f048a1bbc2eb8c768cbf1ea41fd464f83520e442bb85070fc227a20e8c2450dda07422b9c3110ae518f63c88793172507460a4834f200a06a40d081d107e70fcc1de8237071d07468178149069e40140d490c7049206343c481d11a1631145b4860f073e244480f90170b8633ca0e8d02f02920d3c80281a903a2183c5c741d1a05e05241a79005031a18f40e886ef0bae2cc20e8c5c30f121bbc374864f03a2237480b8cf48c9f175c608463da05e05241a7900503521bbc2eb8c708b7321cc44c45718afe1a4c7ad42e78afe3c52124c7310e462da2122c2490ae20914012824d8de6343a122c571049200941269019035206844ef85b9077a1fcc19b880907e60b9c11b82451ff20d3c1b881250c7a232c48f90290f1a1e443c7879321561f9c8588bab1b7a2e5a31ec58f1afe158c2b38e1119c516e60128249049a40640d48cc313be06840c683bd0ae20cdc40483f3046e09147fc8371171a1e4c7de8687122e32e446b87a51c2242ac2b18ef6849b15c4124824d004a1bcc5ae424d8ae20094124858b0c2e1e1c01285b91872296412689d51f0e35dc5d6424d8352093480988cb215e2eb2126c33703522384802824d19d116e630b80250b7235dc3c387b70e4e0e7c485887703a2232c4528f87066e18f45cf85670b1e04941a78247175e240488c8f728c7b23846ca8b968b7300943798c3a8b171bcc66a4571849240bc0128cd7066e455c012902f16be349439387b71a22185c3c58c3d073e074447588cb11ba22642c58d030ace16e467687a50c7a248c404818d0516193c48785710dfe197c693463d873e0e945c545b9866e35fc80b8125031a40141a7458b866e06a4470900519da09361a781251afd0926376858b11c2092464787a5205e34646688cfb225244b439185b9049a40bc68c86830e462d5c3c48c35124620240c6828b0ae30e7c0e8891111ba23dc2f785710e0d16e6124902f19a2162c470902f077a30d41d28d190e4644b45ab8c8f0f123dcc68d42498b1609243d283370b7218f233cd01f121d18f6376902f0cf2202431e8b6b0f4a0b9c36886e716ca2cc42328e950d9118f633c88090516248c0c6902f11c2431c3748d2f0e62185c4708789188e0e7c0e8891111ba23dc51387430c7a18e44878d0c8cf340bc5d1902f0e620e9447090c70c2e1e243748a8d188d16e63f983bd21561f9c404865721620c0c38782e70b7226922b9c91910e9092637682488ae318e43a187ec894f0b9441742498b1640bc4708cc90c1e337c66286790f4a09347cf8248849b0cdc80c87f3077a42ac0c687e7101218e43a190b10516158c5138a6b0bdd09265c8860f19be1a0c51f8a3b168619e43c48c23073e23ac485889910ee239c2b9857111e60e941d583ad10120a2c69b84a719c2240489b824d0492083c40248f3951a308a473c60f1846239c3c48b4319be074446e83370cf2091c802818d1f8e17cc649863511e63382473c3371121162e2c5833722ad1d263c487b70e9119e63988723167d162e4ed86790b16323c0128a5911ce294c6bb8b95161218443728cf896131e24877839f0dca2d52529c6e51865239e0128a5913b619e42c58c8f0f1240bc5ab88e7186a346c896839f11d6242c44c8877226e082409e8269011626424edc58b199e40bc2c586e519a1162e33c8337205e009452c89db191a35dc09e834f200a06345298b090b16431c5c78c210ace4374875890e96132dd45bb4a53866e04f41a79005034206348358d770cf2009452c902f14a60e944048237055a097406c830300a2196c3f587cb1c85162e58587890f262d14092834f048e162c2108b090f721ec47c38b3296132cd464c87b71f0d276e0128a590cf20cdc8178635161235dc09e834f048e40140c68c2916ea276c585cba11615276e19b834f200a063412386170f12276c5a887b10dca2d224edcfbd12320e7c7c3901513b52d463798b509853185c8638b77171e308487b890f0c9e405c87588f319e930863c488dd12520e7c5d1c6e916d52e3e3748d0c96ef1ba46234b0b8c2e1e2458587b10dca2e6a585cb9316160e7c6f14b7596ea1ec43728c2896eb1b946174b458c2e40a448b88c51afe163c3b78567168a21ba584c635004a296433c8337205e35dc09e834f200a06340d08a53074a202411b825d055a007c053805901b20c0c705865b0f921faa529ccc50f122ddc5298fbd122e235c372912694a7294c5c78b751ee62c225bbccc91686308c670860f1ee52d3e0d48923066e27a43f0892c91db23b46c148f591ea360a412c82509b92b6e01790fe951b0e7c5c549ab814e09a2228c53d08a1239631d88e48cbf0c5c1ae865f07b923ce24f8317073e1e243e388790592022c480890b11e6360c380841513560d7252ccfa50e421c9c3918b5c94a7185c56d4a2b8d06) (ReplayFast.packedGroup 6 0x1bcc68f4d219f8e349c36e8d209f8f1b5c3748d2c9f631bbc69342c18582036a1afc27704e60d7c1204fa58d961c2c3624f9f84860aaa7c8c83702613e1e29288229f03090c28e4f7f806e01c27b4c0c301ae156a79cc1b105ff006c17f4385865e0e12223c20103610bfe0188446847b08f417f82709c630cd41b880550699334e2019142972f1cd479c4b3b897616ba455c6230c8e18121dcc3b9101222ac1f74b338c4a216a489c63b1c6122e630d81ce916f2cd401a8135069921964328b3d0de62cea432cf4b16761bcc1be8b3c82c70dcc3d3816285d70dcc19a8cd305d5058e19a881d0fe60efc0b1836890a31dfc30286090822450a418c7a50fca194429284c2903f1304301481d86e240ea34cc39d11d512be1b88518895b0cbc30d839d0d320e9c4289061070912ae02c8baa85d70dcc5cb42998ca22cca04ed0230bdd026e30e89132272402a040cd250e5e32d2032c2a7053e0092004c1f50361001e1fe850f00ca02040f58831211622e482e881f095641fc0c9809c800b1c04175851309a6002415c8007000a12b414c908d116d002626982b90e020bac07885130012026c40e886511460a6c0c984ae9ea3090413a4f398d161c5a267c625099d24b634888488d7b1df43bd81a90d7a24b278ac99f0b9a264a2b7c1090ade16aa785c0b913f531fe30c8c7e9e0b064c80b410f821e04242c74ef781d61992763c9af0a7a265a762c32f06b13b0630b8f909d2b1e9403680690afa19442de4e8580da01ac7a185a71e9133a603580690f021de41b540038b4e000a536c32f074e0d62533c7ab1dd9298e5368a670dd2298a533c0bb14cd2fbe3d186ca8f3b1a24036806b0f39299e53686dd14cd212639c884895cf0dc47424ad9886a283a513c6c115b5072e1d081ca92371fcc87148f3815223ca31ec6290c79237e3918a26915b2b9c56c42598e7e0962420c73b17dd143639b850c85df038417746458c46191227ec62911bd13ee39e8ce889071ee4851447d8f12429a206c061209909ae03088ac807713f43e684fa8023120c01d8070800709ac23e884112360044001840c863b0c7c18e80da9baf1fc43118dd69ce71a4c2354e638f461d5c3f34e4386363f82719c05708892dfe71985dd16fe1bc45db4e338bbe2ee270bc39f062e0f62709c3ef03f70bf40fd4df387860f0406d4dd78c8e19fa6dec20d0c36198a6d9cdb31a5e1cac65a4db38e421c9465b4dab85c20b7c18e82b29b2b1c5c65486ce85ef0bdc1924d89810602242804d83810a02243044d3982b20daa66ed0e7006a04cc0d2858119b934de07980ae9a3b1a3421686a4801f038c0074d098c223b1a67fc1db1e0e062a35fc6bf0f090886110849a9893312430b861d189933e63d586ca951b11045464ce98d1e09443534ce3806a06941c94cdd82b6048a5a6c25b1699334e11a89e898730a4438441df83c6077c09b8c38998b0cd478a4cc39ebe3da41e98f0a99730a4416246458c8a39f215bc2b707a9326621685790b3d2e8e11b8ba2991f1ea46d54c39810a00d2617c085010e0e52430c86119a2186464948618c2e187465144dd8a72185c89d84dd0ede21825d5c089175530b610383909853069409b81e091bf069c46f42f785ee0bf438b4c2785ee0aaa612c337069930863c390f4975b07fc4404bab880600d25d1c0d905552e8620784c2968f1e2c7e74a5594aa24265a38908973f0e7c8954b9782be27a469c8b95860a09ca5c9c29116c92e3630b8a5a94ab0cd452a4b75896e13e25adc6290b0a069c5ad8b69a28618225adc62911ce181426281a71fed2d460e88f5119912d3e0d18604969b3f7c59a813706992d2647b87068adb100459a447b88f615b25a3c7ad1b552d1635387810d1a1a3c1a78b3f826e00d259ac339067600d2546c42d15192cce2be88e696173cf42d38eb0961337e42d38d9e95b70c1c1394a8d829229e64d3834f067200d253bc725227929ae1d38399043d294e0a48350842b068c10a81dc947f1eb42c0833f0f0928ee0f181e1042a22024f4c7ad2079277e0548e6293b704f41a8400180ca00024eac53d1f01045608a81170f091e763ce86ca934b18cc72148f58432375a3fdc7fb1e720a0c6f948f38c6a0d4a476c55919061b8464548e78c52180a46fc5850c091fee14082891bb91e3629f905118950ee61dc90f08dff160c26246d58ace18441f9465f8f521b1a327c7fd101118f60d486088ae723b47e345538daa34b22a5c7fb2109141e2b38565184913de323892c89d723d409643f3a2a624421f1c6e919c106861e481a107210f863cc90a083a3159c2b58cbe828f154c2a580da804b07440a38025205e0934688424594d63f1a0a3c1d1004a0f840a3860f0c2e33fc1f18cd2828f074401283e1048a0f8c67f89d50c6640bc692878716b629e453b833702922b6c1a79005031a1ec46748575028e167c61c8059073e197c68e878f14b243ba1f1c6330aee06a428386090a4a052427543e1866e0fcc122864f0f19051e0a4834d069e18cc2ba86ff0b3e051c12e8237071e0f841f181e309ee3f6a1f9c33707e515463c38de287e735dc46f82450c660fcc3c387b703a200940a4834f048e40140c685c30aa215cc30787b1184e2d1c39388eb1216226443b831120fa0b24104808b03c515ce0a485c30c6630b45a6863d0e4e))) (q (q (ReplayFast.packedGroup 6 0x282a160c005019a00b42388019005600a42e2846c852b02240438e4e85271df43c086c484e732e41488b4910e1066e3948721150a421454941918e5a3dca01bc47f09d9001676a8004800f0a0c14482871e3d001606680cb0192008405f8087010a00144e88fc5072a0b0483c893e800b00144a38a96800b00ac065819b04e60014141804d15260cc401b8007218a29cc1448019010e262c3938291073612bc1b8881d2152354c0a485e91482185c0c8419b800a0a0c0268a93066200dc49f8a970f561ba47468a84806f0dfc02f80cd0196032401080bf0112020c0438085058205341bc8f451caa3b747a18f2f1d66037c01b850f07fa0a54149819a8663013454980050506017c06680cb0192008405f8089010601e4043808513e60ddc16089b521a227440a683cf074e3cc476f8e571e9e3ad47a682950526037c01b81eb021a143c19843779aee001e706896d009a2a4c002828705120a0c065808700560e74003827304e242dc2f4874306ee0f7c3fc83e913161c9c1488cb910e2418447b87070eea12bc1b883831ebe0e946be43e98e7a19cc3338a1c87bf40cc06580bf010e0214190898b05223ca47af8eeb06923a3a1bbc96d009a2a4c06580c9017e021c539837713e608ac10690330642262c1488f0886ef186c1ce804d15260ddc0c88721152d0dde042878b1482222c1b88a61032634fa0c8c7430f762a5c37a8a0b1216370424b914d1445063e30d839d0f7608347f1404da10a42da003c37f12da001402f80cb0192020c03c8085000e06441bb850f07fa0f7c1498295031e26d41bc83cf13e60e9c72b8edf01be00dc02643df8106021c0428ed91ca23c740e183491d0d0dde0448083010a3c9472d8ee50386190a0c8c083010a39647718f2303860d24745418f8dfa00140038083010a11fc0c78e531c7234ec1c081931cae29841ef888b13e6290430f904c831f0ff42878701052a0a44149805f00f2021406f8037009a3ba476d8ed310321be40448085099a134c7708ee7215e1a8467c83e8809b063c0c88804800f017c044808300f2021c0428f451caa3b747a18f2f01be00dc0c781910a1e0ff414982951009001602684d5000e436449f87a1000a1fd44824005a1ba1e841bb80cd019642143ac80050d621f2c48246b18e761ac2002c02b019609cc06680bf0aba001454389e714d2286c18d853d1bf90016002882d1bcd1ac685684311b11001604386b50112392404180850d661ac40028ee28d6b1ad435986b11e651ad67b886b51e6d20b635a8e2089ab436405f80cb09aa20b24b2c1c31c8d13560b18006809b001c86c80cb017e25940269085010e3f14819837515262a5c4e8898b06260a446f4404da10a02fc00c807721ba37045498a2317de2a5c7e289d121e20224041808706260a4472e8f6509aa134c7b1804d1ecd35f682483f097df032c05f8965a0660c92416d0330641001e003882d2066436249fc965152d20b606580bf0642024e8688958800f001c86880cb019225641e74007a1b24214044808300f2021c04290f517de37bc49f89b5152627cc886814d13a236dc1d38db51bda35f47078df51b460a4c148829501c6143c1fe81eb021a001c4168805094a412c04981989c1b43444e84d9b8c36366a6f7d0f721b136de04380851bde38346db50f7a10a033406580c9004202fc3cd8d7305823a343ac4befa1ba2fba877c31721dd2fbe87a8bef13e543d60418087221a00fc39e82dc97df26d486889d1074e26d401080c9019a02fc06582c1210a2a4c0438bef15160994798829121e340cc4c54bef817e008406480cd01960b043448beea1df0a447b050eb8196032401f83cea0f31df483c50e384ba12ba86ec1891e953f1604380851f890dd61ba8f4a8b37166c22450d99daa42da868c087010a434285fc987151e0a444e6503d8f461a4481e4e0d870238322a7c089010643ec53084a51446153c7f750af805a0064511844b094a222c53048c18e762302853c77d0695428e39d86a48f6718c421d87b3108142863db87250c4223aa223c0310b0616bc2238602a11b2b8c30b8af495bb186c30b8adca10f421c1519122a10f00d40d78392a10b021c04481d89b8f03dc05642518d1e09444204773844e178a008c0eb00210dbe3d5836e8e1317c425287090ee6371a2f8c725094a184c2f84e138e721a4438b498186f60ef44c08df71ae61fcc709507f871a0b548584e139c26246a83bc74d0e2d41a6349878485b70e641d38fb307aa0a2c16d504f874e41363dd83991fc108fe182904104e208fc1a5502f881e17ec26544538b5e114c3014cb9873632e2120c7850d9e0904817503d8e9a1b12817c30506c209c2027c04f0161405639e82571a6914b639e86a683f714b40fd4c2d840230b27abc7a30e9a1b1a7aac57d17413b161328ec4800b3d547ab8f3d000a39625a0c31b1681361e0e3803d01c2025c3998d869a6f188c31781b2808f011c69b4e6f80a239ba765c56b217d3a8675083949c7b40547658e3ca03b1cec35650198c66167a80ac1c71c793f6e0e381bd1c713e9e25b84129ebb0c0c1594a6d8f2e09945364f539f660e9c8344e7f8fe637cc3f44e778f16187c4754e499c923d4c3588f5c9c931ad43598fa69c5738ac73b81bf1cfd38f672481bd1c793b2e0e18eca9a4334847e3c6e10dda) (ReplayFast.packedGroup 6 0xa44044808300f2021c0428317011e423c7b0408f85223d947758eb91cba3d8425081eb021a023c1d483a70819077e51c8a1f13de27344d88a8f130e18740cdc399065e0e9c4054093a06642148688083010e0dcc6bb804d143e25a485f8987012a397a026c6f3000900ae0109033210a2ce4868854f000a024c22784af1aee0494026802b0336077c3798a3883bf1e1c2b288930c3e18744a7419ba1a20edc4a4839b1285013619a857d07660baa015c0050de62932010c0190056120c198804d01260084871404d8c3a434402687bb03be0e5c0028787011202140cd8489114a23ac47190fb09da09e431482bb0c72182c2b1857d1cf619f42108791148d0aee6de86610a7a25a213cc61d0112021430386090c72158c3308e7b0a7a1084540408da1a200140448087010a0dd413c8125058216bc313909f011a1dfc30380ff0c72153c2b4848303360aec2d490fb09d916a63c38617039e2294106867d02221e444ab45698c4e43ec358437582c6024a13cc00504f2189c8764279800a020c016827906ea2974842873b0de2382c21889fe84f3022404380850b5e1dfc07f808d04f20aec8198982811b021404485af0efe181c868848921461ac4218873b0cd20232244c19b0732013213cd0d10112021c04285af0efe03fc2a78563000a1e1c244873b0906224c30f861709da424413c44ed89da0012244c085011216bc3bf877b0c0e033405f808312b636243e786690fae1ac42af81df09121b12228c61908a1153e3dd87b71391143e04180851e5913b653786e514c9135629e866489a70014868908287bf261c85f83df143d0e4e39d83928907001451c86e5145d11b67de85a91f65113e40e809287fb252c4f589dd13a626dc1f4c29107bf02240418087010a02547308e3b094a064c4e443b7a1a20e8c1ce802112e50e5e38f896105750e4e318843b1b110dfe37b8a0686ef18bc861437594260012198ca1900090b06876800483bf29d4002419b800a278c37289ee809b00144e386e5139900860029033220500160108005019a00b402685d7004101362e1846a8043077c0108005148201340cd833103be0dd41bb82c114161bd454b42c183be00141608465150a1b5c54543778112020c1ba803b000a03342b443758042001424780cd017e157a198ca93019a00b4014801900560cc423685cd08e10cc651187250f6e29cc30b80cd017e02240428a970aba14f41988a610c160ccc30385630f0625b43e68c2f13a20e7473d84150842283c54243318c2e022453b84a514163ea4232863b14a1066e0ef819b127d0b060448083086200ea0cdc1df009a2a4c5208021000a436431c87b714e6185c3c58a9703360b042328dc114a2288c29e866111c62314475900b082a434450789d10e7a0e6c4c542c1819a00b486b404d809a077e00280cd005a00a400c802b03be11b42e5847083bf0dd406590d10192077c1e785e1019a00b4002846b0b6237da0f8c28305123a220efc37b10ad008600280cd005a00842e385db08d5008616086af000a113c0448087010a2a5c1bb802107a20edc86289d112da0e4c4c583971526003487d8a1d077e12340ef83310e861b0453091050c722944511837f03263b2c2b58ef11dfe3b942f888d903e21da446885ac872f1ce44b0439386ee0084160800507260e94862896d010e0edc4e880cd011200b4042800d21f6287424687430e9a298431c846b14a22a4c0c986150ad60a4477885ef0e12153c46d8a230e7623f446f8a8487270084862896d010e0ddc1db89d10582021400690fb077e1d345308a93032616da010c2c106ee0e4c54989f3152e032c05f8089010e3f144e8802107fa0e6487d8a610fe20b0400281df1446184c198846514a215ac1cb8a570c723f643c48936872f0e643a19033150a0bb63c48d3c83bf001404480830c5a1cfc1a98fef09120cc2010d0fb14c20ddc7e289d105da0e94160839315262a5c2528a230c5a00841bf8330804327cc1cc87b7152e066c0658021017e020c0168019010e00ac042898b064e0c5c1488d511dd6064c2f3896d0f8e228470b820903bd0bb600282c106ee0e4c54987ab152e03340168087010a0e5c4e887f121f612344158a6108d6294431c856b07be0fa42528a231b820bb21f4c9f307322a5c0cd80cb017e022404383e907fb262c193831705223d921f4c7b70112020c04283e91a821b5443a8a41144618ac217835287d302240438381032635544b68fd90c5e3fa451143df891a294487d8a610ad61fc44f98399011202141ef837f1dfe35bc0c98fd912da3f7451143df93e62a5c06580bf010e262c19390ee87271d3414a4377809a0b0400280cd019200b40148a9306ee11ac5288161072643144b690fb14c20fa41d2910d007e0dfc1ef43e9a18a25b430a856b136a43444e8803f03260e741c2837f204617ca1bfc54f094a0dfa1efc089010a27441bc81931df50e4e54989f3136a1e64010802d003202143d187f121f629842b583df0fce1b041f483a7072627421f4ca9713e6066c06580bf0112021c04283e913160c9c18b839f1d763d8477a8f7d1e76356c1aa870309050fa6044910d13a20fa430a86130c2225b45118a41085e23ca1f4c399065e1edc8198a850f1228aa1efc0cb019243441e7437f8e7e288a1bbca970582001423283318dea)) (q (ReplayFast.packedGroup 6 0x244246fc8df07ad107e20f877693ff064c42b49ef9cf229b24f5c8571d9a29b2449c5670f76224a441c3a71106215a4f4c43103f9279e3a6850481f703ec85249e38a7e077a4efc1f910310e1618d8b04813b187c0c98567013a0e124eec6492199274e30d8e6c939b048c1b649c997e6186c55948e38c3218845794857874e0e12270ce7711c61e2c20d853910ae19940e384e0938f14fc0f849b798761c8c62149b583fe20624d8c2ff1089269668d8bf5160916ce22685b3075e39f2101c11b040525a63c0877d0f06090c6c98f5d0d8d0d863c0877d0d8e0d843f34845908a18220dbc11f036d190e31d853d0c851ed634887b4817b02f44b44447896e111a4c3c72719712606868898092e300bc4b8467381aa19ca35bc61b0d6d003e0f6800e92ff1cfc81346b98f521ae24bac2cd206910a6318842890cf037c7bf464b8fe2192a299c62510cd07f639a8532837307f40dc4909866a242226ec78b09b925ce3c58de28eef1e2c3bb47498e5e1d22414c7871051137e30d84de86bb1cb41ae497180362d6a09fc13f134919ce1e08ace8bff189c5ba42158c52085209dc635027511de2ff867288bf015481c426b8b4e09ac132845e84d7098c13542bb88ee0aea495c77b125507c610681f089ab186426a49699fba00924b0c78906363f8a4adc41508b1255e830838491ef1fcc47b494f8f2e3b124a5c2090ac315847e14827860e209a164c87705910cf63c5889282331e9c809833d078a04621f9c61503260fca4a4c3a11c85251e4078e9a928715dc6d290d4927f191c74f493b86e622dc0a0903a88bb12ec3e587c90e361c643bf87d70c05075e0eb87cd0f9611720ebc6070c06075c3bd877f2156329c3f68ed70e39194e3298330926f0e8c04a86211f9a0b223dac74d0a0a1c7439c8ca88b37015c2cd470586961df43da4245894a0914382490583260e12331c0470315072646e88d71252238c0e4866286cf0efc1b348f791121fa2479c33514a9237e818835891b70bac28c48d9874a0e12269c73509a52346328857d126522fe28f84fe88a715dc25d84530b3d192e3d1864b0eaa1f92457c431203922263f983f107de07ec3f3487590e22a6c1cc8a9890e30e7c1cd8aa690cb0e8c1ce8b1c8adb01b42b648578f16388a422c1b1036e0804301446b808211aa182c30521f11a663dd8698905b140c31384cb007520961bc834a88bf14542d3845e903b1e8c3f44819a1961fa2178c51105e1151602a805103c10a5e1188545052d204e0fc822b018a0f3a405c0bf019208aa08bc1171bbd1fd6383888907051a5619a8cc50d291e86436878d84ae18b236fc113036511be020846e8b3b095c3e6859d1c8a0d3a336c5850b063f7a2a9c78d20a2326a1ecc3a71f66204c1ec445788ae19b42a986eb0dbe347a2a9c66d0aa6349a179c73705e5154e34d866d0aa508b601982ab05620c0c1164747805e006c12e47098f760e74885470390da1aa237ecd3721851be612d8da88cfb051433e46d7828a36a236acb35069d1b0e71f86a8887b10f40ca46c18d12452235fce31095d1aee1b985188d731a4c23386c48d6b00d409a8a288d670cd41b989e88d6311947464367866a12bc1b883ef07e241241b3467d84aa36a2339c20112fd19a656d87168c87184c39284a5104a3b2a2a7c06b0a9d167621684410b3a29e209bc33b026e3892316c73d0d5517c60d28395059a076a2f7c7350552266429945e78aca108430e858c8bb7006c09b8cf68b97052c6d28da88b6f09540a5834e8b5f423430f861b19a116b6896912119a114063e587c909f313e428080f9015516a63dc878b0da914d639f89de84e71cb43a2868504e513c63e581e286430be481f881d0641115e27884570a6a322a04fc38b1fae3b444408629013d15a606282708a9f08d41d4452b8b6a0582276c23d207e0b7a23ac50908ea4322269c68b0d5512862ad862d0abd0bf608282fc89131a447ab44838d761b0c3c244718d721afa22ec7e50ef21c5222dc4cd0ced0bf617e9066889f0e647a943fd8d221c4436343df908a22bc22e43b78bf624ec8174203840605821d4c4071e3505760ae8368872f17fc7ff409f813e078a193c7b7064d0dfe71e8e2c86eb142c2a343318c522d3a193c7b90f762f9a160c63509f10aee1fc845a850f14ac51386c1006611c213ec059089509e606f88be82af055c09141f18742186c70f41ad835a248a0efc3a11b350436086828304fa3752086cf21050e3772001cf471e063d247598f431bba142c00140cb872a07fc1c74093812635ec1408d7881270a0c1448e52811b02346c7408f823e06c2046c1f105023632003c08f000e023404780071ba5023e142828704fa376a046c2811ba101e61cf83a1153901364d68442804315d47ad4005800a440c0108005210a01e4819808d099a013486883df12d21e1c09e8d770e8e077a046c04d143e023c6e0808c811f0dfc002408d800a1bcc3708a8680f30e4c84280210bca032c06480bf0112021486890330286113c0498327079e053404684d3011e043403c886512e2250c25283a703263bfa086c3fd12e9023e3198110811b421400286f3151d01e60448087052201e450f89b1094a0e9c7b740218042222c160402b827a0442010c08d000a43b486880050f0e008484290330056024c37981de80f3) (ReplayFast.packedGroup 6 0x191c02187ea80fb19ac2ab407b91c62b5430d8ca080df06bc031c5850245017e0ff8389011d005606280d91d45004e2b48076801f39c430f861d15ad002634b84c10e39000674c8001184a00241d78efd021601f4034903b06a20d340a682390676003c7bc905f1f7240fc7348f6d1e8e00f40e1823100c6004c00a83f7006a01647c683f91f2614ac06a80c306490056085807d0a95004e01e8069056a095459a83f71006208404b82ef01be01ba007c34d06a208e40048c252076053400083af1dfa01a474c800f1f12004c12a9041166a3d1c1fb805f002a03a4076806f80de381202fc0011d3200f401c80451cd238147c680f31d26108c03b401580c60ad4085807d00c239a41668f6d0462005441c827f0256381402f806f82d63c5a030c10b0386414a009c34d0012003c7c4877d0f060d4474c8001184a0ebc77e810b00de3e047348f6d007a070c07182b920a5003e1a88e990002309400483af1dfa042c03e82e903da004c0378e69007a070c071800f1eda32a47d78f470606018c7ce812b106620dc42388b10b7620840cc85171f2e02642f2845b1f25004e1a88001184a002474c8131075e3bf40f683a5061a042c0098e0502d63c5c1f681bd01da0f4c5539045070200f47b682cd1cd1004e49382f0801300046128e991d86018408480130012020c07a80e11ef240ec1a8834d00a201bc749878104720cec15a82cd05ae02147b68efd00fe0b940f5807b1c0a00e4074816f052e0e047a3806b146209c435783071f3a1c5c0b98817107a422c03881550a2e144c23985a11f263fd47cb4173a0ba410c14d819d0e0217947cb8fff09563e4c7c68517083105be7c4904102dd0386004800120be0d42059c7e703f61fa2004c3511d3239a401e80131d8604240008c2501660ad41a6833b00123bf40e180e11ef2038c82940e18026000461280b3069a0cec0048efd20760ad476182d3059613b47b68f47023e0a5c7c440b39d3239a401e80131d8604240008c2501663de408083211e8e047c7c4827b107a218c09581c31dfa07d4070411f83f20f9417d83cf066a1e9c1b540b39d3239a401e8ec3184a02cc11b8ca91f5e14747a380d51f120d5c08f8efd038604248699046823f0004070c2bf069902ce7348e99002600046128f6d0166070c77e8009023e0d32059c2b901c63a6401e8ec30212414a037c00100a203cc05540139d323b0c78b8001184a40ec1a8834d0f061df40098e6900f6062a009c1e7021235ac6b6803d038e0384095904507fe20dc1e8882110ba025c04c8d8704260ad4438861905123f82000cc251d3206ec81d801306a20d3478b833b00de3b0c0008e69057600f407083ff1f1100060378ec300020d4403d8e9880df05cc000c34d06760d4411c80131e2e40ec0dd8c251d32381401c80e7030a3e240f480b307fe3b0c037814d037218a40f1805101e62cd404181d5037208447cd8f070b6a3e4c28a85a11e2e381407381a3051a12ac25e8f8d01b611e4171800087ff07a4084812b208a20cc1e9883b1ef209ec81f8f4681673a64702803900d202e4059418580260d3419d8c25030a0aee0ed81e30c522eb20c2d03b06a241047a38e05057609fc7bc4013830a004a15dc2d1036f0bec88740f3818a03dc0798f791c0a40ec1a687830efa065c0b7c27f1e8d02ce70281bb002610240738f16810b023c0db80cf0c4e111c59a407b824a40ec6ba80f30106061478b807b0376017c127905880f7019c084849909263e347c98045025620cc453883b05761b347ce8f9b1fe63e2413d88271e8d017e0338125184a014404181bb037a41641ff8efd05ae0d3445b8d75036e108c2ff401382de3a64702803906a240ec0dd8c251d86042402f821b02563bf4419883b108e01ec7a3883f04fe3e240098f7880f7410411e8f8921e63db202fce99007206ec084812b1072206c41b88211066017c1a6877d0f060d4481d8c25010a074c734807b01be219c04b8099056a0a244448f791f1a3ee481f84171eda42cc7a3406fa07630940a680691d323bf4085807d0072017c1a6833b06a208e40dd812b106601bc06e80df01d239a47bc805105a20c847dc80351e8e3db41fb90b280df3a6401c81bb1dfa042c0958839103640ec612814d00de0d3419d835100e204c44448f8d08f23e4c2da816102de33fc06181dd00a202ca444c0590ada11fe23f8f928813381474c8ec3021220d2144c10901c600f40958833106e20ec410809705723db46548f811e8e09ec7c44131826205cc702413181720d341a88255207630940a68b3507ee0cec239824f025e162412b8e99007204c47c984791f1a2eac2218f97099a14d41d78efd05120bc60b78f1685133a6408581bd042204ac7cd883311460bc2098c03901722cd41fb833b0b6a15b4786840902c205bc7c68efd1f2e081478b841b02163e6c0de82f1025620e445a412f9d320ad423988891c0a00e41448131025e06ec084810b1d860ebc77e4289856a11cc4448e05007220dc4108a0f1e2e0a2473480df012e06ec0e180091df90a2615a847311120a247024a0f906e208415a8473111238141778e6905130b441448f78911335d407d8e691e2e0bbc0e3803d1f2220821b8ca1d077e0dc444442a5854a2e5a505c0a90e7e382a124c24916be1c9c69242458ad6064c1224a078e56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72a1e9c0d1019e030401187f10dfa0f9c16787eb0e1a1ff2072c0e514c608ae2ee80ea81cb0f4c07241d380da3fac78980691d5a169c11540e58cba0e2407580e503a61734190899f20522484450822b027a30944e0835587320e9c1eb422b871201ac0338feb12aa3c0c6e183a104fe37620e9c0e5071203ac104820d0b9a01a40338955021304f40c540e58c2e01a40338fc30aca245c462858f024a0ffc2b286171f86245c462858f20160114092891f11d2168432e80cf018201a4033826b0cca087c008881710c6062c11581bb01ca04ac084810b1c6a074c753426b86423b0210fc06d00d2019c6d085a71c0103ae7a5838906aa087c1fb814307ee04946f880b900da01ac034806713ee103c5318617111e04f44a6820d1b7a3ab47898f031b860f7c332851503e60fe44c980eb04d5103e4fb83ed1be110266f0840e87db0fdc09280b9027a17244a689fb0c3e251a147c149051e40621efc0b900d601a41b28ce9074a0f7c1cf897714ce146412b8a030da628021efc0b900da01ac1eb889b123233e4814878f1405087e06780c1043e1024034806b043e0d941d2820907123d2c6f880b9043a0f7c4a689fb0742216210fc3ed13ee08247a58df101720e244c9841d043a25341d0861f01723ef410f8917074a0e9c46289b9091a30944fd81251d3510767a58df10f260fb44fb8209019e0304036806914c608ac760863920d61e0c3be84ee87db08241aa84151e9637c405c841d132617542e18fbd14c627ec1f6891f0aee23a448989fc883b0d5420a806b00d224ac2ea83ed819e03041f644179c3a42ea1aac3d306a910266bb822a86ab02e41aa8a011e9637c44c98793019e0304814891f11d21024104817b082e17542e18a63045627ec489863313fa15dc2cf843b13ea1354502441788123d2c6f880b913261e4c8148917118a27dc09689fd1d2a178c4fd821d2016187c4a6440f9d2a27f2204c3f70812050c4fb440987ee04947a58df10172264c3c99029122e2314096859113fa159474a89fa87ef01a4033818a86ab02e44c98f4b1be20e240348067004e1a6c1aa859b07ee0ffe104818a87ef02e46128a6b13710d5634d83f713ee02e41aa85c313f50d567a58df10172264c3c9806b1e8201a475f83571f0640a448a835500da3e2c6b387870b4e16947c788070da61f8c3f086810d9e280a1fbcf4b1be202e44c98793004e005c2c4844900d23afc0368f8b0b1237c405c9029122e231409689fd1d2a178c4fd86470b4e3e3a1f6d09504550f7e034806b125601b43248d4287a71e9c776438993da0e2436e89e487130e244f8879d0dd227821c4c6d913ca1e8c1c443af80da01ac348874d1b890e26036806b0dca3a344f043818f0605bc154839486431e443c9899e860f0e6c1ce8aa085cb37cc47b429b85de0b94815833b0f060a6c0a18d4f06f20c1c2cf8059006a32640f243078bae40ac2ec87cd0b321e043528230823f3f9408f818a85e3175c2ec823085df050c6a785d90bae095c11842938f021df43c186cb0e160a4a172c14306f240ec816895885c701640f242b98e2a1c6c1818f9e825f17548158783028604bc2cf87cd0f021a942eb85d906f240b417186f705710b5e16b8bc70a7a2f4a16bc5390a7e2f6a097c379205a050c2f5902b0bb2353c19d829b00b20b5c12b82e5084a04bc171cbfb0dde2f52097c379205a050c6a7829b20560cec2f5805905ae0b942128257025e0ae63768bce825f0ae41bc902d0286353c14d902b0f060cec2f5805905ae0b94214842504ae16243758bd90a72155c09742d78286353c02c82b906f240b42f5902b06760a6c17182d705cb00d405c82e485af050c6a78059082a40ac2ec833b0f060de481684250852100c2168bd905ae2c645e78bfb0a722abc3c384590f722f8c2cc884485cb00d42eb89b885c7050c6a7829b00b2427216bc14306f240ec31985c319ee086c0f18f070cc50ae614d82b90286353c1bc902d20560cec53185eb00b200d42168bed0bae2f342ec86eb17e50ae61bc902d0bb22fcc2eb8bcd05723c443758bec85730de48168a630286353c81587830bd6175c5e682b9029a0cec3e68035213a34745f642b9887a096c12a805900a22f5c5f68b172032107455680951cc90a6e19c902a852f1cec21d863114e10a360908cf685131a3c11a86a684f71c047bb427198f234946fd8d2e84731c546d5423184621bb42a086f718f908c61188fb1191508c6374854084271124222873b1a6908466e583ce802708d4025811b002605fc51441fb8de6316a0fac5fb0a4a2e820aac3df02a907ae2528da683d30c4418d8b6a82c31e243c58cd681c7038c570414d9f6a167a08dc2350096019c0f4816502e207ac1a68c2502360cd4138814d116e035418386b902c107ae0b281ea83d308d40f48a31172a1e9c0ea41eb945228c20f4c235092605fc0c4834d066a450414941e78f56075619a9092837315ac60e40e981d2196a0cec39d1125066604480f5127506163f88e6282e71e140b7c5850b0600d2098cbbb188e0e9c60240f5881e3312079c77f139903b6074865b0fd903a63f887e681c719d43108c9081c32b2c56b8acd0cea25ca06fc37907d9026661d86ed188d025e395853d0ebe1d0c74f863918fd023e2cb8ff0810b13d4298407f81ae130a021c0c3018a) (ReplayFast.packedGroup 6 0x234c0f9810f02a9005e4cf83210c1a1f2c00580d3004e04940bd858f1bc20fc42b18a43074a182c3138359098a0ebc83d40038f76002c1bc81090b9a039c19087870bae02d430687cb0bba298c00b806b2052087c48b8915110a231443d80ad024a05ec6bf83f10006266c4a8820b212e0e94197835b073a0ebc2d1838314661bec48640ada052247c474891510f618ec0058379021218343e5806900ce062c1a68209065a1df433287e9074a0f94056835b06b2169c46940ada052245c462860d133625144d181270e12189c26b899680d7002c1bc806b00ce3d241418e06802f1734073832100160de42eb8109016a18342ee8a6301a6033c06080170c72196c31385f5015a0734092900f1d8e3ef448b88c51afe082c50684db09a2399a0e6c0e700160de405a860d0bba298c03480671296062a073c5cd00160de42eb8109016a18342ee8a6301a6033c0348067147a25ac174878b04d6273c3dd839d041e0494073818b0c72196c10481cf0c4e0734510420f8aca35fc461901f041e3c14510862714bd083e306820e84d70de4612817b1235083e3dd839d067a07363958a9481cf002c1bc80b50f9601ac0348067024a062c1a6877d041d01c6038834e81a305244268783203101b639f8ffa800701ac78180e700da3d0c0348eb300ce000c7428f49092a293c28a8f410dc2106205ac00b06f2073405a800b01a2030415b87cf06f209ac1fa42b78fe6002a05ac00b00d6019c0bd81871a9e02d43fd42618c76098205ac00b01a2030405a826b85a60c92131c06d00d23532130c39d07e508ce1ce809c841f1fa41f287fa8417254438489be839b01ac033810c82a318ac861414f8c7615ac04a81cc8213002c034806704360422095cae7001503c631b87ce81cb189471340bb9eea071c04940718f06167a01cc39f074e0adc7d9400b81ca0dcc07280b9001600e41be8a088073002c05c86f31409002e00580710bae00e2038c00b01ca175c1be8a3c80731bcc51b400b8072002c186806b00ce001a01cc0390712002c1198311130a095c3768a7c807300e4005405d81521cfc170403981ca0e241be831b1529002e13580bb01e2034406083290376039405c838900d601a4033813d001609947588ddb1d12053c01c812b107217740c3881b14c63c0410780708017034406083290aca1e640dd80e501720e2402e81511f7a17740c38917122a247c4908a63118a233c47488a10c2e3a6c2c6804504c2098c176820b0016083c77b400b801601c2105c3ad04160f6a176c0450f3201b403480671bf2367c584814f201e04ac45484748017205440b88630256002c2b7863f11610986036806b00d2019c79e8ddb16163c0407384190a12403a0a8c13d01ca0df406880c1065206ec05c806b00d2019c2ee818702a23ac46ed8f011d12053c01c80e71069054606880c1065201a403381510506367a0a8c26304c2298c06880c1065206ec05c838900da019c0a8814f06ae0bb47878e911bf2083c01c883485db298c1c48a951282034406083290b42034c067805d0b4e0bb4107835507aa2e7c1cc8989139e3aa48068a210aba196c4ea43558c2e159444c889f118a23a42c68d7f0cc201141fc853710090bb685d8e1d07b509ae13582e98bc21734527426b81e217742e68fbd14c6292c48e849704d61b64524426b80da01ac3728a451b821b2450887430e56453205dc0f1017609ac17682e90b9a2552174c38907421e4c1748dd885db09ac1c480bb01e23ef449088a10bba298c17683a11d6d0bb67de8917118a298c30b900b082a259c88a86e50db2257c6e0896284d70e24176838901ca17740c38a63041a09aa176c31b12cd09ae186806b00ce3dd205dc0f101ca02ec1be80e5030e09ac1c4896b01a20304035832904ca3c04174c20d0bba298a135ca9504670c6c1c440bb817603c2115c7f10ec902ee07280bb06fa2a2205dc78b0b1217842ee85cd12d6298c2d78a4f1a66159411580bb150508ae3cc838907422a54035806d0d921d0c02e87290f460ebc3658a910d021edc43582ed039e077c7ea8fe3046614443208543065e24f425341d3848e36a20e5c80f024d03c62ee80f0824f187c80540f181ca0e2453181d3045616842f085d7030226cc4cd8fc30f22185c2b281cb122e245448f88c5119e23a4805804501e209ac2d58dbd0ade082c87040f194c6185c7e189211142247c47489190f221e1c1c4863f0c7619044d180f1128a40344c687bb073222944d7872b0e5a265c754896e81e3185c1c4893900d601a403383a1041a049c6ec866507ae03c4174840d1b3a09fc75541cb8456298c0728d7f1196247c7e181ca845702e478a41d3830e03920e5c37d136503ae1cc885681cb03941c481cb0456298c1b280eb144a1e447e1891f11d20d544a8820d03a636f21aac06900ce04245128fc312422284104817b1aee30944cd8355137d03ae2e680ea86cb175c07541cb81ca03ac7a585d71479039607585dd07123d2c07281cb01d60344067806d00d2019c53183651aee04f40c58c25041217344e783cf149e0e6475e8f8507ae169c20b43659e96298c1c480e5039603ac034806712d63fac69983a10b9a062c1eb8a4f024a35120e5c0cf00d601a41d2836513660e9c4e78c251ff2248c4048125027a063436f896b1d2a293c1e98a6310aa)) (q (ReplayFast.packedGroup 6 0x3b5411841d7874e274a0e9c19312ad073e3d38366839b1cfc05482de8363000c3d3837083073cac3c2415ba07a122433b87b482ab19dc120412f87360e6458f40b38f461d3485e89e680fb418450340178162263c02884d280230d0c0ad806e80133b5400480b3002e004432385e2802f02cc00b812f02aa1a2403e857d066e3842008c0170f6e002462c812f02aa1a246448c61002220743e487bf0ede3f0c48b88c51b7e16320aac0170f6e321c64486d9190104be3db8270802f055400b868b0e6a002405985e30afa1e9432888d100221fa43e5812e82ab005c3458735001202cc3238623002220ac3bd8933025f26b43014017816604bc3288009002e178a097c4570f461d3400887ec824f000c0b7881f0069005e05986230fe2191c03e90c30022202438687ea801301f40598577111618940a1859f002e04bc00481270bb2115a004c0030f461a443a6878506820d0c8738bab00120e34304412f8166172c03e412780fa02cc0a18003111615dc312859f08823264873902d1b5205d40378fde802f050c05985770baa170c2ec86250b3e005c03e87bf0f6e30346448c6118e63f0c48f812f11d2049c21d86bd189e2b1410690250cc9049e093807c825f1edc63d80b30aee18940a1859f082a01f43de876d122e23bc0e9869c824f000c2bb86250b3e222c14b8c990882415c87380350f0a06bc42840978006060a008c017024e04bc608837d024e005c0978c110f3601f404b8011016504be00b812702571bcc6074127812e01f419b80b3024e1ebc095812f0e9a1a4408787850afa15dc2f1412f800604ac093809700fa434419b80b31f8e1a2c50a825304b605ca095c127012e01f41e480b30ef61de43ea87a30d7a1f7c3f0893303ae3f1c39a90df1359049e04b807d078e0f1400b81270ef21e8c3cd87df04ee32145c18c8b1092099418d83231a95049e04b807d078a0e943b887670f823a945c18c8b06360f5444d887f06b2097c1328489190904263a6892c8023000c19b834d069601543f780cf21a21ee42ef902d026a05fc2ab80b71a6235b46b38011102a228c17a8d690982117c3008380812f0e9405980170f6e1f046068c8702121bcc64487ef127e31cc18d83d5113a227c24b88e9012e313c1be897f06463562087c6471e3104263db8c870fb21f7c13380e78de63222059c7b918de1ee405986f318e102ce3dc80171812039c0878b29062e02cc63387bf0f823a7c6b98639074a04241ea875b1262227a087c7b90f6e31b403e892d054a31ac3688c688213039c3dc801718120ad418b83231ac9039e3dc87b718da042463740b381ce1ee463780b318e2005c60487b718da1f0439a87370e7231a46258b29062e171c2e9810f18be31546b985e7074a2332073c7b918de039c087c7b90f6e31b4084c74d0dba31aa073c7b9016631c43f88e9f0cce1f3a059c7b918de1fc43dc87b718da1b9436c8c6918d61cd4069874d207a14143248ff4802f01f43db87b90fe60ef405980170c8e31b40738c71021202cc00b864701ce1ee43d1810e802f1ee400b80e718e21edc6368c67016618e403e87bf0ece049c3be87790f4a1f7480084770e2a403c39b8552824f1ee400b80e718e21edc636807d077a1fcc084c7e70e9a0422073c003130201f200bc00300fa0ef400b87b70fe61e8c3f3874d190e1bcc4c08c88802f01f400b80031301005e059807d077a1fcc3db80e71912005c22b40e7816601f41de87f30f6e115c00b8c810db2321a00bc07d0e6a005c3e740b380fa0ef43f9881d024e02cc07341279bee1ee4087cc71021331ac36c8c6e81cf01f41de913f1bee178c4598532816742ac3bd86231166180a03ec7bb00fa2ef405982bd17a902ce3dd80b281a71d3452b40cf8e6e409a03ec7bb00fa2f54059c6f317a501f63dd87ef06fa177c5e685d9179201f4554820d1a9205ec81d80030f760df42ef8bcd0fde17645e4807d155208346a4879b07a226ec40980b31ab20c6c5e9407d8b121eec1e887b717a21ee45e58e970c5235dc3c187cf019e1cdc39a8bc700fa0b5c2218bcf084235c2067c79b0fde0cc440c40c18f4620743f283a50e860e0c3ba870681731a443a687170f92295a05ac003028a2cfa056c1011b2d002e3fb87048007002c001837b1e96000a035c565067901a612b873d0b9d019e1bc87f909b1009e39d8fc880471fe482d4003800637c401380230006002c11389f707da0de400540278046000c01385a10bc5009e0018f0b0046000c00580b9004e298c00583791f7a245c462879313ee02e420489f7024a0fdc1048ec10c72098c1a640238006008c2e18f0a80471754011402795ce264a011ca6300063f0c48b88d701721e440058379021204bc4a6861b0e123c1438f89fd0fe6437a00bc5f71245000e095800b04d6039c2e6800b06f2175c05a85dd14c601a40338003137e26344e08fbd122e247c46288e91afe04940c581cd041218ec4e18627137a13544e54003819e008c0058379021206c42e680e70642175c05a860d0bba298c23980d300d2019c0018a25133e25547de8709122e231400b8ec1201e08240c5806b024a196c2c9862709ae284200bc99f1f7a247c474891510f6245c462832f0642002c1bc860d0f9601a40338639002e062c1a682090efa19943f4850b074a0f941ac8e4b1d8a) (ReplayFast.packedGroup 6 0x3419a83b3000a082c35d840d0b46047434487a70f921a8c3f487e70eaa196c06182050aba0dbc143811a823b003419a83b30d76096c1298543023a079a2d2c7af0416178a2d1c00d04161ebc6e085e28b431b8466c45538dc2154a071c67501c51676028805503c50e261e981e281c71bcc071420b8712082a2c6c39f07321bcc58d45538b1a154a1c4c00d000a1a2451f83890d75166e37986e1187d162637085891a521c9465745998c32183c62586f11935165e21d90a28b2b1bdc09543b18ca20ec22c9c72d0e562cda099c133061d164660b873316451636390872d16c11626390872b195916162c28ccf0c3232422c2c617228d15fe37986f7190e2f4c1488b2e8227044c802456f8dc22d8a2b4c0050d521b0c29fc68d0a7d05660ac86a48ac31bcc3708cd90c2e344a2a9cd290e4e2d8a2a8c0c501b215722a6c6f70f5e15643708c82867f0dcc19f832c8237046c3544103a06e040c2ae44539a3a0014352877f0ef2114a2a5c7b711d6428482a4549a0ea19a22a1c00506ae0f9c35243698dc232ea0acc00506d205641f345418b2a1e121b4c7810ef20da21c4c32d0d1a0e2229fc68f06c10da61b5836905122e5229cc7a7079a19343f445378aca3be2299c0b1020d14c639284a5032625f2295c87509320e741d18b108a5300cc00f825c8a4715f4329451981ca3ce426745138aee189442281130c11142e2bb87848237046c24e448388c2161c241436182960d82262c6c90d8e14a47394499874221d2229c4590b3d10be23186c8876f1734118400d8dda00321bac733126d0d8609c8034867f0cfc69c400d801a1ebc18ac5dd04610c3e0d38062858706340d487b11a010a963ab875501b500366bb800d000a3f1c1b98ff9184a015409a83f902323fb411b816e849b05bc1fc400d849a1ebc11885d7001a1ebc11882a514b2058c28942a58f5e08c428586f317f20e743dd861b0f0e001434c8551113233ac0d88c3b041a41f45ae85c10a2507b63db89d2801b1ebc11887af001a09340f682c3061e1ebc3c38335076e131465283150db21ffc3958c3715ee0a945ac431597f22be45ae8d1f0e661e3c384430f8a3207b2161c60d15a6186c307842f08a62ba20f6c7af03da0036006874d1a4107b612687a708e6144c0f68489207a1d3434887b519523cd405c87170bf61f241b0878483db2b741618bf9157a347c5ae81ed0f761e3c61042c38db21ffc61b8af716b21eec396849883db2b7453f8bf9157a29ec61d8af919aa347c5ae87bb041a1e3c7608dd9221640a418783150586245c48f892110a623a445086b70cca0f5c0f68374876f122481e874d0d221ed465484610a46120c1db80b8898b18c42e0842f08a6131436c8c3715ee33f4673820d05d1131657c8bf919d613146804519800a0cd42db8fc7091240f413683210905144e2c585150a321ce428945198a2a144c0028fc713ce03d428b451595ba187c57745138a2600143d7850b0de6026428c8d0f0a2a340228cc627088e145e19a8a2906e60cc6198834a8a2b083417485cd19d5144e33d824d0de62fe455e87bb10de14460928a288a171bcc57c4509874239da282c57f07f50ade15b8ac1056e186c62b44f589821c52117c7f9045d13ce3a7884f0a46141216fc2df0a09135614884d489df18ec46a44ed84860ac226dc3a3221513663098c4c89af0a4447d44d5894a15ac0c98de50be51346106907c898b064c3d844ab86e6125a036c63100d9129e3d1836d0f09126630d820d0f0e0e8441481df11421d741ee4497828640ea24ac59f00e215ec2bc8255049e00d2169c65105a5124e3f8867f1ed2206223cc0c51fcd0f7e3d1874d0fd90efe1df90eb07bd11d65d688810c9a20aa1e5c18d20c906161e5818484cf24844508917110a2f3463a8c0b04ce2df222fc0a9147509de148844e825f04bc5de839f1625085e1a282e28193032406a80d703fe07e413b821709e61d8222dc1ff222105360d986df0e8e36a2001c00302990b9600182e482e7000c0b9416f800605ba079c00301e5066600181988537000c14d44598006117a224c0031275110e00188f6883b000c2f744198006167220bc0030e05103e00186d4881b000c336440980061e821ffc0030d69045e0018116842f000c10b436d80060db21fdc00310e50fe600186948753000c1d443f7800612aa17ec00305f90fb6001908687cf000c43643e5800636b218ec00306390f7e0018df28773000c1dc43db8006338a1eac00319b90f4e00188f487a3000c5a243af80062eaa1d6c00312110e360018b4c8713000c479438180062cd21bec0031519051e001814686e3000c53c4367800615221b2c00319650d6e00188c086b3000c1fd4357800626621aac0031e7d0cc6001892e865b000c7ef40db8006036a194c0030a9900d600180348643000c7da42f580063efa176c62710b50ba631d856080f301e455a83a3163d0b8632388ab0dfe181a16fcff50d9d0b5e1cd910a85a71e942d942b78c3e185c56142a5862e063a14bc29101810a0e197868305221fd213bc00301ae3da410b4267874e3ecc1ea828b061a0c5c4ce8b2a84c739ec3b5910a84bf000c3d1864b1cfd087e09e8ea8841f1a14740420b86e6236a0e4c6911b29071639b9076838318ec0e28de11d3a230c0e08678838b07140e4890e83e7))) (q (q (ReplayFast.packedGroup 6 0x186c837432b8bba0022068c14901a2406412d836884271614097c51f202a0094109910b0426002400687870ed21e4c23f8bb7161a2dc40978c9685a30b4419545238ac2442a26dc121065a102e019840b05e90c863708cae82731b84689407b801210d42b4825304b6001419085d100f600342e0847f0a3e136c88587b70a4101ee306807b0e7604e2290c6e11a51136e00484350ad2096c00282530642003434484d109b5147e004851f0b12154c12b88ae8a3f370480a8b388a2b1bb467545118dda335226dc7a30f09134600283aa80f31bcc00485cd00f10ade12d86c080f3003423f80090a22370480a8b39056e01e426d910a80f32ce488580790f6e2c0203ccb391052228403c8d17188613445b345118de60c6615b84d50f2612ac3db910b09560c6450b44f38dda343a255c6ed1a450c6600485cd09aa1bb4687858b0cf6133452c82b7001211cc006800519d63ef448b891f1242231447488a11afe049418c89b706f2353c1a6825507570a4c2308380863329ec53f8d0f095608346de83d707ba190431f83ab0632151a26dc26b0425135e37984d689b31b8467744998eae1b1a15bc00915a2136424c8dc10dca0ada26cc4990db2136430b861f15e11366666861b15bd135e3708afc88f7003423d44d5801a1bb45d742118a3e148410844ab9a1e276457c449989322b8430d8cce8933185c30f8af286131234184893488ff1e443c98b9a88f71b845d9447588ca13ec3448e1905ad114e0bd8c24886f09540a08da886630cdc1988c24884b38ac7ed89651d91098e34284a504c510062918651103107ee3c781fa827304e42cf406f868601ba1e6c05f03fe0eee73a834c86df10dc2128380828b0d2c1a88145070102d605a838106990cfe8a282f48653118c32d42d78f521ac215bcadd0a2a332a004c0090a99098e19784d683f71e443c98b98827304e4229412f8e863a0a03cc7872052152c48b401f8c2e442a004c009202a07ca004c6f70012007c00281f3067e07ec03c82630c66052416b8c9904b60e341a2832d19ee0ca40ba830f034a1e4c2ea82b7025e442a1b4c25306410b5e002837d21710ade2cc84d918cd0a1e2bd832c84c7007c37b81f303f6098c3798c510c422b1a131c6f7050e098c3c9833f0012442a143c6f3165e0e8c56342638dee0ca2110c22115aa184c57542218c42185464d420b8c8e017c41541fb8d12165a0d8c1431b5100de01b889482af11ec23f8e04825703e474940b78356055a03cc29b003f07cc80a801f0dee07ea00fc1f30d121bdc00f8079016e091c0d8812b067e00340a986f300122e045978c510c3a3e620d8c12b001a00942bf8025025e0cfc00487870362312447587c72216245c43c87930416240458341b1804a04bc19f8009099a428c11084150c2e098a05bc0790dee007c19f81f3001a42e469a84150e7602dc09782870c3a301c5938c4f16f606c45e340b7866e1b5c3d180b680f31bdc00f833f00f204ac15b86f300121e1c5978ac70c3e0c444b98fe11dde318a15bc009001a1e1c15b88eb122e1bcc105cfbd1701007e379800d0dee2e040f9801f04a61e4c597833f0d12082c16b87f9165e321c19f80092052245c46288d706d2314430e910b07362f4c19b8f95035206346608c6e86d31cec8519027082a04b463742d7965e0cfc0048c75004a185c16b8bd2841700345c0879300122b1c10584da803f1bdc0f98d350e76314430e90b920121054597833f001a00141b48ac7003e2cbc19f8009004a098c1cd8bd286d3187400483a304c5068e23a81a30c8e20621b2c36507320e7c58d436596460e6c5e140538e76409a00fc053003e1014200829306c9099e2c0832c8417187c30b820b004e2bca110c02516fa31341338fbc84271eec3db8c0080a7084c719805304410cfe19f8c870e4e2cba194c00d06510cfe390872d16590ca63798b80850f0024131420b8c3e187456a4205865e13520f3c0d50776193a0d8c29108d906161b686c682bb0a4c2338380801b12ac006411d8d42150208dc42b2145030e1e6815c801b003406185dd0a99038e31190c2801b030c10587a7001a192c071873513ce40f43a681fd1fea043c218882281c7003406187f10a7240540c280050c96036c0d883230d76096c0718dc1065235dc03a82250a65038e00281b10b2a003480a80c3030a082c35d87fd066a0ecc206864b02363fb42c683270afe1cec38f856306461fc429c80db06e635dc514822501c6049466183a5067a047208dc33507663eb45fb40c38f4e003400280c30a9a046c3458735142a07f412984270a920cfa0accb9703b21d44261411b801a1aec3d383350416030c08d87850ac6096c129800502e6095c2a985610362166c1b98d771452046424c8125064e0cf4885879106d1046e12d869f0d420dcc0ac40c3866a082c3d3800d000a0ecc061873513ce40f450a81fd09e603d47fa840d0862130a061c00d066a0ecc00285a30186323420686ba8187003480a85a316720cd41d98563000a082c2d286bb081a030c1d283c5064e046c2c6811d0a220cf208ec787114a24647f08fc316820c4c65e411b801a169435d80c3078a0cd41d98005081a40542d18b390ac606c43c3832704a640540028d77089228a42958461024a242c2f4833d11fa1d0c5908c1d18262efc61c8c1e8187) (ReplayFast.packedGroup 6 0x6fe3d18dcd047e1312082cae31482324c172853b020a03dc0df8f16803b177c042801d0db633c200ec5df06f2089c1178067010a09ac0b183c303de043c0a982fb0ff200743ac80c706490076007816304d61edc14b8565003a2a945598aff15ae1e64197868508361dda00ec56502c609ac1d2837906fe049409a81410b1e230c83086db15162ffc5da83e7073a0cbc1c1801d17250a5e36d8cda821f115c08786e719d9043e3d1864b07861c841d287f9021e1d0c3f184cb0802159414b86e715f50a5e390861f1c7a1b9c2c78a8517f62324461831d073a23f4830829716bd10065718cd714822f7c5c88683063a0e7419787f504730a445a1410f8f463734087863904721b9c119431f8c3e1844576423395f62fec5d882331a0508e60b08ae319ae2f7c5c88cc90d061e640e888d4810b177c03383a506f208bc3fc8227160a33d4670837f0aca187c092858f1186418420f401d86f23c4439e825708020c7c84d84450806021400e8ff90471107e5828ce10c3e1594645826b02c630145dd839d065e0e0c3cc841f0522349c5b584db863e136a26ec2bd0bc5107e3db8683083d083e6bf85650f161e64197820e864b0c9426dc26b06f23c4484d873d04ae100400e80851b5506fe77e81bf1cd1132e04180f705ad09063f18240890b049414d8cdf08fe09ac601447f8c3e1eec1ce833c88cb3f442008db286ff30941a883cd20be0dfa138c2bd04e110ee70284851f190e4e518834a84a3331c30a8ae081f31ecc1c9843b0c621cec64c8e0b00a2000c12880ab018e03e426590108217042c60a8615156d10b62bb842d080618221d8c3b110b612dc0d38034825b2384096440184b240cc12b8f110696050423f43bb9932119215fc2651a9506561c981430329096612b873f069e09643c0909884b3095c819834f081e1e0412c41ef857e0eea096c7a50801042e3108613157101162b38de1025a330425285ed008a042c0f7884a89ab0cb41f39158843f087410f434382860d0a268c19301d5133e12b90331b5212ae09a835a826f1a2409b441181e61e8c23187550d9d0d8e1b1816f0c7a1af40b98411006910e621d825304b6000a0dcd101028610a40dc906b030e3aa2219c97521b61f541c743b99c0638243808dea80b710cc02d438d84ae40cc788834b084e10e41c0404b8a0e012a143c43b01c9065621d838d08520a1c0ca4343877240cc12b83431c4a3264220838086830d041518499872a032c36f447f88560e021adc11b065a0d6a232c32d06a910b62bb8b69099d073602a84e682930a3c0a440ad84a6224202ec05d015a0732147c28f220210b41b443d1885a0e021d7d041047a2022171cd85075e14d20a4ca5302920b8c14743bfa0661cf43538781229e0f421c6c841072614fc3d94343934e0e3431687810b6d06e63c181b8816f0d0c05b43bd877a0efa225c39913d50d6e08d835a86ab0d54068420b8efa082a068d10101a1073e3f981ce811f101404744478c4e111a1b1c03112e1046e346811a82c31e1c0b0420386c6080a214c5790851108e1c5907e87e71eec1f9409f83fe027a20ec41b09b90eb63bf83ac8833021c20e4409868617c21ecc39907b10fee30e874887db1ccc26f43b9a06610621c6d03308110df688683ec86d30e340a24355a2020df2195c4130ef61b2a105c783041622aa18cc05708950ba606b851885af1d5417242c38f0610a40dc41e78fc642c20dcc33906c210f41c041b78f462024491881d20fe1f9a081c3c9078e0d5203cc3c9185a2072025c1b91835007e3f886471bae277c41540098012007c025807902061cf412b86a70d5a1e0420a84351c4a0494379847b0b421e4c16141038096405403cc0790096007c004810305ea0e8c0db84d6820701e4025801f0012003400286891b820adc26886f30bba06dc1bc882505ae0d34129900503ce04d42a18357006a136c36f87c908c2104c25e8103077201d424e40798096007c00482e90e7a001480a82570b361ab41d0843900f2135a174c0090bba0ba217ac6f30add0ba600f82e90de60c62174c6f3120d0a363e68785022a0a32161c7c5112d012e195804b0de61352025c7af1a421bb43798d0f003e1f14004800d000a012c5fc833706d22be409e80250cfa36a412782f50a2a0b0c1ca897503c2076c314820905d234021b4c3370f8a003400283a307422d7461d843705360de42888c2506623ef409281350816245c1fd88c51d361452025c399073a30ec0258af885eb11943d483d505ea41a2109c213155e0e845e04319804a0d9216bc2d715620e6c54f42d7873a0e8c58d421387320e7455d401f8de6007a09cc69308c2108c2c18fa6826f1e8c0b9412f85ae450464b407b8f46126203cc4fb026e0d5c204401f803e1354006832b003e002423d8079174e37045c28619025d01e6195807b00f1007e10981390656002427984ab0f6e007c38f87c30cf6296437685d7015233547de88690aca173428a401f8f26175c279801f0a21012e09e837922ae086c6a7829309a21194025805119fd084e09c87930656002428f85d7063237041094319865614843db8522836f04f41bc91570436353c03483390676096c2a187c90f9a0fc41fa81b703c504e6195800902720da42eb831886d33f1c09cc32b00f601e43c3851f0a421edc26b832b0272)) (q (ReplayFast.packedGroup 6 0xed632384fd0f061df41da4403884215ca200c7bb13a5042e0ae8b25157e2de460c8c2b178a042c6188205188907e633781f8844334bc65b8bbb19ea2dac58282211a1a081460242458e8a09121ffd03307cd0fae3dd87b718050abe7e982af0fcd07e640c81f90fd10c2614883d881af0c24246864901ae43321e8cc31033a308a1e6c7790fa21c521dfcbf3074e2ea21dcc3a107322aca1dac7f1034622aa076c0d901d90ec63e38fb71142372458e83a7161d02260988088840306d40ff82010fd101fe28e8301079e00cc03f43a38e661cb465b439b864a44221b0c4071c9909c63f887830efa0ae4201820b09863e1c06b8818823f130c7c3811e810f09c4043809709ea00d207fc0ff06c10aae04b82ab0f0a00cc7f842ab812e00d447887150e361d4c1554383938a0ec2128c2510c3e1844575437f8d221d343d18ca901721c5c18290bc83bf14f40ef42d38c4a170416941f79cea07dc7b48dd6855b191c311817b024d05760ae82ad16490bae7ca80d50dbd0ab60ae82ea81ab035415680ca86f731141cc8c0286df337c5a18bdf1722386c611432b86562af219fcfe1209a0e84559407186de01c2199c317089d0cae3728212860f31141d08b02809301245b5872916bd0ba617489b085f70c1c17d432588820f4218fcbfb05222d7a174cfbb19a60ba4263427f84fe2f7218ec33302de1812183c39b073e2f1217ecce100d633d217dcb1d07322c9213fcc19170e2cf470d8cb48473337c11c8bde803b1a4c00e86c4845b311c1cc8c0482af055c13f8d26810b1a5c116808485f31a4c19542b18e220ac2175c3a115410b9e6688ce10a7a324a172c193095909fe394872f196d08ce18f8cc90c2a2b8a108ccdf196a14dc67941ef97f62ec4692832f17f6296c5af41cf9f5609fa0bdc6231c5105761d1839f157d055e3958729195505163e4882c816b0cdc1c0822d016904a67ac833c823f1d443f5410f88860b941e083c3042212c401d410d88860b941e6810c81e31d04078410d8caa07ba07fc4c10a2503ee1198cd6817f1ee43dd8bea816b1e040428380813b1ee43dd8be8811333845dd8b051a1a02746024085897203fa041c4bf076901b62108ce080931cb43988d2680170de400580fb0092002a011c145049e095405a400b80461724005402386f2002c0948085095e043412b824f00461cfc00587ad066a1afc03690e9010602fc17540838106022485640bf866a0b9c1ff406d821a01b40114089811202fc06684a1007504360e7808481bf0c1c4328ab28183043c4ae4085810a0de40608023069a0cec1ad81f28183021401184ab04610216868803f206607ca011c16306f2002c094802280af05a42de402386f2008c0608c25069a256406f8057010a23b206fc15711d9030606f800b01820d1c02a813503e6095c84084d481830de4086402381be0de40118351069a40fc1498379184a0d4400585b50b62062c08f83eb1039008e06f800b03e61a240118055068e094c12b90810181008e005837906963fe40f9829b0282008c2338e3307023c4401f402380160de414d81f306961e0c0bd815d1c6600b43d486890046110a0aec34b0f061a2477987c900460fc2086c34b021a0ce483840df86f20be41a880df14621fea06fc00b06f20be41a6835103e6096c12b80df02b9055e2ab815685f30de40bd90ce804705a401142f7865a34743e68c9882531e7c094405780ae15b215ec257077d0a5e37a86e31a5909ee71282570f0214b2133c2f9032d0906708915904cd081e10380bb8176023203bc2530d12030201bc03700ed081e3718afe8183323c282803480471ea412085bc801709ec1bc80c106f209ec005829700463f944ed40c9840e032213dc2bd00160a5c3fc827a852f0a6c2f1427f9916314c29e8c7684f7086c09e820280170a6c005414b8d86052c20b40858aae021206fd0d1007d01de0048076803b1dec209400b803a037c13d80df001509ee50a823081bf09ac06f410182020bda06fc2bd0ee60af400e823104a6095c13d8c270a3a037a13dc1fd0e6a1a2c0ec804d09d23fea138c7170e32022404b422f84ca1092113c74d172d002e1bd800a84070de407b83f083df12f430541bf80aa08ec3c284590d1a0972087c10f04fe0ee2087cf5f04f63dea00ec379003a01240df801c81cf039c64340679606337c601809d1a15007600e882506721df41bc84af0252043c838810c803b00241bc801d03de0af45818cf319be178c7e8856500ce089c24280f683df007412b8270837f0de407dc7f301f5043e1bc822f0bc50076004801c81fb1e2c22840778ab2322a024c351009205dc03b80fd219d04160208ff708d503063fb80c101f703ec85a40f7869a080c0c5405780ae01641a840c182fe0d42048c77f0ef60cfa042c43b090e12046ff401d89ba177c0338379045e1fe4113826b003a07cc5648bd502a6136c1bf8c5316620abc0a08291012a371c72f401d80ce0f0c1bc826b03de058c04285df045e1fe4113810f02a6003c00e864b0f46041426d82af077a03045a580f717c22b940488c9481830abc01f87a302a60f0c0f783a50aca06fc3f184cb05fa03045598ad7154214ec25440c19c7a163c46488c3117623f483087210ff200fc43282fd1bae03045ee8beb0a76106c4bd40c181820a44587890516a5) (ReplayFast.packedGroup 6 0x11ee0a98017028611ec27081f78bba07da270c009001e0fac810852b021612c43c582211222418436e844e896313a457144a5894a2c9223dc017084e0d2c129868b0e6a110409a83f703f911b65918b1b16c629b4586442188423252102c0df040910b62e8800a884f060400bc017069910962eb868701c909ce1398c0517763384197878b095909ce2128b2518822f141398c44884b3f442d7832306360b246ab835e88030c8c18d83a315a20b9416443dd863635621d8c6e10b25075e2958b0f163a2a8459281d716ad092e5508311049501fe5d48d1508962fca00bc0171a41010e1888b1a802f0de403f8043002e00247e88207032a12bc2d783b0840f0de40048fd1193e081c2eb84af07631e2c1df835f07610efe004837598821b74623435f80120fac7e8841f134a08341df8948840f0de4004832306be1894072842d040e063455f8ab315fe112c552435f8012327c1f58fd10a5612bc240878b09f6269420f42078c4a15dc072842d030e06244c780bb04ea0d7c0178d8a802f01fc3458735002e018e25d84411429005e03f804306f214ac00b82070bae2b4403183a306ea2afc1d8c38505910dd61918a15048e28c41728c23164a2f1460c8c470f160c4c3dd837485cb0e8c0f88ce10262301468d878b080107c61d1831b05ca08340f883dd05ce14f444c878b0d322f72172cb571752345404a8ca280c7135c03f90850d160de4031834f04a6096c0b987d1172e0a2c379847b1ffa11b42cd406380fe0de410380170e6a421434583230d4a28542138a3108820cb43e785f900c605b40b880ba840f005c1bc8323142a28c40c381890a9a081c4764277830e375a021cd210fe20de413b8153002b177431186470fe210940c3877b1bae0054301851b0ab61d6402142778e6a217a125cab3154a09dc58141c79806342c2708d2a81c302fc0708c3d164a2afc60c878904960dd41898c4681c33e8402480bf0a560b943c487c7083e2044446820d089e2acc5368aa480ff34841bc852b069e091c03f80e1032a12140e380899a1a022487e8d1a838f071c592872d0095071e456831b094a1cb40e382c995c62acc552878b209d071e39680bf115a14ac274878b033a242c1d881c7059112965878b65163a2a842708b52890b074400443b996aa12145cf41d193d21532070c379048e14ac1dc80bf1f420e8c0e8810b044212c428284af01c21e2c3e3841f111a047c252827e8a0b175c27dc6f511d909860c38189017507461dc83a31f420de4295868b0e6a13d4220849f0096038427d8b04809702fc6188c23157e30ac5e28c3500961e2c13040e187463e8405f852b09f62bb40708af515ca074429e88e489f702fc274878b1eb204a4488841f037a407c10685f319f50ee612d825300121a2c39a844109ea26b42a181fd00620ee227ac7350d1611040fe8d1d0773208c5d1815880ff0d3c12383790a56054c03f8009064e3f4408582210962175425782330f16242c3e388fd111a09fc227914b0772300a03fc34f02a61fc41bc868b0e6a11040a889ad00fe07f2279c313012b099404a8e5289d333245c88cdb17be13860c9844a80ff109c03f8158823f36e468c407f80fe047a26fc5f51b95137657d8b5f1956025404944a391862fec80f84a2845f34ac5dc822f1605136e36e8b6489ab1b7457f44d1894a1b7465843a387462cf43958b6a84e70c4c13944c78ce63eba1ecccd10842328a0d6c3c903590cce24687f10c8a07fc4ee431f9a4e2d7c18f8c3d17f60ccc5d840c98fe212341bb85c501910c5e57d8d2716be0c7c6888c3d17f62ec4106831707b113165d4901717390ee65bf8b0309a2342a109c3b9157e0e745e241d38426074a170c7f10c961e8c170406d99c201b419787990aca1a0c3bb43058f4608ac18286c689870dfc24442e18c8e188c17089b5103907e60fc81a303b912f64d487231b3112e6222834e8963341c5f58b531a160c5c13944af97be2e446118b4319c208e419944ad980a2dac0988d1b171a34ba254c0bf0b5a04a2222c7370c6a1e0c3be8781067602d415c80a7097628ea061c7a701850f462228c3c833b06741dc83d11789067605f85af114a067449444939a0633b4249863b1a210f462d783d1157d128e57d8d0319da3c14688419d918e2374251819d15c62b946bf8af4833b12a40ce8ce51afe33ea254ccbf19923c1466844a397be2f846bf8bf289432c146028131177624146864493987a111407d443f8e761e041c0843f0d55121e314850f0ca2049a242cbf118660e9c5d34481993e2afc60c8c3518461384608446b95c63424576441d996e3384645841d1a3508165ff8aff19e2341c5da8cb1040a2d9222ccced19ae35fc68841f78fe2191c31181f70c0a1dec212444f97fe2bfc68389ff176901b60368cb683a702fc6558c3d17f6349c57d8bb11a0611140e98a06888b2fec1d38bb0833730f46928bfb1762066c5af431f863e3492174c5d70aee189417480e485cb32ac5fd8afb176234446818b5f012a0b92220c71b0e2a1d4c7d744258c46191c21243e9952625b44e8898b14460fa4530443b95460e9c555442583f2124a06bc7f101ad107e17d8fb7076204c220dcb7317622c3c5d284a31771098e05f8b2516f2310460c8c23178a012c6188c450f2e1e2c131441397762dac6028e1b1a5d)))) (q (q (q (ReplayFast.packedGroup 6 0xfc00580170d12052c3c2840b1fe20de41a6417786f21e8c221823f0016372c32a83bd00ea088c07b8141026a06120b5c00b0d12052c3c2840d1049052e15b83aa81831e8c22183c30fe6372c32d90e508c6149406083f51b8a01cc0b581770f0203ca094c4e9003d043e3238dd70452097a086cfff091600ea085c00900c7007c00a87f30f461d343f38379047e122201ccb9716de08f41fe401f802e005400f8039021e018c1258c4680c73f441f585af0a56018c257824b06261e2c55f8b79178a30ac62287c7065e0a442b28879111a0e1c16381c308fd039e31d83f28073130c004401f802e00543d187f1098600e487d86470c46007c170881d103217740ff88ab0c0e139427182310efe103435540398bba0c8c26180090f461fc41578201007203965b58c05160a34bc6238d0d0522064c1888eea80730024257878b04663f441f58039164a2c3c58e831b074e0cfa01cc009095e1e2c1198fd107d60c8c2958313004e0b24284890b12221bd444c887720c2039c5c18bd50072261a013cabf178a31140138c30802f0a6c00b80150f46042c2bb888b02860394086894305d2111c21e8370821b222c34483250a15042e2ea8017021a3f441f580df1f42042c18b8789023f244483086e90941042e7e8832307d6037c0ca810b04420c6c2eb81159f42155c0e78d5f12221bd480f8bd518e231dc5648f0518c903fe2e88230804f0a440c98eea802f005407f84c30f461d3400b82950d22009a086c009002a04343d186910e9a0a5400b810f004f002c3f98dcb0fce0f0c013865b08c614943da8dc4804f009c285410f89860052086c00901ff1fc4348874d01a610b418240718fe2034c3a686910609005e39a8b6f03922b647fa40159a420054005801706f20e3200ac0ff00e2005c00a8d210012084c1f5873d04ae017c6d980fd17222ea45528bbb16f22e1c3c5820d08a103f60048db30b5e0fac109810d01fa1e2c66d86dd19c103f647589111132418416d83be80fb36cc6228cdf196a3464697811f01f9017e81984ab04b1005603880ff002e1fc47e5805f041600540fb834c80bf00246d9800f00be0fac0638b510f16071c03e8685021e2e745b98aa517762e1c1228ba4821f1a14109810d065e23fc36e810e80fb084c658807d1a59043e44384a0821b2ffc36e8c04820312ec3138b3b0c0e1dfc3eb82f281ff005c029c0b51a41010e0218a850926014c0928379074a0d343be844281f702fc0b088ad15662fac5f08bfb17e62f7c602863b0e520704254847d037a16a203ecc4100fa113a07cc3a71291031e2588c22816b095c50a407f80fe2fca055c20d110501fe61a8cfb15ea064c03f4071802e0d0c690405f80be2e743ca8bb480bf1e5c3cc8cf080a734446768d030c7603ea013c3390efa250c31280ff00e1005e690801706760ce43be80f900161fcc01f835702020d1412d832d08860f041e1805f004e014c05a810d018e02ac087410d8eb2196c6e5405f8252052c08a81011c82005c1a2834701f21df401f844300be0cec196800b0fe61e0c7a8829b021a327c1f580df167208841028d1919be32d4117878b04121142086c10d00ea088c101414b89d203e2094c009022b005c07c803f0676002c19c835703f9040600b833b01f2002c19c803f06ae1e0435440f9802e040408a8247068a0d1c12d815302520024139828701f104a684280b4822b1cec3c086a68203005c0808115048e0d140a58009025209ca0a5c115002e0cec19c87810e6a11041fb86a4822b040400b8a150252002408a81250496075a08ac351040e0452094c783022a18946c183250286039208ac009193e08140e34101802e0cec1058101068e045400483e9065a13843158c98822b040412d801706760ce43c08735088205442884101802e0454105810109c104563c0873504e2134a080c33b020200241f4832502950406842832509a5010e2518458802f34840ce8507002e109c021834b0fe611ec0928053098e040400488ad01be3f44193812905fa1b7466d41018fe6014c1a580550d160aac0808114833b3484283847b15a2010c21387f3002e0d2c02a8125041e037c13a819d07d60e8c17e86dd19e201ac66d42758746037c56886370f9e1cd410284a919bd081606f82210dba0812107c017084e010c1a580550a2600240cec34b04a600fc3f9868b0e6a05cc3e78441020217d4158851d0fd5040639a8b970fbe0fbc08083f080873484283819d08f6109c021801683af00241f58c3516f231046158bc51846083c622406380120fac5a1878b03ad010e021827500c60dd4125c5af095e092c3c5835e80c71cec345806284eb049402185af0a560e8c13a8c3518562f14611878b1c5e35fa13ac04f00860e4c2d783230a560b942008b0483f71cd4144827480870024345873500c607ec2958ad10772166c191910b0f7635641ee8042877307ec1d88591076240a448a892110f62284236907d173e0ee4399820d0875071e0048bb9188a071c581419d9a42141c23d8427002e04940a081350a2a0aac004846503390aae39d9085010a0aac19690a68a2b141c23d8017024a144c1d1819d833a012c3c584b08a27005c09a81410a0e109c004868b210a1cd415590a704a61104288c5431359141e0a1801688f711ec2ee845688f711ec274c5dd0015) (ReplayFast.packedGroup 6 0x1774131818d09f601ae6028bbb089634b201fc00900ce34842428009002a04f401f87a30d221d3402986cf0cee444c05989e706020f3c3e6845a807f34842cd8015001202d4191806b00da32340fd803f010201c43dc87bb013a2c541898be5057e2db2040c6f306c901c63c386f311d621f444c846d0dc22e7c5fe83a7176500fe1d8803e80db0d541a184f480d7002400a83770e6a01c4690404b9c6e0202023cbdf209e2e42010c0211a35010e24687f10192277200bc5430a99005600a80170b9a002a013c31904fa0d3a010c6dd1a29005e0108017157a00540358bbb180a2c1462385c91a3602ac0c6819305da3432010c017008600540108c47004e0022010c017157a010c00a8021004e00241f584bd1a5e04c46028b05196e349c3c4868313a6346c49a85bf06661d0c67085311a19008600b8abd00860054010800907d636cc0988bbb180a2c140238d1b13a602ac3c5818d032633845998d0c808f005c00a8043004200243d289350fe20ccc80a820106463f4c07240218d121e943a68053172e2dbc02386ce802f01ac01080c700d6008400a8043004e12f41f58213002e012c06b81610b5e01b206bc5c10461031e3748c3c80db0c6c16480f90dd22ec2013c6910e9a014c32f402180d6010c01080271b8200be37a8c10804f01ac0368021188a1c8455f89f307d6084c02180151832009c61a853d018e1204611812f08ea0adc3c5802f04a62c944ad8416818f009c035802113e601b40218689002a1e941cd878d018e03061898b24804f01ac010806d008600543d287f10666405410082af06462c941898026804301ac0368043002a0c6c06080d70042017c12540218d12210422a83470041035e1098015091a16fc3f88333074a08cc7e58fd100fd030618d806b00da010c00a87a50182405418d824b018f0c8c64f8db307d61a241098575004213b419c812f0aae073c7b38d5f11d61f1c4948903111a22f437a875f04fe32245648b3118ee1c041f640c19b66010c1098015091a16fc1d2800f202a01fe1f58fe10f1612ba036c067008501ae021800900cf1224029c74d047a384c1bf404788ce11a43a686911eaa19dc4188e110ca21f2c19d83df1fae216a021c015008e084c02181311a5a2eec6028b05188e09943cb844b065e064c6868333134a237a021c04300a6018e02f8d2080a7011c02180151a421cf412b805301ae0d0c07e806280a702d402140478086014c0044043802a010c06b8009008e2dac5dd8c05188e269469783110611011e0218009008e005402180d70012170c12540638dba2ed2021c52b002e018c02181311a5a2eec6028c47134a27ba021c063008e005c03180150086234425283131f42019c036806b059101b62e180148087018c02180478dba3102021c01700c60c6c00a8067193e010c16483230a561e94035857d1ea207c47208047000d01ae03f80c7017e08343c5841e8087005c031801505a6010c070807e80cf0e8c39688d10949018e00a85cd0a99010e3459085073607f201fc2f50e660c8200bc5c9002b005c00a803f00864054085839d160a1ba457d4043807e018c07985af0086005c00a87a301821fcc80a897f00ce0fac08580f700d6349c5dd806d19e901ae374806a81f7108465f406b82ae05842d78d1119ae2bec5d88ced150a32ac1bc84510f8e01ac22181bd111a236207bc2111a49019e3d187390e9a019c4f340c1807e018c07985af002e005407d8161003e0fac25e804b0f8e22840608c47026226941eb40c187d605842d780ff01ee308c61e8b79018230aa07bc1610b5e0c6c164818f01ed03ee00b9015002903de5d48c3519a21e2c07c40f3802e039e1a180d38bae08c2044c17501e5012e5598bf3139230145fd8bc5041a2582021c063007e005c00a80f701f6012c1ce8b05202a1ba4021404b802a005c01f806301ee03ec5a8804b202a05840218089097a034c34186e91a1a2eec5828cf51a361e6427740d3960633cc68580e71a3102263f987a30e721d344f380d30fce14941e1865a8097005400b803f00c603dc07d80bf1f42022480a816100861ca4488804b203e0c6c164810d01f2064c26240fba02a03ea07bc03f002e03dc177821281ef00fc00a8017003e0d0c25e8063021603dc1778789017e3e8408f40ff81fe3112086c0f9174903fe58180f9177103de6888afb1762340c14d8193015630f2031c017002a1fc47e5806301ee43ec32382e104be002c2aa810e81ef005400b87f11f96018c07b9015007e042c07f86e91a1a2c146708d2f196e064c0f5410b980a1ba45fd40ff8fe2005400b8fcb01ee40540b0803f001e13a40e940f7802e0d0c07f40f181e22bb43098ad681e3188430a8c9c81bf1e246228c310d063f542b58c2a80cf137c7fd40638fe23f2c3d186910e721d3406989e710be08ac0fa8154807f005c00a8009003f1a4439c874d0e2e08f42444017803e00fc00b80150f46018c094810b01be16bc033816b02c23f4401f87a306f205dc2218743074a07bc3748b6b177630141418d2e81831a0c19783e080cf04a40858063002e061400f87f301e200fc00580150f460de422183c3078208fc1b3806705ae01d411180f707ea050409a84cb06da043436540678f4600fc22183a50fe6080406f82af1b96030431c80671771061600f80150f46)) (q (ReplayFast.packedGroup 6 0x36a035c7470f4626ac134836d2152028415286ce80cf005400f813d0a1e014c00086291b82054c21c85e280b70054000801f027a143c029889100ce08c409e850f02720e04053807300b5019e21f842b2039014e6908015003e04f428780010c520d6c08d833b034e0c3c0b3836880a31df43c187f31b96239c33887e88057000400a801f0c52033c25d8737010a117408083cd0056069c09e84b9088a08dc196897507521432000c00100a2005409e827b005f17340f94001803e005402886510532127c017857d0b861e94199813d00a6019c0048b391c2a0bec2de85cd02ea155c20e81cf0001019e05c8f8107bd014e028801f002a00bc09687c90ca20a642be85c30f4a014c70a85bd0b9a05d40f9906b0f0226b2029c01f002a014432884fd005e04b43e4857d0f4a04f428782150c52020c029823b090e167410c83d300fe1fb418087170f02061c8354053803e005402889db0b9a19443d2862902ea1132028c015005e007c09e850f00a2019c035802300da178c69087a300a6093c12a816f006a0db42308fa480a70054017801f0c520144033806b00a601b469087a30bc604f428788910f061e04149896908c2118c20780a507120b64133807a80db0054017813d003e18a43f8821d076a126c86d889080a7005400f802f00a2008c09e850f0c521ce4029806d1122279c3a68339097e384c04382a1014a0e22011c13d0a1e18a4018833b034e008c0b3813280db01ac6904053849e0954029406b802a00bc15e805080cf005401780e700a1014e314873900be3daa017c7f3005d014603380510102014c004886102c2066c03583e280a70054038808100ce007c09e850f0bc6014c0a582b7026d014e03380510012020443083eb095e1e2c02986dd00da3102040c01f002a04f4040850f0c52175c1dd823080a301442618d2080cf005409e801f043a0ed46eb849b1cde2242028c067002a007c0388050810318a40d385da80ff1d4c3a880da80a31cd41bb868b027a143c02886290bc6210c0d3835709a60cb4260844080e30ce405640678bae08c400a801f0c52052442181a7027a143c17b835480bf049c3eb808680731e8c3a6803880a31cd434583691ed613042c183cd0571007e00a801f0fe6455c09e821b1a9e00bc19c89ab1d52422412e40498dd234ba023c3e319ad011647c88eb0f161d8c66f82390e0d010e26d8b6a807f09041a7402fa2ae04f410d83791a9e0cec1fa83f105760144168401f802a04f401f80430f4600bc02f801f0c6a044402280a91d5206e422f81e1041216b400d8031067604842078785048e1a4425e8a0b082a3b3c2e6807f018e16b40b080bf0636011c7f1839906f62fac2758bfa808b007c00a80430f4600bc02f803f017e012417d804502c2019c2d6819b122241841b7806b8dd2014e6028bbb065e12b2022c13d0c6a04442e185d708520b0c1a787471476029c854836d2035007e00a80430f4600bc02f803f008a007c029806b018e311a035c1611f46055c0358cb7180a08b40988ce11a4e34bc1fd8285209901ae0ab806b0732042a035c1611f4602fc03540538d221ce4029401f808a00fc00a80430f4600bc02f8fa302ae04f42e191010c66007c24a841500fe01c4063407f817e30145dd8d0d045a349c6978cf5065e1e24341897880e33e8c05f807100d61e246888d03195633b43218d2480e30e641bd8bdd17e62fac3218be080d70c6c37483d11fc1011601f801500861e8c017805f1f4601ac0b0806703362ddc01f802f017e005402187a300be3e8c17d815700d6058448588fd00ce2444830827f08360dbc49488cb203e23ac44c81bb008a0cbc1d3906d095901ae01f82fb002a010c3d1802f00be3e8c0ab80bf0b8601ac5e28b79187a30ac19784c30f32037a035c0150c6600fc17d80430f4600bc02f8fa302ae02fc09e84c3063e1e244858911083e21dc47e9061041209fc0f181dd0836022c0c6899101d62c7202fc13d0fe218bc10e849b03ba068c19d834f21b61d1a017c043007e017c6e0806b005e311a035c015007e010c3d1806b00be37040a9813d04b218d408880671fa20bec2d68689017e12bc3c58911083e4184104826903ba02842f1807108263f4417d80150f4601ac18d807f074a1fb43ab875501b6067c1ad40718cb20a740c1406780ce010a02fc01500861e8c0358689007e017c7d18071188e30d4611878b202a306429e872b186202fc17d8b2511d624441898903203e1d7c37a874302b6304464b8c45222e30aa038c043202a01c2029c7a30e9a014c4f386770d9d01c601f82fb0746005402187a30d12017c7d1806b017e01c40988ce116d61e2c5c54071807e0bec1d1801500861e8c344805f1f4601ac05f813d03760c6c00286f502b612bc03f878b122224a4485901f20c2232c43b827f008a0e9c5878bb91706261c0a59072808b2fac0228c0280d70d5414780d1068a047202fc13d0fe218bc1bb909b03f2006c19d828c80873484021803f017e054c0ca85ad06ea065402f80708087348401f83750086005409e827b007e01ac7d180bf00e301c436e806d97fe2ed466d806d16c901c66028bbb026234b45b58b9f2062253a036c3a70f160642035c03f002a0a3c3198843031a14140354043807e005409e87f10c5e0ddc10e85d50086426c38f873503ba) (ReplayFast.packedGroup 6 0xcdc005889104ae01c41d781a121a20c8c0138153004a1a2c01e80330b2e00e201ec3c7054e0c2a01cc68b0e76422431a8337229e43441ad811b0d4a30a41ed8e6b0fb22dba019c73b08620d9c1608f27096a036a013c00b027a000419b800b1122095c0138025007200cc1c78b9702b207643ef88f0806700cc1ba8001066e002c448825721a201c48a7802700660e8c14580250e6a091c0f4803b0a8600c41ed83a500860e7c16285b9173d00de3c582e71abd00ce1458001066e002c4488257048e1e1c2cd82f50dc21bcc1cf83111a0a3f3c65740278002002c19b8891229e095c61283af0fe20ddc10e87350d3e1a8c24d81890bba39bc0578a35018a1ff41c787e30fc21b1c2378036802b04d40a0803480170004013801500160d0419b87a321a204d40a0836d006a102c3c24015804e00540008337001600cc24c40279a42005600a800100164344255400b801600046d483af048e005419b90d1004e042439f84cf0012431c7d68fa1097a00f41ca818d01a605840268abf185630c46118c350c7607042d4404d872a058406581b300620e3c1e383a5021212f47d090c70e7e08c402383670096040c05182dd105a0c3420a8fe1060e0e8457d84eb15d9012e3aa842e807b1cfc7d68da9049e133c15a84cd066e434414f82cd059608c401e873f1f5a04243d187cb009a012c36483c91ffe0d9c27f404d8f961cfc3ec852707220d4c27f83a903560d9a01ec47300f201ec3aa865b01b6207406e80750716024c046803d04f201846d782811b61012e39f83910fda11dc61688bf01d1009e3d180011b520ebc19b8067003e1d1c2948237009a1cdc348874d0f0a0b7c2eb8586801700540318d21004e0c8c0008da9002a0cdc86881530e76094c456804b00123e5486380d500b605747e8818d00ba00ec00586a50ef207a4036838f074a0f1c0358fe106ce079c3c58d5f1ac61d6c670406d8ef22e241c5870f01d9002e0058b2480d707a47f0878b1ac2332465f863b19a101765a8815d115a10542188e7b08d62d0c6708c2319a2317418989c680970054345804b2145002e6238c2b1862308c61a872d0015012e00a843103a200ea013c015032a348200ac001002a01ac19b87a3004e0d0424c823d21a204d40a0803506da0104365402780020054035810900120cdc712804b1b52095412783af048e309407890c70f46434403f816116a2009c18a86370bc601b4039808108c2118c01a80830d8e1dfc05b865b0fda0e940238b8f010a0e540c6805d09d607ac1ec80fb183207044e940859b52095419b8c2521a20e2c044408382f204841ca8391059e03ba040c009218e012c039806d0bc6091c3d180910d961b241b687570eaa02dc06d8047171e01d424e81750a5e13ac09183d9079603ea03fc3371c4a0bc203ecda9056a0b34165838b011a024c01e80bb00c22afc1c289251b6101ee364832914ad01ce0b08c3d1956349c57d81df1a2101b6183807c804f0cdc8688995004e10141ac406b802a000419b806b093201b4019c1cd00020cdc24c823d0f4643440d8813502820db43c28ff1006601046c082ea80db1e8c00083370d12019c3c281b1011e1d2c26982ea80d700540008da900020ebc033801f046e1224026c337009a3e52033c001075e1e8c19b868904a61e14244805b9f2a03547e0401580b600540008437026a348439e825707fe1a9a02ecafb15da2b5c57184031605016e0008337002a3894690405383023fe2026c0d50299005e5cf83d7154208345ab401580020cdc19180150932050c027828b047a005c0ae8051009a091c011404d802a000419b8499047a0c8c0264051957e30646208c4716f213cc5924017866e126411e8141026a0c8c00482a9009a139c39a8016809b3fe4003c17d000d00561918001066e36a41238a311c823484129801501aa401459c8009031a06cc078815d218e00c426483bf009a07a4011828b071e0e947f0878b1aba337c66484d119c101360ae85d50a0a2dac5828cb71a1a33d44d2814f1a35007e19b83950196053200ac0011b523904518824706460cdc39a868b0d4a105400f804d0c6e1f3c00a815d004201443c28361080e04840ac839105161f640118b6f1832311c6158c23093e026a028c15d0e6a1f441e68b97093e0a2c0118c19188e30ac04d8c22802b1cd434586a5082a0052026c7350d161a9421a854d00770a5c476401f8e6a054400f85dd17ed007e000873502a21a2c35284151b523904518824706460cdc3c2801f10120054145815d06ea008e0118b6b160a32dc5dd8d2d06220252011c6dd0636341c66d8b65168e32c200fc7350d161a943ef8b6f0bba013200ac4d70de616840e584d8801718ec2d44001802a007c00080230ca2234401d91570016014201dc015027a007c011865109fa000414c84b7096627142be87a50c520ccc09687c9007608ec1c183f71356029c10c85030b9a157a01dc13d1122276c1c08187135500ae19187fa80470054000801f00a604f4287800b0056087c0118ea9037201741278255006a04e42f1400b827a143c0059157043604e44d58380805700ac00a801f027a143c10a8053000218a402d8067046201ac09e818720d6079410b82930276029c231848f0076140c1c483970f921d5c52b406b8e8e26ac134806b06da42a4050846300f6))) (q (q (ReplayFast.packedGroup 6 0x12746dd88ad064e049412b8373018619ec005812b05ba1f2400183f90ac6006a00fc257080e09f42a7873f20c500762418104801f00540048257062900360008a2906e60cd40b48eae8013000419a8373018606d400a801702c61e9c2958323004609b4654826f002600440a18135028242a40108199044e007c0078ff100120c9c38f873b0082007402787430eaa036c0128029001a03940138045022a240c24e852f0ebd00a619383230bba0894083852f001a039437a8c5d18222cc43c5835c804b094437980f08047005400b80010f4e0cd40088143028200847f8808f01ea010417c4021866a0ecc86a401f8d12003c352401b867a00340234003819a002432d80030fc9005e00083730f4e0cd400b8015101a07540b4834c802f348400087a7066a0dcc1b5801102ca058c034802a802b1aec000401194520002007c6a106c1001e34880070f09002e1958212801300a40168586800f02e40fa9112800711c456d40018002434419b800b000604f444880070cfa38941278008800f000486883370016000c09e85c9004a001c017400987aa15c42e684568007002c3d28001066e434400180090afa1944007818100ae0104198400f886e36a412786510afa1e9419b90d1184a004401a804102ea16f2004c001066e002c0018009093238941db40098006002c000833721a20a8c0048437026a005408b84a722b21a3469040098006000419b8e25076e002a001c00b0f4a000419b90d100060e5400d857d035e00240c081bf1ff10026000833700161e9400d857d0f0a000c1ca81af04d6005c004838f074a003c2e1803921a21be41f3401b8002005c19b80030016434424c801f1b521be403b80090b9a00ea00bc001066e000c1c783c700161e9400b857d032e1e14244801a802f0cdc8688499003e001e345803e8007000c000826b0646002c3d28017047a008480180071b51008611e800b00421a443a6865e80430004868833700161e9400b818100421dfc01f8d208043000400587a5066e1e1400dc68b1a41000e00587a500020cdc001857d0ca242c43f640038002248c135832300161e9411e828b066e43440108c2d0cae0b5421186df036605343c282430fce36a400d80770d161a846e787cb048e0024280800302ba390401183be8043000400587a5002e1fb4181870f00421ff402140218016000419b91590f4a434415483e5028200fc0174017866e43447fc8c2500aa08dc08b84e70f0a06fc3458112801f1724005c00104d6000419b90d10016003c448882f035218a435e8395200e15140b9816f063a13dc31e87db0e2602f41b1400f8002008461280170066434400782550016093c0b783371a4204d4253402180660d240108009006e00f400090d1001e0954005824f02de0ebc19b85e308e601242538031035e048c1be839502da05c41e3804b00fa03742484049802e348201ec01701a500de00090d1001e00cc12a800b049e05bc00b83370c8e05ec2538d20801f008400480170016000400780370066012402683a5007316bc0b0824902ba00e401e404d8002003c0058021002e00dc01980490a520ebc40487fd09ce25d406c830300b2178c69081b71b220512024c1ad21a21fc43238049078e051c13b84531bad012640488010fd5010e0c08da880731ba40248099134a1edc7db4037802e000400581b112861e8c690400f802e0084004800b00020cdc0198247006e00e40078c2500aa139c021838e801f005c01080090066091c01b8001001600e41d7800f00870e940b0803d02ba011c374804907f632da01ec03d1a21003e1a48e4110124304007403d8492057457d8c3d03da3492007c00f02ba062413084dd16062b5c5728ae30f6e14da01cc74101c500de000800b002e00cc8168349084900860008017007a005c0058001066e43446d481350282025c0108d210f463a848894021847a00e200bc00b00020cdc868803304ae096c0219005035e0cb400b86270e7612dc21584f8802f000419b90d1001600cc206825b04ae010c80281af07ce1e14196800904a604dc1d780b1009a01743e487cd0646016c0288021071e0e943f0860300a6127c191800900a205741a480171132098447c8b03160a268457f4021801207a4191902102ba400c3fe855108f20c0c01080370fd618e402f820d1a8e22e202fc4d5160901760198257008600240058001066e401486881af04b6094c09b85430075016e31281431931013602180090066096c00090d100160cdc12981370099014e3fd817f184901362ee803a80870004019825b04a6002c86882ad0e6a0cdc206868b0f0a010c029804d026a10642f1404d809a178a029c38f0fbe2e5a026cc2502ea01bc20c40438c4a437c02f87d31c5100ce00080531b51009e0f480c08017002c00083371122009c021824f0cfa00cc0d090d1009a18d40548c2905c6016c03283670461016e1c7899d078e36ea026c00b027a002c00083371122009c0218033049e19f41d790d1184a01342f18d210f46016c1ca81a5006a0db423086ca80b70684032897500b610240d283d302da104202dc7a3006a0db423086cf0eaa0f4c32d80db03b613c404f881c809b3094127833721a218cc24a85d705fe0ea4219813e808700cc00083370016009c4488025007b0ebc01cc4891a4100ce18a80278002) (ReplayFast.packedGroup 3 0x1c0b1852b02be17241b9849707661aec2b1857d00260eb419388ad1306202c0c585cd024a0cf4520895313ae28e451689f90f0e278a001c0170002005400180091452093c12a8135000a0932004c015002e0004004826d001614a485480190891001e34881c5000d002e00a80090002005c1368003066a096c00281368013000400b8373066a3abc0b480108007000419a87a702c600540048a29028604d400b800d04de093c0cc87b50566007c0078255003a004c1b980c30bc61274001873f20c60d9a001c00102c6005c00a8009001a09bc19a87a7049e09545148143026a0074009800f0bc606643da82b3003e)) (q (ReplayFast.packedGroup 1 0x43441e290131ff2309408c8fed0bfa06bc11a8141049a41d2001c001066a005c0018571000e001428b4007800600bc00083350f4e005c00186b31952) (ReplayFast.packedGroup 0 0x76a80011aee00043d383730006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28997 : (runProg 6 (evenMask 217) (s28997,get4 s28997 0) p28997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28997 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z4490,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5581 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2339,(R Z6841 u28 28),Z2339,Z2339⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3579,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4684 u120 120),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u52 Z1830 52),Z5698,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2507,(R Z7072 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z368 71),Z3825,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5051 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1975,(R Z5825 u120 120),Z1975,Z1975⟩,⟨Z2735,Z7412,Z2735,Z2735⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4238,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1461,(R Z5451 u120 120),Z1461,Z1461⟩,⟨(R u121 Z2125 121),Z6724,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z7724,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3375,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z800,Z4546,Z800,Z800⟩,⟨Z1729,(R Z5614 u120 120),Z1729,Z1729⟩,⟨(R u62 Z2368 62),Z6868,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨Z288,Z3619,Z288,Z288⟩,⟨Z1053,Z4935,Z1053,Z1053⟩,⟨Z1874,(R Z5735 u120 120),Z1874,Z1874⟩,⟨Z2596,Z7155,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z431 65),Z3864,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),Z5237,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2013 71),Z5855,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2774 62),(R Z7491 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z628,Z4336,Z628,Z628⟩,⟨(R u62 Z1516 62),Z5484,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2189,(R Z6754 u28 28),Z2189,Z2189⟩,⟨(R u121 Z3048 121),Z7782,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z4584,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5645,Z1758,Z1758⟩,⟨Z2408,Z6924,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z319 71),Z3696,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1086,Z4992,Z1086,Z1086⟩,⟨Z1914,Z5761,Z1914,Z1914⟩,⟨Z2658,(R Z7251 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z3967,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u121 Z1279 121),(R Z5274 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2048,Z6269,Z2048,Z2048⟩,⟨(R Z2821 u120 120),(R Z7589 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z655,Z4386,Z655,Z655⟩,⟨(R u127 Z1588 127),Z5515,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u108 Z2270 108),Z6782,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u62 Z3183 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3503,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z919 20),Z4644,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1794,Z5676,Z1794,Z1794⟩,⟨(R (R Z2475 u44 44) u64 64),Z6976,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z3756,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1128 u94 94),(R Z5018 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1950,(R Z5786 u120 120),Z1950,Z1950⟩,⟨(R u52 (R u20 Z2675 20) 52),Z7324,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨Z545,Z4100,Z545,Z545⟩,⟨Z1378,Z5303,Z1378,Z1378⟩,⟨(R Z2082 u120 120),Z6521,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2933 57),Z7634,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4446,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1638,Z5557,Z1638,Z1638⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6811,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3326,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z758,Z4506,Z758,Z758⟩,⟨(R u65 Z1698 65),Z5590,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2346 u125 125),(R Z6847 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3594,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 (R u20 Z989 20) 52),Z4702,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1845,Z5703,Z1845,Z1845⟩,⟨(R u121 Z2535 121),Z7096,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3831,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z5212,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),(R Z5832 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2743,Z7423,Z2743,Z2743⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4246,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1485,Z5465,Z1485,Z1485⟩,⟨Z2136,Z6731,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7736 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3384,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z804,Z4560,Z804,Z804⟩,⟨Z1743,(R Z5622 u120 120),Z1743,Z1743⟩,⟨(R u126 Z2384 126),Z6875,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z293,Z3644,Z293,Z293⟩,⟨Z1067,Z4967,Z1067,Z1067⟩,⟨Z1888,(R Z5740 u120 120),Z1888,Z1888⟩,⟨(R (R Z2610 u116 116) u122 122),Z7182,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z458,Z3874,Z458,Z458⟩,⟨(R (R Z1233 u84 84) u120 120),Z5250,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),(R Z5863 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2783 62),Z7501,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z635,Z4348,Z635,Z635⟩,⟨Z1555,Z5492,Z1555,Z1555⟩,⟨(R Z2210 u44 44),Z6758,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3058 121),Z7834,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3443,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z871,Z4602,Z871,Z871⟩,⟨Z1762,Z5653,Z1762,Z1762⟩,⟨(R u127 Z2433 127),(R Z6936 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3712,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1102,Z5000,Z1102,Z1102⟩,⟨Z1922,Z5766,Z1922,Z1922⟩,⟨(R Z2662 u116 116),Z7294,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u90 Z485 90),Z4068,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1328 90),(R Z5282 u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2057,(R Z6311 u28 28),Z2057,Z2057⟩,⟨(R Z2849 u63 63),(R Z7594 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z664,Z4408,Z664,Z664⟩,⟨(R u127 Z1595 127),Z5522,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6786,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3521,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,Z4656,Z932,Z932⟩,⟨Z1808,Z5681,Z1808,Z1808⟩,⟨Z2482,(R Z6996 u28 28),Z2482,Z2482⟩⟩,⟨⟨(R u7 Z340 7),Z3762,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z5030,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1955,Z5803,Z1955,Z1955⟩,⟨(R u52 (R u20 Z2679 20) 52),Z7331,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4112 u120 120),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1390,Z5308,Z1390,Z1390⟩,⟨(R u57 Z2091 57),(R Z6547 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2939 57),(R Z7643 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4454,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1650,(R Z5563 u120 120),Z1650,Z1650⟩,⟨Z2310,Z6818,Z2310,Z2310⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z779 u12 12),Z4518,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),Z5596,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2354 62),Z6851,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨Z264,Z3608,Z264,Z264⟩,⟨Z1032,Z4714,Z1032,Z1032⟩,⟨Z1851,(R Z5714 u120 120),Z1851,Z1851⟩,⟨(R u121 Z2544 121),Z7121,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u1 Z405 1),Z3840,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u20 Z1193 20),Z5222,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2761,(R Z7444 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z605,Z4320,Z605,Z605⟩,⟨(R (R Z1496 u94 94) u125 125),Z5471,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2160 u44 44),(R Z6738 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z3021 57),(R Z7748 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4570,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,Z5630,Z1750,Z1750⟩,⟨(R u126 Z2391 126),Z6895,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z298,Z3661,Z298,Z298⟩,⟨Z1074,(R Z4976 u120 120),Z1074,Z1074⟩,⟨Z1898,Z5745,Z1898,Z1898⟩,⟨(R u52 Z2619 52),Z7216,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z3878,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u57 Z1253 57),Z5256,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2031,(R Z5991 u28 28),Z2031,Z2031⟩,⟨(R u62 Z2790 62),Z7569,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z646,(R Z4360 u120 120),Z646,Z646⟩,⟨(R Z1577 u63 63),Z5497,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u108 Z2220 108),Z6768,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,Z4616,Z897,Z897⟩,⟨Z1767,(R Z5660 u120 120),Z1767,Z1767⟩,⟨(R u127 Z2439 127),Z6959,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z328 71),Z3719,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,Z5005,Z1114,Z1114⟩,⟨Z1927,Z5772,Z1927,Z1927⟩,⟨(R u52 Z2667 52),Z7301,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5289 u120 120),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2069,Z6449,Z2069,Z2069⟩,⟨(R u127 Z2865 127),Z7605,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z679,Z4416,Z679,Z679⟩,⟨Z1606,Z5528,Z1606,Z1606⟩,⟨(R u108 Z2279 108),Z6793,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3527,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z964 u84 84),Z4666,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1817,Z5685,Z1817,Z1817⟩,⟨Z2488,Z7024,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z344 7),Z3778,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z5037,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1963,Z5809,Z1963,Z1963⟩,⟨(R u52 Z2683 52),Z7337,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u76 Z580 76),Z4196,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u90 Z1421 90),(R Z5428 u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u57 Z2100 57),Z6611,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2944 57),Z7672,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4462,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1655 u94 94),(R Z5569 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2319,Z6823,Z2319,Z2319⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z795 76),Z4532,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1717,Z5606,Z1717,Z1717⟩,⟨(R u62 Z2362 62),Z6860,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨Z269,Z3615,Z269,Z269⟩,⟨Z1046,Z4923,Z1046,Z1046⟩,⟨(R u108 Z1859 108),Z5728,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2551 121),(R Z7132 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3860,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u20 Z1199 20),Z5229,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u7 Z1997 7),Z5848,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2769 u125 125),Z7455,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z621,Z4328,Z621,Z621⟩,⟨(R u62 Z1504 62),Z5476,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u108 Z2173 108),Z6743,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z3034 57),(R Z7756 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z4580 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1754,Z5639,Z1754,Z1754⟩,⟨Z2401,Z6919,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z306 7),Z3670,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z4983,Z1079,Z1079⟩,⟨Z1903,Z5755,Z1903,Z1903⟩,⟨Z2652,Z7227,Z2652,Z2652⟩⟩,⟨⟨(R u90 Z476 90),Z3915,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5264,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2041,Z6007,Z2041,Z2041⟩,⟨(R u126 Z2807 126),(R Z7578 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z651,Z4374,Z651,Z651⟩,⟨Z1581,Z5504,Z1581,Z1581⟩,⟨Z2226,Z6773,Z2226,Z2226⟩,(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3469,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,Z4634,Z909,Z909⟩,⟨Z1787,Z5668,Z1787,Z1787⟩,⟨(R u127 Z2446 127),Z6964,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z332 71),Z3737,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),Z5013,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1937,(R Z5780 u120 120),Z1937,Z1937⟩,⟨(R u52 Z2671 52),Z7320,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u76 Z522 76),Z4092,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1363 u28 28),Z5298,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2078,(R Z6495 u28 28),Z2078,Z2078⟩,⟨(R Z2874 u120 120),Z7618,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z693,Z4434,Z693,Z693⟩,⟨(R Z1630 u64 64),Z5536,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6801,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨Z194,Z3534,Z194,Z194⟩,⟨Z969,Z4680,Z969,Z969⟩,⟨Z1822,Z5693,Z1822,Z1822⟩,⟨(R u108 Z2497 108),(R Z7058 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 Z364 71),Z3803,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R Z5044 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1971,(R Z5820 u120 120),Z1971,Z1971⟩,⟨Z2719,(R Z7355 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u76 Z584 76),Z4214,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5441,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u121 Z2117 121),Z6718,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),(R Z7692 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4476,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R Z5574 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2330,Z6832,Z2330,Z2330⟩,(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z4494,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5582,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2342 u125 125),(R Z6842 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3589,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 (R u20 Z980 20) 52),Z4686,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1831,(R Z5699 u120 120),Z1831,Z1831⟩,⟨(R u57 Z2512 57),Z7073,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z369 71),Z3827,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z5052,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1976,Z5826,Z1976,Z1976⟩,⟨Z2738,(R Z7413 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u76 Z589 76),Z4240,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1469,Z5452,Z1469,Z1469⟩,⟨(R u121 Z2126 121),Z6725,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),(R Z7733 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z801 76),Z4548,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1739,Z5615,Z1739,Z1739⟩,⟨(R u126 Z2377 126),Z6869,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z289,Z3620,Z289,Z289⟩,⟨Z1054,Z4955,Z1054,Z1054⟩,⟨Z1876,Z5736,Z1876,Z1876⟩,⟨Z2605,Z7158,Z2605,Z2605⟩⟩,⟨⟨Z436,Z3866,Z436,Z436⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5244 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2016 71),(R Z5857 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2777 62),Z7494,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z629,Z4338,Z629,Z629⟩,⟨(R u62 Z1520 62),(R Z5485 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2202,Z6755,Z2202,Z2202⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7786,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3428,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z4590,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1759,(R Z5647 u120 120),Z1759,Z1759⟩,⟨Z2412,Z6925,Z2412,Z2412⟩⟩,⟨⟨(R u71 Z320 71),Z3707,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1092,Z4995,Z1092,Z1092⟩,⟨Z1919,Z5762,Z1919,Z1919⟩,⟨Z2659,(R Z7252 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4056,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u121 Z1280 121),Z5275,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2050,Z6271,Z2050,Z2050⟩,⟨Z2825,(R Z7590 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z657,Z4390,Z657,Z657⟩,⟨(R u127 Z1589 127),(R Z5518 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6783 u28 28),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,(R u62 Z3191 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3505,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z922 20),Z4650,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1797,(R Z5677 u120 120),Z1797,Z1797⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6992 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z3759,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z5019,Z1129,Z1129⟩,⟨Z1951,Z5790,Z1951,Z1951⟩,⟨(R u52 (R u20 Z2676 20) 52),Z7325,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R u76 Z573 76),Z4102,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1379,(R Z5304 u120 120),Z1379,Z1379⟩,⟨Z2083,Z6529,Z2083,Z2083⟩,⟨(R u57 Z2935 57),Z7635,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4448,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1639,Z5560,Z1639,Z1639⟩,⟨(R u108 Z2289 108),Z6812,(R u108 Z2289 108),(R u108 Z2289 108)⟩,(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3333,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z768,Z4508,Z768,Z768⟩,⟨(R u65 Z1700 65),Z5591,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2347 u125 125),Z6848,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z247,Z3595,Z247,Z247⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨(R u108 Z1846 108),(R Z5705 u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2538 121),Z7100,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3833,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1177,Z5214,Z1177,Z1177⟩,⟨(R u7 Z1986 7),Z5833,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2744,(R Z7424 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u76 Z593 76),Z4248,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1487,Z5466,Z1487,Z1487⟩,⟨Z2145,Z6732,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7741 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3385,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z808,Z4562,Z808,Z808⟩,⟨Z1744,Z5623,Z1744,Z1744⟩,⟨(R u126 Z2386 126),Z6888,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z294,Z3645,Z294,Z294⟩,⟨Z1070,Z4968,Z1070,Z1070⟩,⟨Z1893,Z5741,Z1893,Z1893⟩,⟨(R Z2611 u122 122),Z7189,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3875,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5251,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),Z5864,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2786 62),Z7506,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z637,Z4354,Z637,Z637⟩,⟨Z1558,Z5494,Z1558,Z1558⟩,⟨(R Z2212 u44 44),Z6759,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3445,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z877 20),(R Z4610 u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1763,Z5655,Z1763,Z1763⟩,⟨(R u127 Z2435 127),Z6937,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3713,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,Z5002,Z1103,Z1103⟩,⟨Z1923,Z5768,Z1923,Z1923⟩,⟨(R Z2663 u116 116),(R Z7297 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u90 Z486 90),Z4072,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5283,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2058,Z6407,Z2058,Z2058⟩,⟨(R Z2850 u63 63),(R Z7596 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z675,(R Z4410 u120 120),Z675,Z675⟩,⟨(R u127 Z1597 127),Z5524,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u108 Z2276 108),Z6787,(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3522,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z4660,Z943,Z943⟩,⟨Z1813,Z5682,Z1813,Z1813⟩,⟨(R u108 Z2485 108),Z7003,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u7 Z341 7),Z3763,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),(R Z5033 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R Z5804 u120 120),Z1957,Z1957⟩,⟨(R u52 Z2680 52),Z7332,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u76 Z577 76),Z4114,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1391,(R Z5310 u120 120),Z1391,Z1391⟩,⟨(R u57 Z2095 57),(R Z6549 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),(R Z7646 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4456,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1652,Z5564,Z1652,Z1652⟩,⟨Z2313,(R Z6819 u28 28),Z2313,Z2313⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z780 u12 12),Z4524,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,Z5598,Z1706,Z1706⟩,⟨(R u62 Z2356 62),Z6856,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨Z265,Z3610,Z265,Z265⟩,⟨Z1038,Z4716,Z1038,Z1038⟩,⟨(R u108 Z1853 108),Z5715,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2547 121),(R Z7128 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3854,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1195 20),Z5223,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1993 7),(R Z5844 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2764,(R Z7446 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z609,Z4322,Z609,Z609⟩,⟨(R (R Z1497 u94 94) u125 125),Z5473,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2162 u44 44),Z6740,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z3022 57),(R Z7749 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z828 1),Z4574,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1751,(R Z5635 u120 120),Z1751,Z1751⟩,⟨(R u126 Z2393 126),Z6901,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z302 7),Z3663,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1075,Z4977,Z1075,Z1075⟩,⟨Z1899,(R Z5747 u120 120),Z1899,Z1899⟩,⟨(R u52 Z2620 52),(R Z7217 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u76 Z467 76),Z3879,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1254 57),Z5259,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2032,Z6001,Z2032,Z2032⟩,⟨(R u62 Z2792 62),Z7571,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z647,Z4362,Z647,Z647⟩,⟨(R Z1578 u63 63),(R Z5500 u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u108 Z2222 108),(R Z6769 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u108 Z3107 108)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z899 90),Z4622,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1770,Z5661,Z1770,Z1770⟩,⟨Z2440,Z6960,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z329 71),Z3722,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1115,Z5006,Z1115,Z1115⟩,⟨Z1928,Z5775,Z1928,Z1928⟩,⟨(R u52 Z2668 52),Z7307,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z514 u12 12),Z4084,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1341,Z5290,Z1341,Z1341⟩,⟨Z2071,(R Z6453 u28 28),Z2071,Z2071⟩,⟨(R u127 Z2866 127),Z7612,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z680,Z4428,Z680,Z680⟩,⟨Z1614,(R Z5529 u120 120),Z1614,Z1614⟩,⟨(R u108 Z2280 108),Z6795,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3528,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z966 u84 84),Z4668,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1818,Z5689,Z1818,Z1818⟩,⟨Z2489,Z7026,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z361 71),Z3780,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z5039 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1966,Z5812,Z1966,Z1966⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z7343 u28 28),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4200,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5429,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u57 Z2102 57),Z6714,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2945 57),Z7673,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4464,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1656 u94 94),Z5570,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2320,(R Z6829 u28 28),Z2320,Z2320⟩,(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z796 76),Z4536,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1723,Z5608,Z1723,Z1723⟩,⟨(R u62 Z2364 62),Z6863,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨Z270,Z3616,Z270,Z270⟩,⟨Z1047,Z4924,Z1047,Z1047⟩,⟨(R u108 Z1862 108),(R Z5729 u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2560,Z7139,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z427 65),Z3861,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u20 Z1200 20),(R Z5232 u120 120),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2007 71),(R Z5850 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2770 u125 125),Z7474,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z623,Z4330,Z623,Z623⟩,⟨(R u62 Z1509 62),(R Z5478 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u108 Z2177 108),Z6745,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7760 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z4581,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,(R Z5640 u120 120),Z1755,Z1755⟩,⟨Z2402,Z6920,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z316 7),Z3675,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1080,Z4985,Z1080,Z1080⟩,⟨Z1905,Z5756,Z1905,Z1905⟩,⟨Z2655,Z7239,Z2655,Z2655⟩⟩,⟨⟨(R u76 Z477 76),Z3939,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5265 u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2042,Z6049,Z2042,Z2042⟩,⟨(R u126 Z2815 126),Z7579,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z652,Z4376,Z652,Z652⟩,⟨Z1582,(R Z5506 u120 120),Z1582,Z1582⟩,⟨Z2233,Z6774,Z2233,Z2233⟩,(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨⟨Z87,Z3470,Z87,Z87⟩,⟨(R u90 Z910 90),Z4636,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1788,(R Z5669 u120 120),Z1788,Z1788⟩,⟨Z2449,Z6965,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z333 71),Z3738,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1124 u94 94),Z5014,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1940,Z5781,Z1940,Z1940⟩,⟨(R u52 Z2672 52),Z7321,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u76 Z523 76),Z4094,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1364 u28 28),Z5299,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2079 u120 120),Z6497,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u52 Z2884 52),Z7620,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z699 u94 94),Z4438,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5539 u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2285 108),Z6807,(R u108 Z2285 108),(R u108 Z2285 108)⟩,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3572,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z973 20),(R Z4681 u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u52 Z1824 52),Z5694,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u108 Z2498 108),Z7059,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z365 71),Z3805,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z5045,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1972,Z5821,Z1972,Z1972⟩,⟨Z2726,(R Z7356 u28 28),Z2726,Z2726⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4218,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u90 Z1433 90),Z5443,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u121 Z2119 121),Z6720,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),(R Z7696 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4478,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z5575,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2332,Z6833,Z2332,Z2332⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3322,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4502 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5584 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2344 u125 125),(R Z6843 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3591,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 (R u20 Z983 20) 52),Z4688,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u52 Z1834 52),Z5700,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2518 57),Z7076,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z370 71),Z3829,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R Z5054 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,(R Z5829 u120 120),Z1977,Z1977⟩,⟨Z2740,Z7416,Z2740,Z2740⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4242 u120 120),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1470,(R Z5461 u120 120),Z1470,Z1470⟩,⟨(R u121 Z2128 121),Z6726,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7734 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z802 76),Z4554,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1740,Z5617,Z1740,Z1740⟩,⟨(R u126 Z2380 126),Z6871,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z290,Z3627,Z290,Z290⟩,⟨Z1058,Z4964,Z1058,Z1058⟩,⟨Z1879,Z5738,Z1879,Z1879⟩,⟨(R (R Z2607 u116 116) u122 122),Z7176,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z440,Z3868,Z440,Z440⟩,⟨(R (R Z1231 u84 84) u120 120),Z5245,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2018 71),Z5858,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2780 62),Z7495,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z631,Z4340,Z631,Z631⟩,⟨Z1553,Z5486,Z1553,Z1553⟩,⟨Z2204,Z6756,Z2204,Z2204⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7798,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z4598,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1760,Z5648,Z1760,Z1760⟩,⟨Z2428,Z6926,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z321 71),Z3708,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1098,Z4998,Z1098,Z1098⟩,⟨Z1920,Z5764,Z1920,Z1920⟩,⟨(R Z2660 u116 116),Z7267,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u90 Z483 90),Z4062,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1316 90),Z5277,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2052,Z6281,Z2052,Z2052⟩,⟨Z2826,(R Z7591 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z658,Z4396,Z658,Z658⟩,⟨(R u127 Z1592 127),Z5519,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u108 Z2273 108),Z6784,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u62 Z3193 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z926 20),Z4652,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1799,Z5678,Z1799,Z1799⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6993 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z3760,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z5027,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1953,Z5794,Z1953,Z1953⟩,⟨(R u52 Z2677 52),Z7326,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u76 Z574 76),Z4108,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1388,Z5305,Z1388,Z1388⟩,⟨(R u57 Z2086 57),Z6531,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2936 57),Z7637,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4450,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,Z5561,Z1640,Z1640⟩,⟨Z2295,Z6813,Z2295,Z2295⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3335,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z774,Z4514,Z774,Z774⟩,⟨(R u65 Z1701 65),Z5594,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2348,Z6849,Z2348,Z2348⟩⟩,⟨⟨Z261,Z3596,Z261,Z261⟩,⟨Z1025,(R Z4710 u120 120),Z1025,Z1025⟩,⟨Z1848,Z5709,Z1848,Z1848⟩,⟨(R u121 Z2541 121),Z7101,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3835,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z5219 u120 120),Z1182,Z1182⟩,⟨(R u7 Z1987 7),(R Z5835 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2749,Z7428,Z2749,Z2749⟩⟩,⟨⟨Z599,Z4314,Z599,Z599⟩,⟨Z1490,Z5467,Z1490,Z1490⟩,⟨(R Z2157 u44 44),Z6735,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3018,(R Z7743 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3386,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4564,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5626,Z1746,Z1746⟩,⟨(R u126 Z2388 126),(R Z6891 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z295,Z3647,Z295,Z295⟩,⟨Z1072,Z4972,Z1072,Z1072⟩,⟨Z1894,Z5743,Z1894,Z1894⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7192 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R Z462 u12 12),Z3876,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1235,Z5254,Z1235,Z1235⟩,⟨(R u71 Z2023 71),(R Z5866 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2787 62),(R Z7525 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z641,Z4356,Z641,Z641⟩,⟨Z1559,Z5495,Z1559,Z1559⟩,⟨Z2215,Z6764,Z2215,Z2215⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3446,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,(R Z4612 u120 120),Z883,Z883⟩,⟨Z1764,Z5656,Z1764,Z1764⟩,⟨(R u127 Z2437 127),Z6939,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z326 71),Z3715,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,Z5003,Z1108,Z1108⟩,⟨Z1924,Z5769,Z1924,Z1924⟩,⟨(R Z2664 u116 116),Z7298,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z493,Z4074,Z493,Z493⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5286,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2061,Z6425,Z2061,Z2061⟩,⟨(R u127 Z2862 127),Z7598,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z676,(R Z4412 u120 120),Z676,Z676⟩,⟨(R u127 Z1598 127),Z5525,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6788,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R Z4662 u120 120),Z958,Z958⟩,⟨Z1814,Z5683,Z1814,Z1814⟩,⟨(R u108 Z2486 108),Z7009,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u7 Z342 7),Z3775,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5034,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1961,Z5805,Z1961,Z1961⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z7333 u28 28),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u76 Z578 76),Z4116,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1392,Z5423,Z1392,Z1392⟩,⟨(R u57 Z2097 57),(R Z6551 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2942 57),(R Z7647 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4458 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1653 u94 94),Z5566,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2316,Z6820,Z2316,Z2316⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z785 76),Z4526,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1712,Z5600,Z1712,Z1712⟩,⟨(R u62 Z2358 62),Z6857,(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨Z267,Z3613,Z267,Z267⟩,⟨Z1041,(R Z4722 u120 120),Z1041,Z1041⟩,⟨(R u108 Z1855 108),Z5723,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2548 121),(R Z7130 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3858,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,Z5227,Z1196,Z1196⟩,⟨(R u7 Z1995 7),Z5845,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2766 u125 125),(R Z7447 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z615,Z4324,Z615,Z615⟩,⟨(R (R Z1498 u94 94) u125 125),Z5474,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2164 108),Z6741,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3032 57),(R Z7751 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z4576,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,Z5636,Z1752,Z1752⟩,⟨(R u126 Z2394 126),(R Z6907 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3666,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z4979,Z1076,Z1076⟩,⟨Z1900,Z5748,Z1900,Z1900⟩,⟨(R u52 Z2623 52),Z7218,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3881,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5260,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2035,Z6003,Z2035,Z2035⟩,⟨(R u126 Z2803 126),Z7572,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z649,Z4364,Z649,Z649⟩,⟨(R Z1579 u63 63),Z5501,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u108 Z2224 108),Z6770,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z907 90),Z4624,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1773,Z5664,Z1773,Z1773⟩,⟨(R u127 Z2441 127),(R Z6961 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z330 71),Z3733,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1118,(R Z5009 u120 120),Z1118,Z1118⟩,⟨Z1931,(R Z5776 u120 120),Z1931,Z1931⟩,⟨(R u52 Z2669 52),(R Z7310 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R Z515 u12 12),Z4086,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1355,(R Z5295 u120 120),Z1355,Z1355⟩,⟨Z2074,Z6469,Z2074,Z2074⟩,⟨(R u127 Z2868 127),Z7613,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z687,Z4430,Z687,Z687⟩,⟨(R (R Z1628 u28 28) u64 64),Z5530,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6796 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3530,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z967 u84 84),Z4676,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1819,(R Z5690 u120 120),Z1819,Z1819⟩,⟨(R u108 Z2491 108),Z7047,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z362 71),Z3782,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z5040,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,(R Z5814 u120 120),Z1968,Z1968⟩,⟨(R u52 (R u20 Z2685 20) 52),Z7344,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4204,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u90 Z1424 90),Z5433,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2112 121),Z6715,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2946 57),(R Z7690 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4470,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u94 94),Z5572,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2323,Z6830,Z2323,Z2323⟩,(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z797 76),Z4540,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1724,Z5609,Z1724,Z1724⟩,⟨(R u62 Z2365 62),Z6864,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨Z271,Z3617,Z271,Z271⟩,⟨Z1049,Z4925,Z1049,Z1049⟩,⟨(R Z1867 u116 116),Z5730,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2585,Z7146,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z428 65),Z3862,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,Z5233,Z1210,Z1210⟩,⟨(R u71 Z2010 71),Z5853,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2771 u125 125),Z7489,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z625,Z4332,Z625,Z625⟩,⟨(R u62 Z1510 62),Z5479,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2180,Z6749,Z2180,Z2180⟩,⟨(R u121 Z3046 121),(R Z7762 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z4582,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z5641,Z1756,Z1756⟩,⟨Z2403,(R Z6922 u28 28),Z2403,Z2403⟩⟩,⟨⟨(R u7 Z317 7),Z3677,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z4988 u120 120),Z1082,Z1082⟩,⟨Z1908,(R Z5758 u120 120),Z1908,Z1908⟩,⟨Z2656,(R Z7248 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z3963 u120 120),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u121 Z1274 121),Z5266,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2044,Z6245,Z2044,Z2044⟩,⟨(R u126 Z2816 126),Z7581,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z653,Z4378,Z653,Z653⟩,⟨(R u127 Z1583 127),Z5509,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2241,Z6780,Z2241,Z2241⟩,(R u62 Z3181 62)⟩⟩,⟨⟨⟨Z88,Z3471,Z88,Z88⟩,⟨(R Z913 u84 84),(R Z4640 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1790,Z5670,Z1790,Z1790⟩,⟨Z2454,Z6971,Z2454,Z2454⟩⟩,⟨⟨Z334,Z3739,Z334,Z334⟩,⟨(R Z1126 u94 94),Z5015,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1945,(R Z5783 u120 120),Z1945,Z1945⟩,⟨(R u52 (R u20 Z2673 20) 52),(R Z7322 u28 28),(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨(R u76 Z525 76),Z4096,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1373,(R Z5300 u120 120),Z1373,Z1373⟩,⟨(R Z2080 u120 120),Z6509,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u52 Z2897 52),Z7622,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R Z701 u94 94),Z4440,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5540,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6808 u28 28),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3574,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4682 u120 120),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1825,(R Z5695 u120 120),Z1825,Z1825⟩,⟨Z2500,Z7062,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z366 71),Z3806,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R Z5048 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1973,Z5823,Z1973,Z1973⟩,⟨Z2729,(R Z7357 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u76 Z586 76),Z4222,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5447,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u121 Z2121 121),Z6722,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2957 121),Z7699,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4482,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5578 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2334,Z6834,Z2334,Z2334⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3323,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z4504 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z5587,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2345 u125 125),(R Z6845 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3593,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z4700 u120 120),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u52 Z1837 52),(R Z5702 u120 120),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z2521 57),Z7095,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z386,Z3830,Z386,Z386⟩,⟨(R u71 Z1174 71),Z5210,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),Z5830,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2741,Z7417,Z2741,Z2741⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4244 u120 120),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1472,Z5462,Z1472,Z1472⟩,⟨Z2131,Z6728,Z2131,Z2131⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7735 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3382,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z803 76),Z4558,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1741,Z5619,Z1741,Z1741⟩,⟨(R u126 Z2382 126),Z6873,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z291,Z3642,Z291,Z291⟩,⟨Z1064,Z4966,Z1064,Z1064⟩,⟨Z1885,Z5739,Z1885,Z1885⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7178 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z447,Z3873,Z447,Z447⟩,⟨(R Z1232 u120 120),Z5247,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2019 71),(R Z5860 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2781 62),Z7496,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z632,Z4344,Z632,Z632⟩,⟨Z1554,(R Z5491 u120 120),Z1554,Z1554⟩,⟨Z2207,Z6757,Z2207,Z2207⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7822,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3441,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z4600,Z864,Z864⟩,⟨Z1761,(R Z5650 u120 120),Z1761,Z1761⟩,⟨(R u127 Z2430 127),Z6933,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3710,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1100,(R Z4999 u120 120),Z1100,Z1100⟩,⟨Z1921,(R Z5765 u120 120),Z1921,Z1921⟩,⟨(R Z2661 u116 116),Z7278,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z484,Z4064,Z484,Z484⟩,⟨(R u90 Z1322 90),Z5279,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2053,Z6307,Z2053,Z2053⟩,⟨Z2829,(R Z7592 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z663,Z4400,Z663,Z663⟩,⟨(R u127 Z1594 127),Z5521,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u108 Z2274 108),Z6785,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z4654,Z928,Z928⟩,⟨Z1805,Z5680,Z1805,Z1805⟩,⟨(R u108 Z2481 108),(R Z6995 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u7 Z339 7),Z3761,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z5029,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,Z5802,Z1954,Z1954⟩,⟨(R u52 Z2678 52),Z7327,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4110 u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1389,(R Z5307 u120 120),Z1389,Z1389⟩,⟨(R u57 Z2089 57),(R Z6539 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2938 57),Z7638,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4452,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z5562,Z1649,Z1649⟩,⟨Z2304,Z6817,Z2304,Z2304⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z778,Z4516,Z778,Z778⟩,⟨(R u65 Z1703 65),(R Z5595 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2351 62),Z6850,(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨Z263,Z3606,Z263,Z263⟩,⟨Z1028,(R Z4712 u120 120),Z1028,Z1028⟩,⟨(R u108 Z1849 108),Z5710,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2542 121),Z7107,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u1 Z402 1),Z3837,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1184,Z5220,Z1184,Z1184⟩,⟨(R u7 Z1990 7),(R Z5840 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2758,Z7437,Z2758,Z2758⟩⟩,⟨⟨Z602,Z4316,Z602,Z602⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5470 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2159 u44 44),Z6737,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z3020 57),(R Z7745 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z4568,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,(R Z5629 u120 120),Z1749,Z1749⟩,⟨(R u126 Z2390 126),Z6892,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z296,Z3651,Z296,Z296⟩,⟨Z1073,Z4973,Z1073,Z1073⟩,⟨Z1895,(R Z5744 u120 120),Z1895,Z1895⟩,⟨Z2613,Z7196,Z2613,Z2613⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3877,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u57 Z1248 57),(R Z5255 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,(R Z5869 u120 120),Z2030,Z2030⟩,⟨(R u62 Z2789 62),(R Z7568 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z644,(R Z4358 u120 120),Z644,Z644⟩,⟨Z1574,(R Z5496 u120 120),Z1574,Z1574⟩,⟨(R u108 Z2219 108),Z6766,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3447,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z895 90),Z4614,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1765,Z5659,Z1765,Z1765⟩,⟨Z2438,Z6940,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z327 71),Z3716,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1109,Z5004,Z1109,Z1109⟩,⟨Z1925,(R Z5771 u120 120),Z1925,Z1925⟩,⟨Z2665,Z7300,Z2665,Z2665⟩⟩,⟨⟨Z509,Z4080,Z509,Z509⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5288,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2067,Z6427,Z2067,Z2067⟩,⟨Z2863,Z7599,Z2863,Z2863⟩⟩,⟨⟨Z677,Z4414,Z677,Z677⟩,⟨Z1600,Z5526,Z1600,Z1600⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6790,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z141,Z3525,Z141,Z141⟩,⟨Z961,(R Z4664 u120 120),Z961,Z961⟩,⟨Z1815,(R Z5684 u120 120),Z1815,Z1815⟩,⟨(R u108 Z2487 108),Z7022,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u7 Z343 7),Z3776,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z5036,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1962,(R Z5808 u120 120),Z1962,Z1962⟩,⟨(R u52 (R u20 Z2682 20) 52),Z7334,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4194,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1393,Z5427,Z1393,Z1393⟩,⟨(R u57 Z2099 57),Z6577,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2943 57),Z7654,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4460 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u94 94),Z5568,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2318,Z6822,Z2318,Z2318⟩,(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,Z4528,Z788,Z788⟩,⟨Z1713,(R Z5605 u120 120),Z1713,Z1713⟩,⟨(R u62 Z2360 62),Z6858,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨Z268,Z3614,Z268,Z268⟩,⟨Z1044,(R Z4724 u120 120),Z1044,Z1044⟩,⟨Z1857,Z5725,Z1857,Z1857⟩,⟨(R u121 Z2550 121),(R Z7131 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3859,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z5228,Z1197,Z1197⟩,⟨(R u7 Z1996 7),(R Z5847 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2767 u125 125),(R Z7448 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z620,Z4326,Z620,Z620⟩,⟨(R Z1499 u125 125),Z5475,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2171,Z6742,Z2171,Z2171⟩,⟨(R u57 Z3033 57),(R Z7754 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3415,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z4578 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1753,Z5638,Z1753,Z1753⟩,⟨Z2396,Z6911,Z2396,Z2396⟩⟩,⟨⟨(R u7 Z305 7),Z3668,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z4980,Z1077,Z1077⟩,⟨Z1902,(R Z5750 u120 120),Z1902,Z1902⟩,⟨Z2651,Z7220,Z2651,Z2651⟩⟩,⟨⟨(R u90 Z472 90),Z3914,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5263,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2038,Z6005,Z2038,Z2038⟩,⟨(R u126 Z2806 126),Z7577,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z650,Z4372,Z650,Z650⟩,⟨Z1580,(R Z5503 u120 120),Z1580,Z1580⟩,⟨(R u108 Z2225 108),Z6772,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z908 90),Z4628,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1777,Z5665,Z1777,Z1777⟩,⟨(R u127 Z2444 127),Z6962,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3735,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1121,Z5010,Z1121,Z1121⟩,⟨Z1936,Z5777,Z1936,Z1936⟩,⟨(R u52 (R u20 Z2670 20) 52),Z7314,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u76 Z520 76),Z4088,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1358,Z5296,Z1358,Z1358⟩,⟨(R Z2077 u120 120),(R Z6493 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u127 Z2869 127),Z7617,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z689,Z4432,Z689,Z689⟩,⟨(R (R Z1629 u28 28) u64 64),Z5535,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6800,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3531,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z968 u84 84),Z4678,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u52 Z1821 52),Z5691,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2495,Z7055,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z363 71),Z3801,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5042,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1969,Z5819,Z1969,Z1969⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z7353 u28 28),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u76 Z583 76),Z4206,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1427,(R Z5440 u120 120),Z1427,Z1427⟩,⟨(R u121 Z2115 121),Z6716,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2948 57),(R Z7691 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4474,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z5573,Z1659,Z1659⟩,⟨Z2325,Z6831,Z2325,Z2325⟩,(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z799,(R Z4544 u120 120),Z799,Z799⟩,⟨Z1726,Z5613,Z1726,Z1726⟩,⟨(R u62 Z2367 62),Z6866,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨Z287,Z3618,Z287,Z287⟩,⟨Z1051,(R Z4934 u120 120),Z1051,Z1051⟩,⟨Z1871,Z5732,Z1871,Z1871⟩,⟨Z2593,Z7153,Z2593,Z2593⟩⟩,⟨⟨(R u65 Z430 65),Z3863,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,Z5235,Z1222,Z1222⟩,⟨(R u71 Z2012 71),(R Z5854 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2772,Z7490,Z2772,Z2772⟩⟩,⟨⟨Z626,Z4334,Z626,Z626⟩,⟨(R u62 Z1515 62),Z5482,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2187 u122 122),Z6753,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3047 121),Z7776,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3425,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z4583,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,(R Z5644 u120 120),Z1757,Z1757⟩,⟨Z2406,Z6923,Z2406,Z2406⟩⟩,⟨⟨(R u71 Z318 71),Z3689,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1084,Z4989,Z1084,Z1084⟩,⟨Z1911,Z5759,Z1911,Z1911⟩,⟨Z2657,(R Z7249 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u76 Z479 76),Z3966,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1277 121),Z5273,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2047,(R Z6253 u28 28),Z2047,Z2047⟩,⟨(R u126 Z2818 126),Z7582,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z654,Z4382,Z654,Z654⟩,⟨(R u127 Z1586 127),Z5511,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u108 Z2269 108),Z6781,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u62 Z3182 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3472,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4642,Z917,Z917⟩,⟨Z1791,Z5672,Z1791,Z1791⟩,⟨Z2463,(R Z6972 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z335 7),Z3741,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1127 u94 94),Z5016,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1948,Z5784,Z1948,Z1948⟩,⟨(R u52 Z2674 52),Z7323,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u76 Z529 76),Z4098,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1376,Z5301,Z1376,Z1376⟩,⟨(R Z2081 u120 120),Z6513,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2902 u64 64),(R Z7633 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4442,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1637,Z5549,Z1637,Z1637⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6810,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3575,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z976 20),(R Z4683 u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u52 Z1828 52),Z5696,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2504,Z7069,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z367 71),Z3823,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),Z5049,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1974,Z5824,Z1974,Z1974⟩,⟨Z2731,Z7364,Z2731,Z2731⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4226,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1447,Z5450,Z1447,Z1447⟩,⟨(R u121 Z2123 121),Z6723,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z7718,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4484,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1680,Z5579,Z1680,Z1680⟩,⟨Z2336,(R Z6840 u28 28),Z2336,Z2336⟩,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28997 ok28997)
