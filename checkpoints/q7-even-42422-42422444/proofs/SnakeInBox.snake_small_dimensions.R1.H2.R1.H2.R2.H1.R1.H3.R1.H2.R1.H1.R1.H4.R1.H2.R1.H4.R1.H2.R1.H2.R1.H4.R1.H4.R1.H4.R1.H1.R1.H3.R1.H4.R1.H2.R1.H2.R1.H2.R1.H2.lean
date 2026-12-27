import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s35680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 8560172049193664806954) (lf 57349)) (node (lf 6778363941) (lf 864776895194464284) (lf 6778363941) (lf 6778363941)) (node (lf 4362592289) (lf 1117009263874179144) (lf 4362592289) (lf 4362592289)) (node (lf 15772442787) (lf 8560036924712169029644) (lf 15772442787) (lf 15772442787))) (node (node (lf 614411) (lf 3482023) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 1116987273641525292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333745223) (lf 1053967664647323748) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032805) (lf 7305739396888977145876) (lf 8121032805) (lf 8121032805))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 10403111059) (lf 10403111059)) (node (lf 105564995944592) (lf 1035926877858742324) (lf 105564995944592) (lf 105564995944592)) (node (lf 13826097296) (lf 765686706262507528) (lf 13826097296) (lf 13826097296)) (node (lf 8121147479) (lf 6493992588950267789338) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407194837147) (lf 125353386082376) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 8043744288718243676218) (lf 8120639541) (lf 8120639541)) (node (lf 1549287205854937160) (lf 8560172030501967134728) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3293455) (lf 7305676355290286866468) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138823) (lf 3375437) (lf 7969885249331675054128) (lf 1138823)) (node (lf 6912663591) (lf 9150503880653881835548) (lf 6912663591) (lf 6912663591)) (node (lf 15235326147) (lf 126451354222664) (lf 15235326147) (lf 15235326147)) (node (lf 1044961022799544484) (lf 8191210129628363997196) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686315) (lf 9150620983040286703660) (lf 11879686315) (lf 11879686315)) (node (lf 58829979623499) (lf 7231754255613330292744) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 6272586621870053474326) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10182981059645083369476) (lf 1116991672963498036) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387137825643986964) (lf 9150449851752004452406) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569923) (lf 7231862342004387381256) (lf 14698569923) (lf 14698569923)) (node (lf 8121032793) (lf 7305703371390492999706) (lf 8121032793) (lf 8121032793))) (node (node (lf 1279039888305635348) (lf 116557561593940) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814629418) (lf 963875879145504832) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 50033349713947) (lf 6272559594774731063308) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326235) (lf 8560172045895129923620) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 8560199078488010473528) (lf 2483134469)) (node (lf 3288653833) (lf 9150638988642703196188) (lf 3288653833) (lf 3288653833)) (node (lf 97926681079912863791333380) (lf 963886876006727764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 6272586620770541846548) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695889) (lf 954848891969896476) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 9150422829054728552500) (lf 7449468971) (lf 7449468971)) (node (lf 8634058123378647646346) (lf 7453151213295266594824) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110620845065368920025317422) (lf 7231871356900223533078) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10256777044239291965446) (lf 918836587893719098) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 1026920778115612726) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112082825364) (lf 6494019600652427411464) (lf 117112082825364) (lf 117112082825364)) (node (lf 16510730430) (lf 891802890870751264) (lf 16510730430) (lf 16510730430))) (node (node (lf 4228112407) (lf 125351842578443) (lf 4228112407) (lf 4228112407)) (node (lf 1581237) (lf 8634031095177303195712) (lf 1581237) (lf 1581237)) (node (lf 1576312102422495262) (lf 693631310576697356) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 3457321) (lf 7305739406784581795878) (lf 3457321) (lf 3457321)))) (node (node (node (lf 73735) (lf 3506533) (lf 8781623064364780814404) (lf 73735)) (node (lf 10920940896786177097736) (lf 837764096207568940) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 47834058006599) (lf 1026938370301657174) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 999880487445200916) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288473609) (lf 864785690750451723) (lf 3288473609) (lf 3288473609)) (node (lf 3288719405) (lf 1116991671688036404) (lf 3288719405) (lf 3288719405)) (node (lf 7449731147) (lf 8781325793804024987656) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 8560172038198548529174) (lf 974947) (lf 974947))) (node (node (lf 12416360585) (lf 954868679756480523) (lf 12416360585) (lf 12416360585)) (node (lf 135802505322647) (lf 963872580610621498) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 7231952413996934955016) (lf 122609976631447) (lf 122609976631447)) (node (lf 3383707) (lf 891817184522125344) (lf 3383707) (lf 3383707))) (node (node (lf 3422855203) (lf 8633850931400998748188) (lf 3422855203) (lf 3422855203)) (node (lf 106115691372703) (lf 1035933474928508992) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 855760899175350284) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 7969903258232626429990) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 7305739412282139934768) (lf 155655)) (node (lf 125905692565667) (lf 8043645193033766928412) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575609) (lf 1053959967663112264) (lf 12953575609) (lf 12953575609)) (node (lf 57731139018789) (lf 8560054939110678544396) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1663115) (lf 3473779) (lf 1663115) (lf 1663115)) (node (lf 8633913991695749628042) (lf 954857686519414828) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933166948361) (lf 1117019159479058534) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161865) (lf 8560145015501272629268) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161240211) (lf 864790093830291508) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 1116991671688364084) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 882780298318970888) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 8560027925209495666714) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073901723) (lf 136348770959432) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526455) (lf 9150548933142830039098) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 8560181037701221892104) (lf 14564384981) (lf 14564384981)) (node (lf 3227925) (lf 6789194542823244169252) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3375445) (lf 8560262124484747264048) (lf 1204363)) (node (lf 127005875298467) (lf 9150539909450900865052) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161633475) (lf 136347495825480) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 7969885229540465754124) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980775231620) (lf 94567060045835) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11611234445) (lf 7084369478396991160372) (lf 11611234445) (lf 11611234445)) (node (lf 120410416455883) (lf 8190984947447971807240) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962027) (lf 747680004065984534) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136283283) (lf 954863182198259723) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170917) (lf 100063074910262) (lf 12148170917) (lf 12148170917)) (node (lf 48933972254741) (lf 8560027915313891016712) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543862660726840) (lf 7305739400187512029210) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10537361557) (lf 1035945571099918422) (lf 10537361557) (lf 10537361557)) (node (lf 12819325107) (lf 1053947873035092032) (lf 12819325107) (lf 12819325107)) (node (lf 1558295504352788506) (lf 7231790286609372577804) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 8560289139485441769508) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 7305793463174249873470) (lf 9463472261)) (node (lf 7046750217) (lf 7084360466799689891884) (lf 7046750217) (lf 7046750217)) (node (lf 125908377247941) (lf 981901274516242516) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608413863) (lf 7305604288900155785236) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302663) (lf 1035913685531148316) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 7896071253637961613364) (lf 11879702699) (lf 11879702699)) (node (lf 182524098199620) (lf 675614713043927048) (lf 182524098199620) (lf 182524098199620)) (node (lf 131407411994831) (lf 6789194535126662774806) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12282224791) (lf 981886979388424203) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 1053942375879884854) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775720983) (lf 7305676339897124077576) (lf 52232775720983) (lf 52232775720983)) (node (lf 991345) (lf 882796790993436704) (lf 991345) (lf 991345))) (node (node (lf 14966579355) (lf 1117019159478976523) (lf 14966579355) (lf 14966579355)) (node (lf 1482909) (lf 8412679173491640680512) (lf 1482909) (lf 1482909)) (node (lf 14967070927) (lf 6789095450437302304780) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 8560118003799113007142) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122439) (lf 3359083) (lf 8781623065464292442182) (lf 1122439)) (node (lf 58827831894059) (lf 7896071249239915102252) (lf 58827831894059) (lf 58827831894059)) (node (lf 98531217785703672605851654) (lf 1053959968065929302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 6493992585651732906004) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187981) (lf 963864887317676076) (lf 1187981) (lf 1187981)) (node (lf 3288702993) (lf 7896161325630509187124) (lf 3288702993) (lf 3288702993)) (node (lf 1695947) (lf 6272586614173472079880) (lf 1695947) (lf 1695947)) (node (lf 811059) (lf 738675003700281370) (lf 811059) (lf 811059))) (node (node (lf 101165137297544) (lf 981890277923356683) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076626847213796245654) (lf 1053944574500208698) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 8191183105831576469512) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260681) (lf 1044953867785797664) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 8412526031313100505116) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309487) (lf 1116998268758130752) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778806307) (lf 6125057699778824273932) (lf 6778806307) (lf 6778806307)) (node (lf 3522869) (lf 8781650069469870669862) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 8560118009296671146032) (lf 286739)) (node (lf 810742502000967812) (lf 918820090991411228) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115624272048) (lf 1035947767908483144) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603336999258325028) (lf 7969786150348663422988) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 42333143932933) (lf 3375481) (lf 42333143932933) (lf 42333143932933)) (node (lf 24741897609229) (lf 963864885774172204) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527523827993837576) (lf 5682227753418909384712) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136355080093924) (lf 8191246162823429537812) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 46731190509587) (lf 1026919680415924276) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388643) (lf 7527136373262611120182) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 999873890375434248) (lf 6107586579) (lf 6107586579)) (node (lf 16712130743) (lf 7231871359099246788634) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618172539944263818) (lf 1117004865827602443) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136902151184565) (lf 1026922977138868282) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711885015) (lf 8560262102494514708488) (lf 16711885015) (lf 16711885015)) (node (lf 3277079) (lf 7453277329477995986980) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3490133) (lf 8560145035292481929272) (lf 1597587)) (node (lf 1035927981061849222) (lf 9150548916650155622428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734143692867) (lf 9150548943038434689100) (lf 46734143692867) (lf 46734143692867)) (node (lf 65428391780423) (lf 8781695091172493295628) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 385031) (lf 810733704162213916) (lf 385031) (lf 385031)) (node (lf 792728653582860428) (lf 8412535051706494795828) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129207314784459) (lf 5682263782215928414216) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139946) (lf 6125057705276382412822) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12147925125) (lf 100064618741814) (lf 12147925125) (lf 12147925125)) (node (lf 101716973625493) (lf 8043735279319965663286) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522401300) (lf 6789149491433807593480) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905708208312) (lf 7969849208440028119066) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1302559) (lf 117657073221718) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 8412634137495366893632) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 8191020978444014092300) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 8560054953404329705510) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 7969885257028256448574) (lf 10000375941)) (node (lf 3825508361) (lf 8043591158634331406380) (lf 3825508361) (lf 3825508361)) (node (lf 1026937276964839618) (lf 9150621005030519259220) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 135805726941383) (lf 738671705165398036) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695903) (lf 85771236016156) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 8633941016587685855284) (lf 11745452199) (lf 11745452199)) (node (lf 13758980293) (lf 6789077433839769534472) (lf 13758980293) (lf 13758980293)) (node (lf 16040911055) (lf 8191147084731138834454) (lf 16040911055) (lf 16040911055))) (node (node (lf 118209782145171) (lf 1053944576715079738) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 7822284280641524072506) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 6789194527430081380360) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 828759092217905184) (lf 3187075) (lf 3187075))) (node (node (lf 999903581552459926) (lf 1117021359777448042) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356244535) (lf 9150548936441364922432) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967038111) (lf 7453178237092054122508) (lf 14967038111) (lf 14967038111)) (node (lf 3375405) (lf 8560145025396877279270) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3506539) (lf 8781695136252470034526) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 864785693971841068) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 963883583311200390) (lf 9150612001129799385178) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454243913) (lf 6789149498030877360148) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1204243) (lf 1035922479140667403) (lf 1204243) (lf 1204243)) (node (lf 7583703057) (lf 8486466143189543338036) (lf 7583703057) (lf 7583703057)) (node (lf 13893198023) (lf 7231817306008113594376) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 855768595756744730) (lf 2023635) (lf 2023635))) (node (node (lf 118759605043336) (lf 105560632983563) (lf 118759605043336) (lf 118759605043336)) (node (lf 35737953558581) (lf 8412634134196832010298) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 7453340364479616499720) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 6789149506826970382372) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 8633895967397272535068) (lf 12013854883) (lf 12013854883)) (node (lf 12819325087) (lf 1035940071326974024) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 8560027917512914272268) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 7453277332776530870314) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 7453367408067613327408) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1053928081825792028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033746499) (lf 1035953265466703944) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 7969822179145682452492) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458380) (lf 8486529189186280128556) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 50033081294923) (lf 6272523563778688778248) (lf 50033081294923) (lf 50033081294923)) (node (lf 16644907236) (lf 8191327227616722354196) (lf 16644907236) (lf 16644907236))) (node (node (lf 46732801187861) (lf 98965375549492) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 8412580088802280210486) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 6272631650169745866760) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 6494019610548032061466) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 981901273039798283) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 9150639005135377612858) (lf 1531963) (lf 1531963)) (node (lf 2040025) (lf 5682263784414951669772) (lf 2040025) (lf 2040025)) (node (lf 3195163) (lf 7305739405685070168100) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3178841) (lf 7969885253729721565240) (lf 872488965)) (node (lf 3825524773) (lf 8634103132980131954716) (lf 3825524773) (lf 3825524773)) (node (lf 55531042054213) (lf 9150621000632472748108) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777123) (lf 7305586274501646270484) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187979) (lf 837755296490422283) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 7084387492795500675124) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 6789068426640514777096) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 8560027923010472411158) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 864793387331960843) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638441930791) (lf 963870383332311094) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307415701) (lf 7453232278088559411208) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577847487) (lf 8560181047596826542106) (lf 16577847487) (lf 16577847487))) (node (node (lf 6375612447) (lf 1053962168901124186) (lf 6375612447) (lf 6375612447)) (node (lf 1581243) (lf 7896161332227578953792) (lf 1581243) (lf 1581243)) (node (lf 120410617757850) (lf 6051207673089068548108) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227943) (lf 8191147093527231856678) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3375461) (lf 8781541999571487998020) (lf 13221666949)) (node (lf 7046897713) (lf 8412535047308448284716) (lf 7046897713) (lf 7046897713)) (node (lf 8412670172895966150788) (lf 8412697199984778100822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394310) (lf 855765297221861396) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1140957193) (lf 810742500255236140) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 954862082686779444) (lf 16040452263) (lf 16040452263)) (node (lf 112713499443340) (lf 7453160220494521352200) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856913457) (lf 7305739397988488773654) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14563860629) (lf 1116994971498381370) (lf 14563860629) (lf 14563860629)) (node (lf 105015642841239) (lf 864793390553235514) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881991) (lf 7453277314084833198088) (lf 122610110881991) (lf 122610110881991)) (node (lf 3285391) (lf 891813885987192864) (lf 3285391) (lf 3285391))) (node (node (lf 1297071879269613584) (lf 136348770959472) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 11732417495893935505438) (lf 981890279399964736) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070879) (lf 747674506507845644) (lf 14967070879) (lf 14967070879)) (node (lf 3506477) (lf 8560172046994641551398) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1138699) (lf 3309935) (lf 1138699) (lf 1138699)) (node (lf 129204227498147) (lf 963864884029227052) (lf 129204227498147) (lf 129204227498147)) (node (lf 8486466157489704943750) (lf 9150639022727563657306) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 6494019607249497178132) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 94567329038380) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961004) (lf 9150566944242804670516) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714439) (lf 8559982879317617229832) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 972862187813208090) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 1116998268757737483) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023607) (lf 8043735281518988918842) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106603593) (lf 7305793433487435923464) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 8191102056431446442020) (lf 3162383) (lf 3162383))) (node (node (lf 8338730055520019054755) (lf 8043618171436002656284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1581121) (lf 981901273039798344) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 7231871351402665394188) (lf 15772475619) (lf 15772475619)) (node (lf 3522875) (lf 7305739408983605051434) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 7969885246033140170794) (lf 90117)) (node (lf 6778429477) (lf 7527136358968959959068) (lf 6778429477) (lf 6778429477)) (node (lf 35737953509409) (lf 981902372551442504) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876069) (lf 6494019602851450667020) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3359091) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 918828889500385324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 9150639028225121796196) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258185) (lf 7969822183543728963604) (lf 7047258185) (lf 7047258185))) (node (node (lf 12013723795) (lf 819754091852234763) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 9150620987438333214772) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 792708304429383688) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 6789140494130157486106) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 9060614216) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120705081) (lf 8412679170193105797178) (lf 8120705081) (lf 8120705081)) (node (lf 1549304248486510676) (lf 8781532959386884407304) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3326223) (lf 7453250307880231714852) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3457357) (lf 8560181059691454447664) (lf 1204359)) (node (lf 30239724199971) (lf 7896161312436369653788) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624729795) (lf 1117019159478976584) (lf 13624729795) (lf 13624729795)) (node (lf 125909249589412) (lf 7305793435686459179020) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 1053936878321745964) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 7305541231908302716936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 7010456384819777716246) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10537312403) (lf 864791193073483830) (lf 10537312403) (lf 10537312403)) (node (lf 1387139475112755220) (lf 918834384642572342) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698569875) (lf 7305649318299359805448) (lf 14698569875) (lf 14698569875)) (node (lf 8121032761) (lf 7969786158045244817434) (lf 8121032761) (lf 8121032761))) (node (node (lf 1279039888305635340) (lf 1117009263874179083) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414164371814629402) (lf 981890277923422272) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 6493920523659648335884) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375389) (lf 7969885242734605287460) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 8560262128882793775160) (lf 4630618117)) (node (lf 7046832167) (lf 1116978477548830748) (lf 7046832167) (lf 7046832167)) (node (lf 117111747289283) (lf 9150548947436481200212) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 6789095454835348815892) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302667) (lf 963856091493089308) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 864790089333997620) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478159274122) (lf 8191020976244990836744) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503521126143398363182) (lf 8191102048734865047574) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 84023517546408279781031942) (lf 954865381221548043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65425170161703) (lf 9150611981338590085174) (lf 65425170161703) (lf 65425170161703)) (node (lf 118761551593620) (lf 6789167505832317108232) (lf 118761551593620) (lf 118761551593620)) (node (lf 16510599358) (lf 1044925280483049504) (lf 16510599358) (lf 16510599358))) (node (node (lf 6375596055) (lf 1117018059967332363) (lf 6375596055) (lf 6375596055)) (node (lf 1581229) (lf 954868681635692608) (lf 1581229) (lf 1581229)) (node (lf 1576312102422429726) (lf 6051225687487578062860) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3522857) (lf 7453313359374526644262) (lf 3522857) (lf 3522857)))) (node (node (node (lf 188423) (lf 3539301) (lf 8560289157077627813956) (lf 188423)) (node (lf 10920940896786848186376) (lf 9150422824656682041388) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 56630151028807) (lf 9150611998930776129622) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 1044916484389994516) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 864785695783780396) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 8412634130898297126964) (lf 62125695688749) (lf 62125695688749)) (node (lf 6375989319) (lf 693629111553441800) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 8191246163922941165590) (lf 974931) (lf 974931))) (node (node (lf 14563844233) (lf 963875882433953856) (lf 14563844233) (lf 14563844233)) (node (lf 7010591510958326464662) (lf 981886979388538938) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 7305739390291907379208) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 891820483057057824) (lf 3178761) (lf 3178761))) (node (node (lf 6644080675) (lf 774704905331245084) (lf 6644080675) (lf 6644080675)) (node (lf 12953575607) (lf 9150620994035402981440) (lf 12953575607) (lf 12953575607)) (node (lf 6913040483) (lf 882782497342226444) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 8560262118987189125158) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 7453313364872084783152) (lf 155659)) (node (lf 125906229436579) (lf 8412580074508629049372) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575601) (lf 117655261069384) (lf 12953575601) (lf 12953575601)) (node (lf 1603338648727339076) (lf 6789194529629104635916) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1155085) (lf 3506547) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1117021358502314090) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 8191237155624174780436) (lf 8121032777) (lf 8121032777))) (node (node (lf 7748434236364146507923) (lf 954862082686615563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 837769593765707830) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 891787497707929608) (lf 5839151171) (lf 5839151171)) (node (lf 2040055) (lf 6272640667264605274138) (lf 2040055) (lf 2040055))) (node (node (lf 120409073868947) (lf 954875280248963148) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184567) (lf 981886980865081402) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384981) (lf 8781541966586139164680) (lf 14564384981) (lf 14564384981)) (node (lf 3162391) (lf 7010555471708161441828) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3391829) (lf 8781623053369664536624) (lf 1335435)) (node (lf 127005875364007) (lf 8043744272225569259548) (lf 127005875364007) (lf 127005875364007)) (node (lf 15235375299) (lf 954875278705459276) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 8560181039900245147660) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253969) (lf 136348770959367) (lf 253969) (lf 253969)) (node (lf 11879686309) (lf 819754093060210740) (lf 11879686309) (lf 11879686309)) (node (lf 129206509478091) (lf 8559919828922833928200) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 792716001010778134) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10537312389) (lf 963870384875814966) (lf 10537312389) (lf 10537312389)) (node (lf 99517816152213) (lf 1116992771199664182) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522516036) (lf 8781388844198808289288) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136904835801273) (lf 7969822186842263846938) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537361549) (lf 1035945568885194763) (lf 10537361549) (lf 10537361549)) (node (lf 12819325099) (lf 105560633049152) (lf 12819325099) (lf 12819325099)) (node (lf 122610245066955) (lf 7305577262904345001996) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 6494019617145101828134) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3162463) (lf 7969876249829001691198) (lf 10000343173)) (node (lf 3825606693) (lf 810742495758942252) (lf 3825606693) (lf 3825606693)) (node (lf 117111747289221) (lf 9150566961834990714964) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 7969687075554907602964) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433735) (lf 1053928081825431559) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 8043645206227906461748) (lf 11879702695) (lf 11879702695)) (node (lf 182524098199564) (lf 6051207670890045292552) (lf 182524098199564) (lf 182524098199564)) (node (lf 131407411994799) (lf 7231916392896497319958) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429708439) (lf 981886982677020730) (lf 14429708439) (lf 14429708439)) (node (lf 101717107957911) (lf 9150639002936354357302) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 7453250292487068925960) (lf 48934106488855) (lf 48934106488855)) (node (lf 991297) (lf 891803990382395424) (lf 991297) (lf 991297))) (node (node (lf 12819095703) (lf 1117019160754192486) (lf 12819095703) (lf 12819095703)) (node (lf 1417373) (lf 8486466149786613104704) (lf 1417373) (lf 1417373)) (node (lf 1827035) (lf 7010456379322219577356) (lf 1827035) (lf 1827035)) (node (lf 3260715) (lf 8781478932684030279718) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1237127) (lf 3391851) (lf 8560289158177139441734) (lf 1237127)) (node (lf 58827831861283) (lf 8043645201829859950636) (lf 58827831861283) (lf 58827831861283)) (node (lf 98531217821732469624815622) (lf 9150639020528540401750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 8191093040436098662420) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456905) (lf 963864887586111532) (lf 11879456905) (lf 11879456905)) (node (lf 7583703085) (lf 954862084565925940) (lf 7583703085) (lf 7583703085)) (node (lf 1695943) (lf 6493947543058389352456) (lf 1695943) (lf 1695943)) (node (lf 679987) (lf 747682203089240090) (lf 679987) (lf 679987))) (node (node (lf 118757323341960) (lf 1026926274868150283) (lf 118757323341960) (lf 118757323341960)) (node (lf 9076653869361651826838) (lf 102262098165818) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 8560117987306438590472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326217) (lf 1071984262045827104) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 8633886960198017777692) (lf 12013838499) (lf 12013838499)) (node (lf 105015911309471) (lf 954875276826345544) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 6493992581253686394892) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 6789194546121779052586) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3408201) (lf 8781478938181588418608) (lf 548883)) (node (lf 1026919682631049378) (lf 954848888547246108) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1597507) (lf 1053962166686400584) (lf 1597507) (lf 1597507)) (node (lf 1603338648727093284) (lf 8191147079233580695564) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 42334217674757) (lf 3408249) (lf 42334217674757) (lf 42334217674757)) (node (lf 26941055082509) (lf 9150548925446248644652) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532535098123534344) (lf 630578716770140168) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638249700) (lf 8560181044298291658772) (lf 15638249700) (lf 15638249700))) (node (node (lf 46732801122323) (lf 1035926877187244043) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 7822284278442500816950) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 1044909887320227848) (lf 14430150867) (lf 14430150867)) (node (lf 2023655) (lf 7305658335394219212826) (lf 2023655) (lf 2023655))) (node (node (lf 8043618171440365453450) (lf 1117004867103031372) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 9150611983537613340730) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 8781623031379431981064) (lf 16711885013) (lf 16711885013)) (node (lf 3293463) (lf 7969786163542802956324) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3539285) (lf 8191237175415384080440) (lf 1597603)) (node (lf 1035927981531652230) (lf 8634058096983858167836) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 46734412128323) (lf 9150566957436944203852) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 6124994653782087483412) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647199) (lf 819740903148535836) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 8486322028001467220020) (lf 1433647) (lf 1433647)) (node (lf 120410416439491) (lf 666607513789169672) (lf 120410416439491) (lf 120410416439491)) (node (lf 130857655943338) (lf 6272631657866327261206) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14295408773) (lf 100064887177270) (lf 14295408773) (lf 14295408773)) (node (lf 12148056213) (lf 954863184077553718) (lf 12148056213) (lf 12148056213)) (node (lf 119311307530437) (lf 7010510420318724866056) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531562716496056) (lf 8560145018799807512602) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214846491) (lf 1117010364392734806) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 8486421113790339317824) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489244874) (lf 8559955859918876213260) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277089) (lf 6789194543922755797030) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 8560181067388035842110) (lf 11074117765)) (node (lf 7046897701) (lf 810742498443296812) (lf 7046897701) (lf 7046897701)) (node (lf 954875284410613892) (lf 1053958868554301524) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941351) (lf 747678904554356756) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695919) (lf 1116978477548142599) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 864790092018352180) (lf 12819226795) (lf 12819226795)) (node (lf 13758980237) (lf 7010438362724686807048) (lf 13758980237) (lf 13758980237)) (node (lf 16040911023) (lf 8560081966206000955414) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551422750854) (lf 102262098051083) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 7896071256936496496698) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 7010555456314998652936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 882802288551657504) (lf 3195139) (lf 3195139))) (node (node (lf 10625612834976808796176) (lf 136347495825415) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356244527) (lf 8412697187890150195264) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827023) (lf 7969687071156861091852) (lf 1827023) (lf 1827023)) (node (lf 3391789) (lf 7305793449980110340134) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899086345) (lf 3539307) (lf 4899086345) (lf 4899086345)) (node (lf 90068884532267569981440010) (lf 9150449846254446313516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1035941177349128326) (lf 1035947768579670106) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161895) (lf 7305658332095684329492) (lf 7584161895) (lf 7584161895))) (node (node (lf 1543675923) (lf 1035922481624170540) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 963869283820683316) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966972619) (lf 7305604282303086018568) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 882790193923620890) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 105562445316160) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 918836586081779770) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 7969849198544423469064) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260685) (lf 7010510435711887654948) (lf 3260685) (lf 3260685))) (node (node (lf 15235080355) (lf 819740901605031964) (lf 15235080355) (lf 15235080355)) (node (lf 12819292335) (lf 112157702848584) (lf 12819292335) (lf 12819292335)) (node (lf 15772459235) (lf 6494001588452941152268) (lf 15772459235) (lf 15772459235)) (node (lf 3440955) (lf 7969786166841337839658) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 7969876242132420296752) (lf 1204357)) (node (lf 1026919682631049348) (lf 85769423749148) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13356277955) (lf 1053967664244621384) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 8191183108030599725068) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 1026915280557473836) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829174317131) (lf 6493884492663606050824) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925227) (lf 8560262109091584475156) (lf 1925227) (lf 1925227))) (node (node (lf 46732801122309) (lf 1116991671687872519) (lf 46732801122309) (lf 46732801122309)) (node (lf 1482805) (lf 8486367065097252634678) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 6493992579054663139336) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 6789167515727921758234) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 1026937272333533268) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115739) (lf 1116994970223247418) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 666609712812425228) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 8560118002699601379364) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3227993) (lf 8191246182614638837816) (lf 1409359877)) (node (lf 2617548809) (lf 1026906484464451612) (lf 2617548809) (lf 2617548809)) (node (lf 55531042086981) (lf 1053954470507790412) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643271) (lf 8191029990041315360788) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187975) (lf 864776894657298443) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 7527109350565335220276) (lf 7449485359) (lf 7449485359)) (node (lf 8043708269824413548682) (lf 7010429355525432049672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929895) (lf 6494001593950499291158) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1237015) (lf 864793392365174842) (lf 1237015) (lf 1237015)) (node (lf 34638441930775) (lf 9150548930943806783542) (lf 34638441930775) (lf 34638441930775)) (node (lf 118761551708356) (lf 7969741112153366380552) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577716415) (lf 8560262112390119358490) (lf 16577716415) (lf 16577716415))) (node (node (lf 2080595991) (lf 119854284357643) (lf 2080595991) (lf 2080595991)) (node (lf 1532085) (lf 8043735284817523802176) (lf 1532085) (lf 1532085)) (node (lf 999919527894007962) (lf 6124994649384040972300) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 8560081975002093977638) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 8560199085085080240196) (lf 13221798021)) (node (lf 7046832137) (lf 819749697698054188) (lf 7046832137) (lf 7046832137)) (node (lf 1026937276964839556) (lf 981902374027870294) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9076870068535266394278) (lf 882786895388737556) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 819749699241558060) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 963869282075738164) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 7969669054559328321544) (lf 1695823) (lf 1695823)) (node (lf 7584210993) (lf 8191183113528157863958) (lf 7584210993) (lf 7584210993))) (node (node (lf 12416376969) (lf 105562176553024) (lf 12416376969) (lf 12416376969)) (node (lf 100617327796375) (lf 9150449853951027707962) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 7969786148149640167432) (lf 135804250415303) (lf 135804250415303)) (node (lf 3318163) (lf 972878680487821344) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 6641602571436743295004) (lf 1335331) (lf 1335331)) (node (lf 11732412989545260630046) (lf 9150566950839874437184) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967038159) (lf 765688905285763084) (lf 14967038159) (lf 14967038159)) (node (lf 3522861) (lf 7969885243834116915238) (lf 3522861) (lf 3522861)))) (node (node (node (lf 106507) (lf 3342703) (lf 106507) (lf 106507)) (node (lf 129205167038635) (lf 981879282807144492) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166964805) (lf 1117012562409291866) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454227529) (lf 7305676346494193844244) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094675) (lf 1116987273641295879) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 8486529193584326639668) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040845519) (lf 8781343808202534502408) (lf 16040845519) (lf 16040845519)) (node (lf 135255098540210) (lf 1044919782924877850) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 85231410240267290920763402) (lf 1116998270033264704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639543) (lf 8412670162993851039802) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882133) (lf 7453367386077380771848) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 8560036937906308562980) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 8412553052910864777244) (lf 1351717) (lf 1351717)) (node (lf 35738356228129) (lf 1026937269984591944) (lf 35738356228129) (lf 35738356228129)) (node (lf 15504007363) (lf 7305658327697637818380) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 8560118005998136262698) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 8560262121186212380714) (lf 286725)) (node (lf 55528894341157) (lf 7822284264148849655836) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543153) (lf 1026938369496236104) (lf 4362543153) (lf 4362543153)) (node (lf 57731139264581) (lf 7453250294686092181516) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1269899) (lf 3391859) (lf 1269899) (lf 1269899)) (node (lf 8633913991695816810634) (lf 9150503889449974857772) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729259986953) (lf 1117018059967430756) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 8560117993903508357140) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161207443) (lf 864790093561856052) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 1053941276368257076) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 828737101985218568) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7305649328194964455450) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073885339) (lf 9329049672) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639157) (lf 8634040099078023069754) (lf 12416639157) (lf 12416639157)) (node (lf 1549304248486510664) (lf 7453376393276635529224) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3178773) (lf 7969759141945038684196) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3490125) (lf 7969903263730184568880) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 8043735265026314502172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161600707) (lf 128650377510984) (lf 14161600707) (lf 14161600707)) (node (lf 127558718357668) (lf 7969876222341210996748) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611234469) (lf 9150638997438796218412) (lf 11611234469) (lf 11611234469)) (node (lf 99740291179273090748661770) (lf 7453115184498247565320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 7305604289999667413014) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12147925139) (lf 864791188308672523) (lf 12147925139) (lf 12147925139)) (node (lf 12416622771) (lf 954863182198407222) (lf 12416622771) (lf 12416622771)) (node (lf 8043744303020015894674) (lf 7453223270889304653832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8120901689) (lf 8560081968405024210970) (lf 8120901689) (lf 8120901689))) (node (node (lf 1279038238836817932) (lf 1117009265149542484) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814563866) (lf 1026926274868215872) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275482) (lf 6789068428839538032652) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440925) (lf 8560181053094384680996) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 8560289150480558047288) (lf 4630683653)) (node (lf 3825524745) (lf 6715425585324827770924) (lf 3825524745) (lf 3825524745)) (node (lf 125907840311491) (lf 8412697198885266473044) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288199) (lf 7010456383720266088468) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433739) (lf 981870486713761803) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 7527136372163099492404) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 8559955857719852957704) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 8560036930209727168534) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12282159251) (lf 963872580610506763) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 1035927977370370102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 7010528434717234380808) (lf 1761367) (lf 1761367)) (node (lf 15973728446) (lf 792724797103849504) (lf 15973728446) (lf 15973728446))) (node (node (lf 10671579287) (lf 1117018061242564708) (lf 10671579287) (lf 10671579287)) (node (lf 1581213) (lf 9150539929242110165056) (lf 1581213) (lf 1581213)) (node (lf 1576312102153994270) (lf 6125012663782550487052) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3162411) (lf 7969822193439333613606) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3359079) (lf 8781695121958818873412) (lf 319495)) (node (lf 1400875) (lf 864785691287486508) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 1035945569556414550) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 6125057704176870785044) (lf 1908841) (lf 1908841))) (node (node (lf 9731940489) (lf 94567328710700) (lf 9731940489) (lf 9731940489)) (node (lf 4362477615) (lf 918833287546896436) (lf 4362477615) (lf 4362477615)) (node (lf 7449731143) (lf 6051225685288554807304) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 8560181045397803286550) (lf 974899) (lf 974899))) (node (node (lf 14564139157) (lf 963875879145439243) (lf 14564139157) (lf 14564139157)) (node (lf 9076653869361651925158) (lf 1026922976333332538) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 7453313342881852227592) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 1044942872669356064) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 9150359765465805717532) (lf 2886000675) (lf 2886000675)) (node (lf 12953575599) (lf 1053947873438023744) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 891789696731185164) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 8781623047872106397734) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 7969822198936891752496) (lf 286731)) (node (lf 125905692565637) (lf 864776897878818844) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691389105) (lf 1117010363385823304) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603338648727339044) (lf 7231916387398939181068) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 42333143965709) (lf 3539315) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 8412679162496524402732) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745161) (lf 5460866824533992112136) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835916005) (lf 8560172037099036901396) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1220629) (lf 981883680853491723) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 9150422830154240180278) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 909801896485847048) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 6789149501329412243482) (lf 16712130791) (lf 16712130791))) (node (node (lf 6862900449933387776138) (lf 1026932874287022156) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622839) (lf 9150566947541339553850) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 7969903241739952013320) (lf 16711885015) (lf 16711885015)) (node (lf 3211543) (lf 7231916400593078714404) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3424597) (lf 8560289146082511536176) (lf 1597579)) (node (lf 819750800901554310) (lf 8412679153700431380508) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 7969903243938975268876) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385041) (lf 774704900767711243) (lf 385041) (lf 385041)) (node (lf 11879686285) (lf 7896026217641687826484) (lf 11879686285) (lf 11879686285)) (node (lf 120410282221763) (lf 8781280757807751200776) (lf 120410282221763) (lf 120410282221763)) (node (lf 129207851638955) (lf 891795194289324054) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12147990677) (lf 981884780365135883) (lf 12147990677) (lf 12147990677)) (node (lf 12416622757) (lf 918834387058524214) (lf 12416622757) (lf 12416622757)) (node (lf 1531272257522515988) (lf 6272640657369000624136) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708339416) (lf 8191183115727181119514) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10537312397) (lf 117655261069319) (lf 10537312397) (lf 10537312397)) (node (lf 12819325083) (lf 1116998268757803072) (lf 12819325083) (lf 12819325083)) (node (lf 122610245066907) (lf 7453151215494289850380) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 6789167522324991524902) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074084997) (lf 3211615) (lf 8191237178713918963774) (lf 11074084997)) (node (lf 3288637449) (lf 7527082324569524437036) (lf 3288637449) (lf 3288637449)) (node (lf 125907840311429) (lf 1026937270790029396) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 8191048004439824875540) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695879) (lf 85770967580700) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 8412580087702768582708) (lf 12819243183) (lf 12819243183)) (node (lf 1495237412451287052) (lf 6124994647185017716744) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943823) (lf 7305703369191469744150) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429905047) (lf 1026922976333217803) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091751) (lf 1116992771199991862) (lf 105015777091751) (lf 105015777091751)) (node (lf 47834326425623) (lf 7969759126551875895304) (lf 47834326425623) (lf 47834326425623)) (node (lf 925761) (lf 1044926379994693664) (lf 925761) (lf 925761))) (node (node (lf 14966579351) (lf 128652189499498) (lf 14966579351) (lf 14966579351)) (node (lf 864793395117523100) (lf 8634040102376557953088) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 14967070879) (lf 7231817308207136849932) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 7305766428382346068006) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1368199) (lf 3441003) (lf 8781650087062056714310) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 8412580083304722071596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821735768226848774) (lf 1117010363386036310) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274597) (lf 8560027921910960783380) (lf 7047274597) (lf 7047274597))) (node (node (lf 1187977) (lf 981879282806915083) (lf 1187977) (lf 1187977)) (node (lf 62126769446957) (lf 9150539922645040398388) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827023) (lf 6789095448238279049224) (lf 1827023) (lf 1827023)) (node (lf 1666396739890462770) (lf 765696601867157530) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118759605059732) (lf 1035933474257109003) (lf 118759605059732) (lf 118759605059732)) (node (lf 9076653868811560468630) (lf 1116994970222919738) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 7231979435594699227144) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178765) (lf 6272640672762163413028) (lf 3178765) (lf 3178765))) (node (node (lf 15235063971) (lf 810733702350274588) (lf 15235063971) (lf 15235063971)) (node (lf 12819325111) (lf 981896874993221704) (lf 12819325111) (lf 12819325111)) (node (lf 7181459491) (lf 7453223273088327909388) (lf 7181459491) (lf 7181459491)) (node (lf 3408183) (lf 7010555475006696325162) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 8560145030894435418160) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 981870486714122268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4765294659) (lf 119854284357704) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425541) (lf 8560081960708442816524) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 981879284283686956) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12101532535098123517960) (lf 6051162634893771505672) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136355080093924) (lf 8191264177221939052564) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 29139004465157) (lf 98963563118599) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824099) (lf 7896071254737473241142) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 1071931485487104008) (lf 14698586323) (lf 14698586323)) (node (lf 2023639) (lf 7969741122048971030554) (lf 2023639) (lf 2023639))) (node (node (lf 8043618172539877081226) (lf 963886877550231636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 9150620990736868098106) (lf 16711688377) (lf 16711688377)) (node (lf 1777877) (lf 8560289124092278980616) (lf 1777877) (lf 1777877)) (node (lf 3326231) (lf 8560081973902582349860) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 8560172056890246201400) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 981870488190664732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 1026932872743518284) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 6493929535256949604372) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647215) (lf 819740897712504843) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 819754095744565300) (lf 3288719403) (lf 3288719403)) (node (lf 129206509461699) (lf 6124985639985762959368) (lf 129206509461699) (lf 129206509461699)) (node (lf 129207784521898) (lf 6493992586751244533782) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14295670933) (lf 1116992772206690358) (lf 14295670933) (lf 14295670933)) (node (lf 828761849185206420) (lf 9150539923744552026166) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311307530389) (lf 7231871349203642138632) (lf 119311307530389) (lf 119311307530389)) (node (lf 136904768684216) (lf 8560172040397571784730) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 2214846487) (lf 1117010364661170262) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 918839884616663104) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489244826) (lf 8781316788803793485836) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293473) (lf 7305703377987562766374) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 7969885260326791331908) (lf 13221601413)) (node (lf 7046733833) (lf 9150395803058917769260) (lf 7046733833) (lf 7046733833)) (node (lf 1026932878448541828) (lf 9150639019429028773972) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 765693303332274196) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842271574581133446) (lf 1116978477548142603) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 9150449850652492824628) (lf 16040452267) (lf 16040452267)) (node (lf 112713566560397) (lf 7231799291609604079624) (lf 112713566560397) (lf 112713566560397)) (node (lf 1076488969238724782) (lf 7010591492808599076886) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10134659209) (lf 102263910432826) (lf 10134659209) (lf 10134659209)) (node (lf 135802102669463) (lf 8412580091001303466042) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110882003) (lf 7231916385199915925512) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227907) (lf 891809487940616224) (lf 3227907) (lf 3227907))) (node (node (lf 1297054836638056464) (lf 136348502524016) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 35738356244511) (lf 8486484164185122619456) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 8559982881516640485388) (lf 1826975) (lf 1826975)) (node (lf 3440941) (lf 7969876236634862157862) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205138888510980100) (lf 3260783) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 918828887084433452) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035945575395639430) (lf 9150621008329054142554) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032807) (lf 8191102047635353419796) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812111379) (lf 94567060602924) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 9150548929844295155764) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 7453178234893030866952) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 891797393312579610) (lf 1859795) (lf 1859795))) (node (node (lf 32437673631771) (lf 1116998268757737479) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524279136309) (lf 9150503897146556252218) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 8191210127429340741640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 7305658340891777351716) (lf 3293453) (lf 3293453))) (node (node (lf 12013887651) (lf 9150404801462079504412) (lf 12013887651) (lf 12013887651)) (node (lf 12819292319) (lf 1117004865827602504) (lf 12819292319) (lf 12819292319)) (node (lf 15369789635) (lf 6789149493632830849036) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 8560081977201117233194) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 8191237171017337569328) (lf 1335429)) (node (lf 1368103) (lf 1116978477548503068) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 125351842578504) (lf 13624713411) (lf 13624713411)) (node (lf 127558718603460) (lf 8560117989505461846028) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 81000834017453136398098442) (lf 3539321) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351106279510409228) (lf 9150611975841031946284) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 50032947060803) (lf 6789032397843495747592) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076604459) (lf 8560289130689348747284) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10182836931262867980292) (lf 1116991672695062580) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387139475112869924) (lf 8633941017687197483062) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134467) (lf 6789140484234552836104) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 6789194537325686030362) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 1035944469373550603) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 918839882200711232) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 6051198665889813790732) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277083) (lf 7305793448880598712356) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 8560181064089500958776) (lf 4630585349)) (node (lf 7046750245) (lf 9150611967044938924060) (lf 7046750245) (lf 7046750245)) (node (lf 55531042021381) (lf 9150639015030982262860) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608643239) (lf 6051225691885624573972) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302673) (lf 85771235688476) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 8043618184630142189620) (lf 3154468903) (lf 3154468903)) (node (lf 8634004080183119200394) (lf 7231790284410349322248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856897103) (lf 6789149499130388987926) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10256632915856606773254) (lf 102259413696523) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 31339772698647) (lf 981884781841825846) (lf 31339772698647) (lf 31339772698647)) (node (lf 118761551708308) (lf 8191102041038283653128) (lf 118761551708308) (lf 118761551708308)) (node (lf 16040845503) (lf 747687700647411744) (lf 16040845503) (lf 16040845503))) (node (node (lf 4228112411) (lf 119856096477274) (lf 4228112411) (lf 4228112411)) (node (lf 1532077) (lf 8412670166292385923136) (lf 1532077) (lf 1532077)) (node (lf 1826911) (lf 6272568601973985820684) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7010591501604692099110) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3424613) (lf 8781560013969997512772) (lf 7231862348606289805445)) (node (lf 7046897673) (lf 9150404810258172526636) (lf 7046897673) (lf 7046897673)) (node (lf 1630279) (lf 9150566962934502342742) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 891794094777696276) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 837764092583575563) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 1026919677798449204) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302214727) (lf 8191029983444245594120) (lf 5302214727) (lf 5302214727)) (node (lf 7584161841) (lf 8560117995003019984918) (lf 7584161841) (lf 7584161841))) (node (node (lf 14563860617) (lf 105557948629003) (lf 14563860617) (lf 14563860617)) (node (lf 105015642742935) (lf 918836583665827898) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 8560081958509419560968) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 999900278654697504) (lf 3482023) (lf 3482023))) (node (node (lf 2617548835) (lf 8043555121041219354652) (lf 2617548835) (lf 2617548835)) (node (lf 12953575611) (lf 1026926275673751616) (lf 12953575611) (lf 12953575611)) (node (lf 1827033) (lf 792710503452639244) (lf 1827033) (lf 1827033)) (node (lf 3309873) (lf 8191246172719034187814) (lf 3309873) (lf 3309873)))) (node (node (node (lf 221195) (lf 3408241) (lf 221195) (lf 221195)) (node (lf 129204361715875) (lf 1026915279751938092) (lf 129204361715875) (lf 129204361715875)) (node (lf 57729259987013) (lf 1035953266137808996) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161893) (lf 7305703368091958116372) (lf 7584161893) (lf 7584161893))) (node (node (lf 12013707411) (lf 1116987274648551468) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 1026919678603984948) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1695949) (lf 738665108095631368) (lf 1695949) (lf 1695949)) (node (lf 2023543) (lf 6125057707475405668378) (lf 2023543) (lf 2023543))) (node (node (lf 85232590831888008332066826) (lf 112159246352456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 954865383100809274) (lf 4362543157) (lf 4362543157)) (node (lf 66526426882121) (lf 7969876220142187741192) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 6494019616045590200356) (lf 3244303) (lf 3244303))) (node (node (lf 55528357404707) (lf 837755300114546716) (lf 55528357404707) (lf 55528357404707)) (node (lf 35738356162593) (lf 1035944469373550664) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 7453232280287582666764) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 7305793452179133595690) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 7231952435987167510576) (lf 548869)) (node (lf 55528357404677) (lf 7896071240443822080028) (lf 55528357404677) (lf 55528357404677)) (node (lf 4362477601) (lf 1035945568885194824) (lf 4362477601) (lf 4362477601)) (node (lf 55531981545509) (lf 7969759128750899150860) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1400971) (lf 3424627) (lf 1400971) (lf 1400971)) (node (lf 8633913990596238000266) (lf 7896161321232462676012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57730333745221) (lf 9150639029324633423974) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121098345) (lf 7305766418486741418004) (lf 8121098345) (lf 8121098345))) (node (node (lf 12013756563) (lf 864790088797028363) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 9150639001836842729524) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 855758700152094728) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7969732114849716273178) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194820755) (lf 136348502523976) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614297269) (lf 963872582355566650) (lf 136901614297269) (lf 136901614297269)) (node (lf 1549304248486494280) (lf 7969885227341442498568) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3195157) (lf 8560054952304818077732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3539277) (lf 8560199074089963962416) (lf 1597575)) (node (lf 127005338427555) (lf 954848890426392604) (lf 127005338427555) (lf 127005338427555)) (node (lf 15235342531) (lf 1117021358502264904) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 8560172032700990390284) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 85771235328007) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 1116987273641852972) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385788735498) (lf 7969624018563054534664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 7969687076654419230742) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14295408787) (lf 918834388602028086) (lf 14295408787) (lf 14295408787)) (node (lf 101716973740197) (lf 963870381587365942) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 7969732104954111623176) (lf 1744981) (lf 1744981)) (node (lf 66527500640313) (lf 7010591495007622332442) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1279039888305586188) (lf 981902375571374166) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414162721943142426) (lf 1035933474257174592) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224209946) (lf 7010429357724455305228) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473693) (lf 8560262117887677497380) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 8781695115361749106744) (lf 4630814725)) (node (lf 7046897703) (lf 6862999537914772619308) (lf 7046897703) (lf 7046897703)) (node (lf 125908377182403) (lf 8486484175180238897236) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288167) (lf 7231817312605183361044) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695883) (lf 1035913683047514123) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 7822284277342989189172) (lf 7449600047) (lf 7449600047)) (node (lf 42336231399437) (lf 5682272789415183171592) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943847) (lf 6494019608349008805910) (lf 16040943847) (lf 16040943847))) (node (node (lf 14429642899) (lf 963872584167505978) (lf 14429642899) (lf 14429642899)) (node (lf 105015777091763) (lf 9150620988537844842550) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775721031) (lf 7231889363602151653384) (lf 52232775721031) (lf 52232775721031)) (node (lf 135255903944894) (lf 828753594659684384) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 12819095707) (lf 126451354222603) (lf 12819095707) (lf 12819095707)) (node (lf 1482925) (lf 8043744292016778559552) (lf 1482925) (lf 1482925)) (node (lf 14967070935) (lf 6272586616372495335436) (lf 14967070935) (lf 14967070935)) (node (lf 3195179) (lf 8191183122324250886182) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3408231) (lf 8560262136579375169606) (lf 581639)) (node (lf 58827831877675) (lf 7822284272944942678060) (lf 58827831877675) (lf 58827831877675)) (node (lf 98530627489893313900199942) (lf 9150621006130030886998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 6272631656766815633428) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456909) (lf 954857684640038923) (lf 11879456909) (lf 11879456909)) (node (lf 4362477613) (lf 9150503893848021368884) (lf 4362477613) (lf 4362477613)) (node (lf 7449862223) (lf 6125012661583527231496) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 8560262110191096102934) (lf 811091) (lf 811091))) (node (node (lf 14564139145) (lf 963875882702389312) (lf 14564139145) (lf 14564139145)) (node (lf 9076653869361651925142) (lf 1035930175722291258) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 7969822176946659196936) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227913) (lf 1044943972181000224) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 6715425576528734748700) (lf 11208532131) (lf 11208532131)) (node (lf 12953575583) (lf 9150639008433912496192) (lf 12953575583) (lf 12953575583)) (node (lf 6778806339) (lf 972854491231813644) (lf 6778806339) (lf 6778806339)) (node (lf 3506485) (lf 8560289140584953397286) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 8191183127821809025072) (lf 548875)) (node (lf 125906229436549) (lf 9150449837458353291292) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953526449) (lf 1026940568519524424) (lf 12953526449) (lf 12953526449)) (node (lf 13134550210374361710628) (lf 7305703363693911605260) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 24740957888517) (lf 3252619) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055131661) (lf 8634040091381441675308) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101532535098123534404) (lf 5534653800828964536328) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136355080093924) (lf 7453376399873705295892) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 29139004465171) (lf 981883684142137396) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550856883) (lf 864791188845625398) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 972852292208558088) (lf 6107586627) (lf 6107586627)) (node (lf 16712130775) (lf 7010510430214329516058) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043492070650799079562) (lf 112159515082828) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 8486529196882861523002) (lf 12953526453) (lf 12953526453)) (node (lf 1777879) (lf 8560199052099731406856) (lf 1777879) (lf 1777879)) (node (lf 3227927) (lf 7305703376888051138596) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3473749) (lf 7305766438277950718008) (lf 1335443)) (node (lf 1035923583015338118) (lf 963856089681149980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336097181763) (lf 963882477960216652) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029808365607) (lf 8560262104693537964044) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 647185) (lf 810733698323546123) (lf 647185) (lf 647185)) (node (lf 11611185293) (lf 8043600170231632674868) (lf 11611185293) (lf 11611185293)) (node (lf 129206375243971) (lf 5534689829625983565832) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857656139978) (lf 1044917583901622294) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14295474325) (lf 981884783653765174) (lf 14295474325) (lf 14295474325)) (node (lf 12416622741) (lf 9150503894947532996662) (lf 12416622741) (lf 12416622741)) (node (lf 1531270608053633044) (lf 6494001586253917896712) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708339384) (lf 8560117997202043240474) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 86321998758028) (lf 117656804786262) (lf 86321998758028) (lf 86321998758028)) (node (lf 12550758555) (lf 7896125303430559924288) (lf 12550758555) (lf 12550758555)) (node (lf 122610245001371) (lf 7969660049559096819724) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 7010528451209908797478) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221568645) (lf 3277151) (lf 8560172060188781084734) (lf 13221568645)) (node (lf 7046832165) (lf 7896017206044386557996) (lf 7046832165) (lf 7046832165)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 8559982885914686996500) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433759) (lf 85769423388683) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 8486367063997741006900) (lf 16040468655) (lf 16040468655)) (node (lf 182524098150412) (lf 6493929528659879837704) (lf 182524098150412) (lf 182524098150412)) (node (lf 16040943791) (lf 7969786155846221561878) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985488019) (lf 1035930175722176523) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 864793387868880954) (lf 105015777091735) (lf 105015777091735)) (node (lf 65427317907527) (lf 8560054936911655288840) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162371) (lf 891806189405683744) (lf 3162371) (lf 3162371))) (node (node (lf 14966841503) (lf 1117021358502264843) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 963875880890449984) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 7305604284502109274124) (lf 1827031) (lf 1827031)) (node (lf 3326251) (lf 7453340380972290916390) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1630343) (lf 3457387) (lf 8781695123058330501190) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 8633941012189639344172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821735768159698950) (lf 1026940569324912730) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 6494001592850987663380) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1450129) (lf 1026915282369413164) (lf 1450129) (lf 1450129)) (node (lf 7583834161) (lf 8412679166894570913844) (lf 7583834161) (lf 7583834161)) (node (lf 1958095) (lf 7010456377123196321800) (lf 1958095) (lf 1958095)) (node (lf 2023651) (lf 828746997589868570) (lf 2023651) (lf 2023651))) (node (node (lf 118759605059720) (lf 105562176880704) (lf 118759605059720) (lf 118759605059720)) (node (lf 1515577) (lf 7896125300132025040954) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 7305766411889671651336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 6494001601647080685604) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 9150395794262824747036) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 1026932871938015304) (lf 12819325103) (lf 12819325103)) (node (lf 106993846205060452603936802) (lf 7969732107153134878732) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3359035) (lf 7305703380186586021930) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 7305793455477668479024) (lf 1106053)) (node (lf 1026919682161262724) (lf 1026906483658915868) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5033730115) (lf 1117012562409111624) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425509) (lf 7305739392490930634764) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 9150566939844758159404) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1663051) (lf 6124949611188743929864) (lf 1663051) (lf 1663051)) (node (lf 16644907238) (lf 8560199058696801173524) (lf 16644907238) (lf 16644907238))) (node (node (lf 46731190509573) (lf 98963563118603) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550824083) (lf 8043645207327418089526) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 6125057697579801018376) (lf 14295916739) (lf 14295916739)) (node (lf 2023607) (lf 8560036932408750424090) (lf 2023607) (lf 2023607))) (node (node (lf 1286173) (lf 963886874261880843) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780468) (lf 1053944574903140410) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16711885013) (lf 5534689831825006821388) (lf 16711885013) (lf 16711885013)) (node (lf 3162395) (lf 8781442902787499622436) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3424599) (lf 7453376419664914595896) (lf 1089541)) (node (lf 3288653861) (lf 9150566931048665137180) (lf 3288653861) (lf 3288653861)) (node (lf 55530505183301) (lf 9150611993433217990732) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 7231799298206673846292) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81605370723245044590002182) (lf 819740903416971292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 9150404814656219037748) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 6493920521460625080328) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071985919098699946) (lf 6789140491931134230550) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117110136283269) (lf 1116992772475125814) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 8486466144289054965814) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 7305658325498614562824) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577847519) (lf 7969885237237047148570) (lf 16577847519) (lf 16577847519))) (node (node (lf 4228128799) (lf 1035947767908483083) (lf 4228128799) (lf 4228128799)) (node (lf 855786745484361882) (lf 9150503900445091135552) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489179290) (lf 5682272791614206427148) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326241) (lf 7969786164642314584102) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 8560181070686570725444) (lf 11074183301)) (node (lf 3825606665) (lf 819749695013699628) (lf 3825606665) (lf 3825606665)) (node (lf 1026937276495052932) (lf 1117009263874408532) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805189808295) (lf 828743699054985236) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187857) (lf 1116978478823964700) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 918833285130944564) (lf 12819226791) (lf 12819226791)) (node (lf 13758931085) (lf 7305586267904576503816) (lf 13758931085) (lf 13758931085)) (node (lf 7584211049) (lf 7231952421693516349462) (lf 7584211049) (lf 7584211049))) (node (node (lf 12416376981) (lf 1116994970222805003) (lf 12416376981) (lf 12416376981)) (node (lf 105015642841255) (lf 8633941019886220738618) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 7305703361494888349704) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260675) (lf 1044931877552914464) (lf 3260675) (lf 3260675))) (node (node (lf 1297071879269629968) (lf 136347495825419) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 96111964126363120197550110) (lf 8634058116775067467840) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070935) (lf 738667307118886924) (lf 14967070935) (lf 14967070935)) (node (lf 3457325) (lf 8191237165519779430438) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79174032212100) (lf 3285391) (lf 79174032212100) (lf 79174032212100)) (node (lf 102815948431523) (lf 954857684640268332) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035945575865442438) (lf 1053962167089184858) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7047274569) (lf 8560036929110215540756) (lf 7047274569) (lf 7047274569))) (node (node (lf 1812127763) (lf 94565516541963) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 981883682330198068) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966972615) (lf 7969687068957837836296) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 909811792090497050) (lf 1859763) (lf 1859763))) (node (node (lf 32437539397651) (lf 1116998269764829248) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362543159) (lf 7896161328929044070458) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 8560145008904202862600) (lf 1777753) (lf 1777753)) (node (lf 3326221) (lf 7969741127546529169444) (lf 3326221) (lf 3326221))) (node (node (lf 15235113123) (lf 7896044218846057807900) (lf 15235113123) (lf 15235113123)) (node (lf 7084410014100092207262) (lf 963886874261880904) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789603) (lf 7010510422517748121612) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 7010591503803715354666) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 8560172052492199690288) (lf 1597573)) (node (lf 3691372583) (lf 918820093407363100) (lf 3691372583) (lf 3691372583)) (node (lf 14161584323) (lf 1117018059967332424) (lf 14161584323) (lf 14161584323)) (node (lf 127558718603428) (lf 7305766414088694906892) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 1035922479812231212) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829040083011) (lf 7010393326728413020168) (lf 58829040083011) (lf 58829040083011)) (node (lf 1630363545429098570) (lf 6051225692985136201750) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10182981046450943836164) (lf 1116991671687872523) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387139475112869908) (lf 864791191529979958) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134419) (lf 7010501413119470108680) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 7231916395095520575514) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 116555749425163) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 954868679756546112) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 6124985642184786214924) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 7969876235535350530084) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 8191264197013148352568) (lf 1409392645)) (node (lf 3825606695) (lf 9150620974244193681436) (lf 3825606695) (lf 3825606695)) (node (lf 97926090784102505085681668) (lf 1117004865827897420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726957799) (lf 6125012668180596998164) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433745) (lf 918820094950866972) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 837768494254080052) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478226456714) (lf 7305577260705321746440) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856897071) (lf 7010510428015306260502) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256777031044682629126) (lf 102263910105146) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638307680295) (lf 9150566945342316298294) (lf 34638307680295) (lf 34638307680295)) (node (lf 972894631594852500) (lf 8560036922513145774088) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16510730462) (lf 792723697592205344) (lf 16510730462) (lf 16510730462))) (node (node (lf 6375596059) (lf 1117012563684425818) (lf 6375596059) (lf 6375596059)) (node (lf 1532061) (lf 8486457142587358347328) (lf 1532061) (lf 1532061)) (node (lf 12913148743045081579550) (lf 6493929530858903093260) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408169) (lf 7231952430489609371686) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1105927) (lf 3457381) (lf 8560262135479863541828) (lf 1105927)) (node (lf 10920940896786848202788) (lf 7896044227642150830124) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 47833655337027) (lf 8634103164865969160278) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076843046387410583718) (lf 972858889278324756) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731785) (lf 864785695515344940) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 98963563282484) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 8559964864919107715080) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662138928) (lf 8560145016600784257046) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14564139159) (lf 105562444988480) (lf 14564139159) (lf 14564139159)) (node (lf 135802505322663) (lf 954865381221662778) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 7010591485112017682440) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 1044936275599491104) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 8412490002516081475612) (lf 2885984291) (lf 2885984291)) (node (lf 106115691372719) (lf 9150611986836148224064) (lf 106115691372719) (lf 106115691372719)) (node (lf 1818840) (lf 828739301008474124) (lf 1818840) (lf 1818840)) (node (lf 3375413) (lf 8560181054193896308774) (lf 3375413) (lf 3375413)))) (node (node (node (lf 352267) (lf 3457393) (lf 352267) (lf 352267)) (node (lf 129205167022243) (lf 94565516771372) (lf 129205167022243) (lf 129205167022243)) (node (lf 40136939708425) (lf 9150621013826612281444) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 8560081965106489327636) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 1116987273641295883) (lf 14161191059) (lf 14161191059)) (node (lf 105564995960976) (lf 9150611980239078457396) (lf 105564995960976) (lf 105564995960976)) (node (lf 1679505) (lf 747672307484590088) (lf 1679505) (lf 1679505)) (node (lf 8121147495) (lf 6272631660065350516762) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 116553870278663) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 66524816023605) (lf 9150539925943575281722) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426865737) (lf 8191237149027105013768) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 7010528450110397169700) (lf 3260687) (lf 3260687))) (node (node (lf 3557138469) (lf 9150422815860589019164) (lf 3557138469) (lf 3557138469)) (node (lf 4362592305) (lf 116555749425224) (lf 4362592305) (lf 4362592305)) (node (lf 15772442819) (lf 8191102043237306908684) (lf 15772442819) (lf 15772442819)) (node (lf 3309887) (lf 7969876238833885413418) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p35680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb2441c88b0dd9215e44486ec8eaf220c37645ef90ae17ba00ac75700291d563aa80148ea71d4c00a474f8e9e00528d6c39d037a0afc1eb511781ee018c88b51a78366469a8c2c4eb2309453e036914ea197021c86550c7810e431a864c087219142fe04390bea11701bc84544bb811212ea054c0830151029604180a4845b01b411644bd811212f2260c089098108d60368234846301b4118422f80da08ba119c06d04650a2604382888503021c1404283810e0a0a142c087050942160439084850f021c143447380de11ca0a9c06b02a5028e04180a28143020c05040a78106029a83ec08520f9063e042818e831b02140c64193810a064a23ac06f08e911de037847688e301bc23850ad884642b284cc04d213146ae0769122a3530b6c8a251a780fa03d40cc817aa34b17fc01a51a3853646863f287d791021f5a8acc1bd22b2454c0e9519f8092039484b5159837a01941a09158a33b186c22a447980de11e23ffc8510ffd207e400881e8f2f227c3cb519b80f603741498041012d04f6079813ca33300c422c5197810a0724898508783ce08523e3c7c704e51dfe043908680ef012403b40b78efe02da8cac15b06d945a60329168a327009400e8076a32303bc27580d4a26303bc88cc4ed01a91e3e898809a8efb018405b80610efa223c3c79118a31f0ff40e9518d80fe44ea8c5c3410eb146264038762a30f1e64404518580da192423b5183898a14028c0c635110a219a8b8c41922e145fe077917aa2fb202440cc8a1103145ee04382c901a912fe04484be90171eb40eb47dd816e1f7409f4779816e1de43be889f111e1d8c4058075000e119a261c089098545e603682cb01a945de0de807d01ee0d0489d51758072026a3c1c783016d45ce0a48366a2e31a74253516f8ef202da442c8a3110a1bb28b6c061007a122c03a47fd90ee1ff28b5c28b05ed45a607b81bb00fe0e741a0817b22b2446c3cd5113802a02dc88987528f9b21443e64811900220428b3c40d05fd45968749146a26344c405b516380a60a9c8b0c1e904211dee3bd80b6a22b0e7405b911502f5457e0f3879ca2bb015c0f38210a2b71d9c3b8515981ee04f2136c39d04d943e603690f8a2af01fc13647e191461f823f8c8a30fe1455603080df036a074c09e9153a2361ec28a8c7cd10a21dd28a7c2cb045945363f287c191021f023afc75f106143e616590f8a2730c1c0ff91389083228c4204895912e22523c0c781016d20ae451882aa2970c1c18f5149860e0e8a8a3c30706391e1e3c388a10ec9451627780d4a25f0394897514382f244fa8a0c331042144fe18391388f8f02dc88987c68f8b227c3e247b9911e1ee289ec7b10ecf223c3b3513b80c602dc3ee8142a2730c7486e83a28fdf22943f747e18fc20c723b7c8a10edd43fe37690ff10b144de45087c6a26b06cc0cd9133816e0264898c779113e1db2897c08300920282896c77d016d44ae05b84690efa44a6447880aa24f10642a8846ea24b018c3ac5123809a425a890c0630279447e04484e901a944763ee80b68eb31d6405b511b911e1e3a3eec78f111e1df23acc7590efd1d6e3ad87dc8f17227c3c550fd816e43f43b1479d85ae01b41a6822c8f2321dc3ce47598eb21e4409e5119845a0cdc09e5117837604f23ccc8a10f31201e44f8806a22b1e64889c8a10ef544463ce88771039443e0e9910d816e43f43d64191810a0642885c0bd05ed1d4605b87790ea244263d681d4a20f1e4443b87baa20b1e2c44f8762a2071ebc880c8a10f0d43fe45288828437021c10d50ab811242aa3dec75b0f7921ae451886a84370b4c14242138426007410d4195810a04040ca50fd913e1de287dc06d05ae43e60f3822c90ff01b416b81e7045d1d763ae887ea1ef007c0198210a1eb013c84750f3810a0652878c71d071205341888366a1bb43743f7489b83e207cc37d475f8ebe226a877c14d06d143b60bc81a0a1d70c7c874c89321cf228c3f050e58e0a11942a950e3a15e00d2870c2ef15351fae45287eaa1bf04bc29e50dd914a1f7a86dc5070a59221e44386ec905b225c416483f907e22943d150d98e161d023b0c761107e168a86bc5a50746435642388550fed434e452883ea1a316943768843112e221a41ac8a51069433e3d287e3912e1f8a866c5090b49432e0fb82d5050543261698280a18f0b4414150c58af2430e282852aa183006c01884529c4b3894149901aa17f07a41528280a17b15942af810a8ae7108c2b950bb811213c421184c28ff7227c3fd50b980de11cc38c8470a16f203485ac8770f2142ce239863b8c76191437d50b1818e033401a50af83d607b437d50ad80de13c423850ab89e6130a854caa7077a2e6a853c4fb01a9429607f8524a1471bbc37a856e8e671c34399484b913e212a850ca73213f0ef45ad509d8e161cc284dc6990d261c34398509980d203ac03b509780d201da84ac70b0e261a3a2b9c08909e212ea2b6c5730de215b2846c089083a4232849c4eb212301bc20d8472a11f01a40768076a11b134427484baa11713ac2385089841e082c01a508785aa0a12842c1ef0501420e25086a290b7228c42d50818df21bc40e281c706cd41fe25085a8a0fb04240c7507b8dea1bc432f865905b208b283cc5170a3200d283bc30b07a20e8283ac5090b4541ce110837704bd) (ReplayFast.packedGroup 6 0x3f22964c0dd01c6324a963c1c7076a0632962c4f908ed4b0e2758500a5830b2414f92bf83d20a0295ec39f110926364c68d5d048a3eea95dce1d007e3a124c6c259047e095c69f49818bca18424bec98112fa10e44c64981887610d44c052b98e964ade3a68c8aa56b1d3463d52b397b64ac63a48bd8a043408423352af89f21cfa94bc70f252d4ab62cf84a2a557195411a52978b1a4a5a954c69d09494a9e3c88773013105ee0dd80f702f54a9616683f6a36301148d852a3810e0b4c06a52a18d6242ea94fd08d1b591e1e24485290f0e01d294ec0f301ee36623c3c787023d4a6e1578210a533041c87952978b9e15ba3eec0630fb94a5602d8034a52717ec948c71b0df54a3e15a81df051a09ba946c0d301824a2e8c9822ea51307140808152a50f1564942c4f708ed49be278926ea23b06d488e8140a507071c1da82d307ed4a061da90c886030b2c17d42f9860202fc17c527f8bc6183293ec5990bbd49ee28d85b4a4f303ec0c652778dea187293ac5150a7542fe16a90bea4e7164c9335271872a1cc2937c42308e5116e305885510d91146228801f08b549b607480a4a4d7107422952698fd20c72933c5150a7949962589214a4c720ac42d860b0dce14aa930c5150a81497e37a861f0c3a016c20f8452a4bb144c29e5259861a0cd292ac4490c45494e86e914a93931c740a68366938f20b43f949b78be61aba4d5c4b10b6526760c285b492db17dc01a49138bee17d401a48f18a2a16ca1d2c9c7074a21243fc88450fae01f403d807f122623c414c82ed24aa25b2489c07d00fe0ef41e39252918f0b6c36a43a5935626dc4e39259133a172c03e807b13921d0c3a6896d074a0f041e287f71226231c3d4925b8232069292cc9c71392172c28a85b50b66271c3a1873f038e0b6c27a86d50d4e1bec1d98107031a0f143a6896c935701f404092470b4e16a44ce85bd0a0614244d587150b1215ac849853a84f709ec358494f85a642fa1d2c07d00fe0f3c1d283dd129d495e4118844a4ab0ee41e09253929e244c928c307074d493e0f48282a49b020403f924a93931c2c3a489c8a4971794352524989ea1b52923c5070b51491618c924380360842920c41b08e148fe0e991d7012d48f602a80a287b70e741ed523b8662015c10b523980c6154444090b7028548de3c5876ca46b067c04b523385720ff41eb52318bf21aba917c2b907fa1e043ff83d68f1f037426380430f1d48b601e847f08d240868c48074a02f406c8108489202d406e23f8483203548ae1669229881a47ea913c04901454896167922389de1b52910c0850ba6172c06a8023031d487e28d85b2a43b0714080818ca43716b483e5219809e425a90bc1c10682448290ac51b0b8e16ca909c41b0aca471a908c18d032204242d940058ede44dc002520f85f648360698500a34b18048d246518c96194437d520b8e2e1cfa904c427084a1bea88ac07f057e44523e3c07f057e0e743e35207a3660e82902c84f0b89480e2758472a403217442185a2a3ff065c18d811ca3fb0b3c3a051fb81de0bfa8fcc4f708f147de03581cb01a947d638a85cf0e8547ce03a915ba2b602628f8c6cd0e7d44263c59108a3df006484b51ed8be618721a7c1cb059a10341a783f6a3d7012c84b51e9859e0bea8f3c2c1225947960e783f6a3c70b340e79130a3c3073c85351df8bf21ad28eec41508cd476e07c8152a353072c03591a8a3b3075404c91d78ede1eba8eac89f08ad474e1b083590df5429e16d90a6a39713dc8e551d18be61ad28e7c7890ee147360cd81d4a397159423b51c9883615648e3c4f708e1471618383a091470a3c45151c3864e085a8e0c13f220e08928dfc13f216a00528dec41b08a546ee0198454a37342bc10a51b7a27e04728dac551028546ce3fc86eca36314a408f51af89ee42428bad17507ed46461cc83f6a2ef1d5c3ef517585b61cfa8b8c7150e7d45be27c80d4a2a308440f686b4a28303a405051358c36115a002c097000a09ba893c0e909ae0292859c41b08ad22963e6826e9143025c45087729147025c8a8826e91431ecc0ea489f8842107c37d48978e2a173c39f488f8fd61f7a1b5c507086a14aa1b1c3630de60daa3bec06d0ef91e3e03d878e911b036c89a488b80de42ca136c07f04d922260409170910f0b0c8bb488189be449a09ec1b5027901de034807690f701bc8c8487980f645d243bc057228101d6030807482f701f40bd409b80f6026a137c07f04dd05f603e817c82ff01f40bf446b80ce11aa234c06708d1025e03d8096894b0204252446780ce119a237c06708dd11b6033846c844b0194112414380c6050a09fc063027d0506031814089470204251409980f6026204ec07b013909ce03f8272894f0204253427180fe09c242ec897110d20de44b883690ab225c42e47d391461f4a3aac88f0ea920ee447883a8f13223c3c445ef913e17ba40bc89f22dd1d3e44f874e9007227c40b47f990061fe23f4c8030fd11f6e40187da8f87200c3e147ab90061eaa423c855108d20c642a8830904b215441247a990aa1ea2437c88110dd208e4408822902b220440a485f9102217a3abc8a50ead21a6452886890cb22944324801900221ea429c80110a521464288878909f21dc427483d90ee20f23d9c8770f651d4e4508752900b228440246ed911a)) (q (ReplayFast.packedGroup 6 0x4dd620a847b08cd14fe00f8027005a00cc83c853ea16342c4239537389f211ca9b8c5f90d6d4dbe32492d8a6db3d5c1208f4ca6d713549b4c41d0975443e0db83fb221d4d9e38b8740a6cb0aec06e912ca60f03fc28a9306a6c716b48795361913608b29afc3bf01414d762cf817ea6b706ec07b8142a6b310ac37d5357817602e420e805900694d562d785729b970af4112480180b21152360c1c102850bc6033863301021a740f28dcb04de1f3c89b88010ef60bc43604dcb85d60ba46e586c0a6a7113c02b8622a6a306a493c4b4597c21b1c5f24b3989ea1a9c21584bc965b1624975496f82e6125c2db493390de2112371c8690fbd1b8637f87010e061b9437e86e30dc21d243a5893310e621c43fc884712de2ce45e789af1362319499e83e30b7a172c2ea85d30e82316c36986c70b46035463484a109fe30ba4b7d1f50b9e0f3c4b78b2d267a0f7459e8b0b24f605cc1d14b2da3ea0f3c2e78bd9163e49ec1f6817307462d624b7d1f5112e0f3c4b78be1163e1b1c1f68be516b20e841d1826702f229c41e58a0c92df47d444b83cf0b9e4cf41ee8b4516161b1c1d083a31692099c0bc8a5b079627ca499c93316722f3c63283e30e821ae43638c690d420f0c548826707722e1a499d1f5112e173c35c82db26a225bc99e83e7168a24cc49886d10d8e03545a4869f094213fc596496fa6a247d444b82db0d7225bc5f08973163e1b4436383f501aa2f9434f84a109fe2ed29a8c8970d7247d49a983e317c22f64363921526a22f929a9c8970d722d1459e86c7242a2d249a8c4970d3d18163ef87e90eae22743028728a69f01ac034816aa69b01b4117802b01a94346185817921a14d2e389873ea693144c9a3c71d0df54d1638886930e594d0e21c93418bca182a99fc6e30dca4c0299ec71707c61d0a99dc43924c542fe2f991d1217e1aba99cc4b109b14cde2649335904a2182935c61f0c3a016c93553339046133a22dc5e508b61a7a998c5e510b221a434f532f8d7617ac34f519980364662996c59524cd4cae02a80a8a65334c47df847f1f814c9e38586930e5d4c961e18ea0a6373eb47e1869d1f954c661bd82211f914c3e3448988a5cf1794934c60d1e3749a44314f038b2e1cc2750cea126324b9a4a5d13912953a8645892e526363c0c4588ef1261e24041e288d7018a021c015808502f24c944e882671e363a8419e822d1e154c9648080890032021c015808523a2271435a85f91312272c34783c10cd6248410c82051e114c8e1008612a6431c34397531f8832444a98ec02b04594c6e7818937263322c4972530b8b264272972c70b22a316643984f039e061d244994f0391624c2c98c83c525ca44e41e0931d0e924c6c04480830032021c04289bd123227340bc837522a237241488f02a6371d24043808526354c763a48087010a099c98dc91906ea3c6c0bc89bca6334c2c1e292e511623bc498693190e92021c0429309137a27340bc826706f63c6a98cc749018a02240418087005602144c789bd012a05e46e3931904ce08d48ef89cca613022404391d1010600b400c9308a63337246db833d1b894c5e4418e9f906214aa72bc8311105390e72b8e4303363692458c3951d3e22c41e1930b8e9223e2984c45709b14be630692e990be1f92722c305063d22c61ca8e9f116239127b9c095094237b26edc58924b9372e4288780937308146e1492f9ca2066c6ce490f8932127488948b78106021c701819d1cf122c677883c5018a00ac116828b017200641e08409081e084448788b71162425c7b9490f8516006401583c10422103c2048ef1072a3a7c1e28089010e4ba44878ddb1b9626e41ce91d112224be2487c28b003200ac1e08211081e1024062822d2612058489c892f1ee6243a974c28b003200ac108817925d24be2488c1ff04022442974c1ff25d139561008e418bca18324dccddb04ce0224042930b1371376e0438e411bb6066c0ce8e549bb7390404180871b4206646ed4f7f89421a7a7b9c08703fe4be47b6839d1ee6347c1208f8a9edb3dfc75983411ed94c5633e860ca62712842d151398112021489c4e9f92b23bc474f83c511ae4c460bc930f937e4c3604480852617172c2db530980520064983c38f02714c162f282672607128435253018a5a4bfe18f92fd8fd220ca97cc083010e02146e18eff051e3c0289cc5150b713a7e74f92f906de0e3c89c89209d3f4be449b80c50056021497e822d1d3e07fc1c78920a5fb0a2c00c802b25f70e3c1084e9f9dfa0d0474f52f98786240297bc3c112414bd62de87428c7318e437d52f384ce0e9c35092f190de1fd2977c85f0c153bb6100927e9c83020c04380851b8e3bb40cf8e40a5cb1d244684de1818a02e417d4dcb810602146f08dca9de300a40618ef10b1e054a72cc5eb10b937869728e59033a3782976c7f10fd93bc6061802925d6054a6e5cdcb1de14bae2e785dea5d31d2448c52e792b239163a489549b9739140cf8dcaa5cb06640cd8da69bcf06746f352e38e1e1644398516d85a207bc1175105a2da441489052e185964b6296fc055014946be0a685130a7615bc8d78570a5bb07d40fb86faa5b701fc15a8780a5b3079c11752d7a4da0f2c05152d580ca07743a752d389c21064319846ea5a303dc3ee52cfa4f6130a966c08109be205a965c25b131a) (q (ReplayFast.packedGroup 6 0xcbc443845325ae04bc71588b31cd6414a459c06b00de3b940368fdf0682249c12088b30476408c04a8fa50556236a443c06f00da3f7c11d88871f4939ae20488df072d3986037806d1fbe090481180cb017639361c482fe9b031c748d74cdb866212244c580cb00de336c6c08d8f91d2405a6c0c06f00da09047e94cdb99760cc401289a91aba336a176c9d505da25da6aec2df04824e5a687c4490d31336e037806d1a1e103c66d4d0f80de01b49c48cdb9f6a24ae11d8f8e8663262c035806902de033405d83310a0123d61de818c9153362423d8d808cc311ec6ab43319976262c2ef86610661223605d801727710cc6198888d00d2349c0368d3b019623a411b8d5a911b0cc4065806f00d2223469188a91aae23a620791fa915301b40378069046e34da446c06908f612046c080691a424efc034806d1a6a032c05d839505fe08dc6aa4331819a0324036806b00d2009c0118017004a0cc443b82af09b20a941de83cb26a204e429d86f10dea1be4289851509861ac439e86c711ea22341b6847b1a6a24ac66a488d80da01ac034888c8cc332ec4438660911b336c69d8d0f194e33dc6a688e91ae5221e1978023002e009443b923b0796112409c46619976262c26284d109ae198445480cb0176223417f888691eb01bc036806b00d2335c69b8d0b194633cc6a48d6f11d3066c8b4488780de01a4443488d9316177c26284d109ae198406580c9017623a41df9221111923a626b8cbb0192262c9a88661098a134444648df8e161cb2446c06d00d24b2402f88e911be34ec6878d8d194e349c67b82b70102137444648e980de01b40348d37046e348a46fc06d00d601a42408cdf1a7e344c6c78cf90a960adc0da808109ba4b42454c3b911be22a401283c310ed237e0378069081e221e6ae8d570902356a330c4d709a2131465d898b019201bc036806b00d200944d48661077222a4204840f26a2354c6ab8d2f1ab6340c6678d59193633ac2a584dd01b6221a454c3f90786237c03492c9019601bc035805f004a0a0445488e911ea39346918ccb19fa34940da8d6909ba4432726c06d00d601a4020809b0ee61ecc11b8cff199a35a60da81d691eb01b403482b7056a34b2474c06900da325411b8c9691bf032c034802505160a044b18c95051a3262330c025197626a426b84d11316032c037806b00d2008c00b91fb065e23d41df83bd027211246b488df0cc223a473082931a46332c2a58d269ad301bc036806b00d2017c6ab8d2f1ab6340c6678d59193606d42a5808109ba036c9da8d53075a0eac6758d41057a4b4247accbb1316177c19780cb23f600944d484d700d2008c00b85cf1c9a112409c83cb0502237c6b4806911d2258c73048df91ea1d3446f4e6180de01ac0348ca71946152c6474e4d99760cbc06591fb004a26a4013801708ae1a6472690950196032401282b105120e341fb8e1b0d25393609783cc92c70a3c1498d1891d326bc4b182ed11d1386e36387408cc319849c9868e9ad3326c68d899b852235024c5ccbb00d2386c2ee81651ad125f64be898b086e266a70dccbb1c3611fc03785dd1c99386e65d85dd1c3605947ae4e1b80de386c726c1652075386e2ca8e1a9c774134915901c9c37386c0b290329c37037c036806b00be009c00b8453098a134426b8165239e3cb47e38edb207e386c07b81bb22cd330e9c68892997701a40378cbb27963a4265dccc3090a120c65d8e9b0bba3a7265dccc308fe120c65d806d00d6017c74c8e751c763a2c73093d109a23a5472693af0b6614cc89a823b1cd54f460138017279f16542294e9581ee06d406f84c509a2135c74a8db122cf137410fc19b043d32ee03493ca996f01a40368cb5019602ec16182b71976459c65b53cd8e521d5c4484cc380d2330c9e5c06b279317740b553c78e26198a9e2c80d225242d4896800b027d4f0e2f8861e911b010444653c18dea1bbc2b8538fa71e34fa9dfc6990d2e17c431153bd80fa22324d4c61b2475198638c89a88cbb1984377865ca777120c81e5135804e005c89a53b9835a02828e7c0c90046005c0d49351077604e210fc07b007202643b8876d2236205c10f91209deb067c8e74dcf9b9e3bd40ce8de49b9f067c0cc8dcea76f13540d746e58dd61b942a953b586820b0c88e53b38832128a9d8c6330d854ebe0648023031e0efc87953ad8a0e14ac41490d30fde16940cc91a703a60f4c1d053aba75232cc646819b19614ea69d48c93033a338a9d4c19f033232429d3c2050c25473e04c91cf023d4e96385872ea747178c30553a18a0a43921c5c71107161cba9cfc36f21394e761ca909c9257152c495539b8e220e3439853998a963ac2916c41524594e5e037806d00d234dc9cacf75049a3ed29c9c70f13514e468bb831ca0e308dc11d8d5a9e373c6c93f506d860a080c2f1927f1fd31c1c87f49a980de01ac2898570925726a4110892a9aeb01ac0348cdd068235d27eed06d1fce3f743148fe8a0db41c4835862b20d941c6316863320e14e3e11b8d5ca71b20ac298538b99fe090c6815389819602ec17f53878492096c7a253859cfe32dc1248e6ea7074bf48a55381848208ec7c4537f80da01ac1868368a6fb17c432f4f9980de01a46b1823b1f314dee10b83c704294de6036806b07c60d8a919c1b724654dde14483bd0505) (ReplayFast.packedGroup 6 0x1f2606580bb002e009465c477580de01ac75680f300da3d2c88d921724563d82217c06f1bca01ac75680f300da3d2c01d80cb019202ec01181971b9e06341cc87751ec207041618341242e1e4c11d87ff1e820f5c1fc82f705160a7c2178f4e8eeb008c064818d0732032c05d806f081a4b1c7a7916b085f01b40378f4b03ca0af406c807b00be009c00b91570f921f343aa8775047621e41248f41098a10bc7b3919d1ec532ee17680cd00de01b41208f4a99734bec17b4cb7819603241d683f69967087c0868e8a919b032405d8023002e06ac47a80a0819b03340da806b00de06e4771821f00d204349e440cd85da087c08680bb00de005c65c80cd19664b5c26b934f196e02844668599055a0abc34493bf1aba408a65bc0cb017601bc00b802507960f2417d821119a10336176821f01be00ec3d7876f019a02ec65b8cbb23060262668cd5d12564e5a65fc017004a0cb41084cbd819602ec20782f6997701bc065806d1c2e37ec12088e91c1d32de06580c9017601bc0368023032e067c6e78dfb031a09041dc83bd196d32e6176821f01be032c06480bb00de008c0ea81d7032e067c1fc8cb31b9e06341de83ad1c3e0ff465bc2f71c1d32ce05d8197002e02840cc80c900de01b401182af077a0634782823b1e2527560cf89d4995f02ec00b82a70141327603f81e50ea5275606d8098932b1e243cd48fd833e4762176c21f021a0bb49a7859900de01a46c4868b00de01a46c4868913a90bb610f806900d60434176816a892700fc06d8ef485db1994034806f1ac6032c2bb872b0926205444c8e6113aa0bb41c491fb12ee0bbc6ab42ed80d201bc395806b19ae01b469b8935068235bc9158d570196032420483f705da0ef447e488d8c3a0cc637a8540843f265465d821f066201a40b28cb28663087c4ca80691a09087e7198995043e32ec198806f00d206e46578cb91ac635842718cb7197a327444681ad078e393a65ec777019a02ec034805f004601ec06d80430f060b0c15e85011abe350c2628099032e066c9638cec996f01a40378d6300d633442a884e31cd532be4ca8cbb00de01a46578165197d32be1988cbb043e26540358069197a32dc0b28cae997b01a423e8cbc996f154427181b900d2398c7398e37065a01a402f8017004a1cac0b28c8d196e084403d80db078602dc1cb90b5066e0502739c32d002e009494d4e639cc61cac9df4e6380d238de0b28cc4997b059465e4e33932a32ec03680691a62059465a4995997601bc03689951c663f040b28e729c67265465d806f1c663a0471b8e4f06663e62727c023002e165409c4e37802e00941e583c904223e62719c0cb00de059471b840f1c6538de8fd8e33848239f2660c293013526be3138696934f17c430e499588fe0cc410f8cbb134e15442c785991329269e0358ed702ca38da10fccbb004e005c10f93ce932b26cc3a489ae843f265465d8165043d221e03580690372070c664421f898a0cc44d384e3132a16f406580c9017601b402f8e33038615444438cc1090a39dc26884d71d2e36cc731808101b2087c12093b51c9e39fc74483ad081e0bf41e59210998315440e184e300da01a402f8cb5198a13443168cc111023996902880c910f0cc44d389951c6615442718069110e3a3c26b8c8d1966036c74348879976221c4ca4e358482368a443c72b110e1a6430d8e3500da09041268e649c6b01b4737823b1cd138ce065806b1c6623a471a4e3380d601a4657806d048238ca748c0cb0176103c15682f69d1f01ec0408c8d09aa3302743c069196e01ac65781c300be39ac3c14e3984ce41da4d3c99519760cc40b2806f004e005c72e89a7279d35961df818e934f01a40378cbf00d638e406f81c300da39cc2de80c900be131426884d71d1e36ac04084df0072087c72489a72422065c8ec49a780d201bc65f80df00d638e40368e73019602ec02f839907720ef41d682fd1d0e39f41a0922e843f037c10f4995866201bc0358027002e3a4422984c509a2135c4ca8e811db240dc70b81c309be269a661c8330fd20c8a4d3c06900de358c06c806d1f8201ac76c805f1eb2473c10f8f28932b009c00b8e9108a613440348cbb066216f40358995197233446b28551239e163c67685b70b3e269a4cac3311d2232ec035848519863b742a88994998712147488cbb066201b40359135132a154475e823b1d6d265621685770b1e16644ca89b319863982748ccbb0a723a2e035806902d139d63ca8e6b90a61712730c6e10e511d7e3af852a843f03dc10f4d798902121c6bc4cbb924e0cc24d4c9a920aa123482b49a98912122c833498b88fe1214241905e924f16f42ef433193160cc4035806902de221e06588e88663262c1988887090611fc03689271faa090480d492793160cc44438483090a01b44938fe3048240a2493ccbb13160cc4443848300da0094493900d1f6e26a411d8f92924f32ec4c58331110e120c0368025124e3f144d4824d1eed363e102832319b74ba4309492784820cc2459c0cd01761402443c98b066201bc03688871fb622cc124906691670cc44c5806f110e01b47ed9039019622cc1208d8e91b7134c25d48b3931601bc4438cbb066201b47ed9039004a26a411d8fa2910f262c035806902de0cc424684891976262c05d806f004e005c66d90571cc2)))) (q (q (ReplayFast.packedGroup 6 0x276c10189de819b07fc10089e881970b2c117405f80fa03dc0dd9112802f005c6a14025833e0bb200bc0251966033410f80170bba01b4035805f019606e47618cbb04823b42065c06b00da032a02fc06b00da017c065cea919760904755405f88fe01b4035805f01963b0465d82411d95032e035806d19a236ec65d82411b7d017e06f803b00d601b40cf88fd114213141458cbd197e017c120824d1d61017e23f806b27a23b2a00bc5dd00d601a401280cd043e332466e8887002e0ebc02f8c8e802f138c03580690176005c66892d7119a335426284d3198e105466c80f50332167c251911102f9017e0358069004a033465985dd19ba221c2718cc9043e00fc06d819f00d201ac0368ccd00be32ec66782b70ef61dbc176809719960a2c65f40278a0e14aa012c21f019a350c013817b004a117c21693d1098a32ec01f807b0aee03cc036806900be032c67f8d2f1a7206d40cf80db13aa137420c8ef50ee21db43b9878922361d543cb8803102e1ecc08e87c90612128c15a93ac8197022c034805f0446340c68692c9056e137420c81e30386032a0f1c05f044600fc045807b01e601a4011875903c60d043b78c9d1a0e02646808197258e4ea2111c03f00f603cc0da80db0446275222fc0f300da01a46688ca51926325c04084dd1976326c15b88c10aa21774654417b9a8605ec01242238ee21dbc88d81e3027e02d422f82228b3b16bc0c744a5807e036c47e417b89a24f42012c0271a86087c0668cbb004a0ebc0bd80f30bba129420a8045116606d403484c509a6167405784e311fa32a22cec06d00d2017c2ce8d2f0446326a2cec1b501e601b403480e311fa325c6488ca8894b06d403680691a6a35546bf82b701c6154427187dc82f703cc05d806d00d2005c67f8d03056e177468881c309c615443ee92c909a64b5a065c5dd1a2100960668d43004e0ebc65d821f01e601b4034805f004a05ec26e8419019634d46848d551ada0adc0da80e32315032e079806d00d2017c02280cb19fe340c68382b70382485c1a087590f1a4b248808753193a077468084a519f9032e02280f300da01a402f81b50196354c697921706820b0c3c6875922021d4c64e80db03ba350464d8d1b094b458c8ff8cae819706d4079806d00d2017c07184a51a660ff415c80ca894b038c0da80f300be0adc3ac88c10aa217746ba417b80da01a402f8d0d1a7235646b881b501c60adc1fe80cb8b3a075a012c0cd004e0ebc65d821f01e6032c036806900be00942528d0d1a7235ec6ac81b5082a011407182b703c61e643b78753193a07746a58d25117e4a041408cf5073206640bd48bf85160a9c91a8ca4894b32cc0668d43004e0ebc65d821f01e6032c06480bb00d2017c00b84dd0832102445f88cd25ae13144be804513660fdc19b8e73094a1e3409e911719c51296036806900be20643a984a50d3632dc67881e503be345a678c06d00d234b40ee8d18996f032c01282a9050526ce05d8017077a4d7a4bec0f300da01a402f8d351a12355467881b501c60adc0cc89b2917f0ebc079806d00d217742ca88bf1a6a35546bf82b70aa23424460c1b501c61f7245fc4d9081203240118017004a25f445f93af075a32dc2d9818d070a1bd41e582110c4522fe0868069275206bc4608435117d32460e1855101c60adc3ee43af80fa01ec03f80cb019201a401180251ac2324464c83af05020f2c0c64d6180fa020405d8069002e233496b84d319e9078e3c681e30ef526ce0ea859d8f621eb488d881703c7118409f41e181b648fa090d0b708dd009e65980cd08fe009c0908cd103c23a447a941e180da33441208f488243009c066848508fe087c079806d03c23d347a48dd902423cf465d824d1e89078665980cb11d2009c066821f03c2090424280f31bba3d5c11d81211e7d078601380cd08fe09047a94027819a121423f821f1a8632cc0f08241036a037c01d80f30196009c00b85dd0b2a16740f18453098a23f44d987c9242e38849158e129367037c06580bb22361ec40eb823b07f20bfc70a91351bd5078e0da80f303c6446c3d881d503ae067c1fc91fb1c1916760da80df019602ec00b8cd103c6446c3d881d503ae08ec0cb83f901420bfc1578f8c83c71f2490b8e3a83c306d406f80cd090a11fc10f803b1a8603cc03685dd0b2a163c2cc81e103c61f246688fd683c7037c05d806d002e446c3d881d5032e028c05084d71fb20abc9df41e19a8617740da821f01e6033403681e11bf23f5c0cf91090f9107866a185dd036a15dc10f80f3019a01b402f8027002e114c26284d11ac2374c89a88fd1bfa37fc6f484dd083215443e489b30f1a1e5473088190ea6204444984a303c60784440859d0dfe22126e9c0f31c023f9c4ea92370f91358603d80811bf9048606c803b004e005c012861b0242115410a8789098a0a2c3b888788ebf141c3af4d5f8a4a1bea6aec19f0332374a6a1c21f021a4d3a682c6f10df20db2111c03f00f603cc0da89d501b61dc43b6911b0eaa205c111912099a302ec00b84d725ad32ee06580bb197347ec1e182fa8f93070c2a8813e8eeb1344846842fa4ce114a090c017004a44d430d82170a4e0c6c09042ed8526025a066c2ed043e01bc0668f5919763d54748806f00da3d2c01d8de501b210bc3ba8771012e0a2c3e4823b1e81) (ReplayFast.packedGroup 6 0x18243945391860a0dd49c85415a5fa14baa09d3e10fbd220e38483051105504621d843917e5503e9ea84cea81b15dc4188026a4d3165c46f47318e16237c398866506de49a292bd25709911d863b088589caf395c297540b816e213c2df54098eae21647205177860a45da40dc75509c2206c25154078b2e14f2a02c5e50d41500e10293a705361f6c4315401a23a4ba472053ff840a4b9a9fec2d521b118de2f587070d76088431b516f92661a7a037c06f22dd4fee0198524a7f3128426453f7840a46729fad20908f14fce76c8612a47710ec91d53f185d61b7a980c3050a0e4c029e4c03327914fbe30e805b04214fb63828505262d4fae23290669a7317c469c53e98d7216f489a53e78e261d029f2c0171305147628e86faa7c7440440453e1a1a61692910c30503fe48829efc1e70cbd4f7627984bca7b710d486253d98d721cfa310c5f10c414f5e1c489c8a7ab208c41753d38a0e41fa9e8c01d0066114a948c5f125212aa61bd83831551027e00f809f089a3d229e7c2eb052d4f2e1c0938d86e64e329e4c02f0a4a4d929dcc4bf276b13cc27a9134a75f17ac35d86a0a75b1c0c3808aaca7531a1c3458adea72f1a1c9cac67516010c5e2898f54862b0c5418b8034a727034c06082faa71b0df45904f499e921362881c11f220607529c4c3dd0e854e1e37c86f107da0d9a9c0c39702d14db620e84bca6cb0c542fb86faa6c70c0c18e535f8d1a4c829aec5770a854d660ff831ca6a3140c29d534f8cbe196c27c8470a63342bc1084c1b88561872260c41d098119fe33f86790d0a306a33fcc810cfe309298ac05101414bfe974927ea5f70df45f352d78bd631fa968c71b259717f437d52ab8fc6215419092ab0c214b2638c86faa55710b40868540a537145493dc05b00ae150274cce9905054906379865ea47f0c3c1db523ba46e4d0291cc439268648de74f8860a46b141c913c50518b9203e428880e9d3317dc74c522186e60c7290dc43b24c5485e06080d305ed482e6d585511b61481e97f8530a053046481b898087e340a4430418983120fc42da92058de21d0a8ffc3050e0e1d5a8e7c22108ca3ed28d7c2211ef525b6312861f089a25b28cec3050639462e9748322a2d71c6c1b4470f8b221c3c3965167871a1cba8b1c67f268544d6385873ea23b0c141b8831ca22b0c141b882050639444641184c8a21b0dbc9d250cb80a602a2863c30506ea0c7285bc5050a59429e2149358a10b06d43ee505f96860dc45ef5055812a1332829c3050641413627a80d4a07f1bc42da488f868a223c722503ba5d20c8281bc86110c61fa441883210dd614ba819c0e9014540a641885309d17439c74550218d720f3c3a2501d83f60c727f1c523031616d27ebc20324fd3e661f687170e853d8e21d90c29ebb1d2c48e483f907e491a7acc4d109d214ec28b851509853d5638a86fa9ea71c343314f4f8182130a7a4c4e909853d0633c867b184d3cb686a83a69df3007c10b4ef586fe0dd458c4eed821a0c7a5f2c74b17c93b9628e80349dc71c4c2f886629db743748e24ed99062218276bc1c50202063a768c1fb0c453b2e44990e710560c7c761c6eb0a593b0634685f11d81269e34689a69d831c3432c4eb786fa0dcc58f4eb18a3e1bea756c7e3108520fe41f925a9d5732940b74ea9a4a243748a34e9d88ca18d274dc85d10da1a9274cc1e90c453a5e21c90c49d2b11c43314e91860e1c142f192069d1f0dc47224e8b86ea3912744c44d1d0f08343114e819486046462b4e7f80c64472661ccc30a6139f60f782d1051139ce38587429cd703ec09c4e638bca282a727c6671e350bc615a82f09c7701c496548a181b62282451c0dd114538de0de91148f8f06f43e34e3380a24502012c0e3004938869c3936c9c3f01ec9b24e178cea4c626c0c0df03a9162e2c58d809c27070c91c43db857e0f6a65ec6f7197922fe04188be9983010466049a9848a4e024c5c98b135138360df935c9bff03bc9614dfd8b1e4baa6fcc0ef05f532ee01f923484db0afc136488989ba2222440c067110107c60f88cba8b3b07242ce49d5807e27526f4c3951e05038607092c8860303ac1804de78cce49fa6f2c2d92555377607492d6827b018c09e487981b221e2466c1c91199374e1ca92e29b97072490d4dbb8d52432a6bfc2d1210935ee0c285b69aeb13a425e4d6180fa01fc9284d5d89f60b5406a4d4b9a9634941208f909a9708dc11d8d589a87081414d4d398d1a1cbc396865b0cb20b5c1a684f70ab249043108d1183ce08b2684c30f06c9341e101931499e3020403f86db0d4533761ee874099b31ae466ac3e326cd33463368eec997f0b2c1194779805e006c10b40038ef2000c0079020997b0edc1de90ca99770d241184cb783ce08c2659c4bb23a132be2f9861e99531be41b44ca5a3b605c264ec0e9014d324e27a82d50d561b52648c1e51b95323e2eb927a95bb015c09c49e99aba379c77c49df8cf619c43428c7e93671a1c3398c2292fb2b745fd8119142d24ae3448687183d23f6628843b187123360849362917f01a407290a69167441c0a0488781ca489a3acc1e904291d4e28a85b488bf072493c43af8bfa00d2184c41b21150bb63209372844707bc863421f8c36016c152821483c74e54120892a82f7482c1fb411d8bfe12bc35740cd819a)) (q (ReplayFast.packedGroup 6 0x55ca784d6981b60fe42c3883b107a1ec43b48d6903ae06dca9c815719da54ee01c8074aa7305bc2048ea2a9e3036c67b8ea7007206d4a7881d6aa6f43d4a995535817a034428055339bb616540b885df02d614f41c481cd2a6304140a9536d89d24db2a93c01b2a4d54be18583a2aa5b07240c6552b80b600d42239512aa5301fc03e8dc6aa4f00c422a5525806600c418c889eaa47013430e8216aa4317c4346861eaa3f07bc168822caa3b0b2c17f551b89e2108c23c53dd883a4f72a8cc4e70d893d6e25885b89e57172c2da4e8385b208ca70cce191eb6067c0cd8e8308be3caaa8bc1191c8954560a6816eaa27016c10c551189e612eaa87c6f90de615baa86c5bf02fa1e64426550b87c21042a84c05b1c0d435686a85a4a8df01c4a2b946ea2af167c786404788321374033808103761e0c3bd881f226e1dbc251915702f2027200ac417008e0052a83c89b046142463249090a98b00ec07a819901be05f4a628074a7eb07c423c93f500660d4c118550583861524a4f550389c64dd2a80c0ed00d2073c88c54ff89ba106423351f381ea06cc0be42858912131c8f941f7850a0a040fb86ae9b0306e46c054fd820216723c3c03b0f0d46d60e191b4a9f703a427484d30146007c25d54f98be61ac2a7bc82b10254bd61e792f49c9f080c72754f58bf209eaa79c0df03a653c689e8074a9df0c1c3ab54ed86160f441a254eb8662188aa74c65528e9009601f802487b706f41ed48bf839e22fa660c0dd198132ee06d8cbaa9cf1c441c69150921f0204487522f836e48ba9e2c063278934e63868d38a9cb06d4a4f54e3809a438aa70c85f2645535e385873f05b639ca5a4c7130da61d0258ed4d7163a1d345a454df8a1205e42d254d7a9be0e54a6b54dfa5ca535aa68c5d329a1537608c914aa9b7016422950cfa1da433c8a554d98b2a14f2a6bcb4b0e922d22a6ac3e707ca0352a69c5950bbd5346277873e9e2b1ac46bf86629b2333dc783823b1e29361e041808909b135f604280890b7115c64c58d7d1b0e36420a8c1510ae2523c2b754cf828a0da2a66c6f10de6042a072c0e50149532e2fa84470c3952e6a5c8bc4a9931d2c4c354c78dee1bbc1b354c58f321d92329c6530df5530e283852ea983145428c90f2a97f17dc104861ea97b0c4c879451d8e3a1472a5dc12f0b2a177c0d788cd0a7952e65d6857917a152de1c18381158552d61be8ae6a9670e0456254b1a8322be2a57c381159552b61338296a89b5134a55c57b0afe2e82a54cf9b1c3a0a447fd54a180ae0842a2ec26729021b8c3504ff38fd222743944f85958a10d45614f838b8e177a758c4470a2e1502708c7191d6137b66f68f91051e3e0a703c089294137be6f78ff31c220a447c942dd85ba03526f7cdef051a0a4c7034def9bde0a3c7c25347a02a4d1a0c1c18328b9529e1648284a68f146c9a354a585920b3c35854a384ce0e82a3cc5f30c3e51e49f7c05b0c39442e067910aa48707a414341eb8dee07ac9f75025838e43ca7f0c02f248536367f08d8d04824092a50c41d0069527e079813ea93b037c0e9547da8fa2952a4dc69d04dd526621484ba9dcb01ac0e581051dca054aa4bc12f292b16542a1500d9ace40341208fc4a9270df4581549185ae08baa47c4f708e5361e23e8d86a44f310c9138c4aa91b06042da54678e36405437d508581e642124d4d4671a3a26a47b8548b95ea52261be8bd0a5f74bec583548787060e04564548587020e0c563548383fe097aa40c1ff228d51fe08286faa8fb2b041338b06a8f71c7475854798be61ad48b0861ea02b0c4480a512780aa449aa39c1cd02dd519ea399466a02b0c4c01a4d77a02a35dc1208fd09b13337c2a88d88a8ef3b4c2a89022a8eb0b641175473849a08dc69854719ad651be80882411f9151b638e851f06261beaa31d463178943be38e90eea8d705341b154698afe2d82a33cfb313523542a32c3190df5000e0338002a8c70df4576498d931a097412c82471a5d518607e80ff0df5517e08486faa8af515c7d982491aa1459e38891668f8f07943e3545d8a4616d2a2dc37d17d1516616782fea8af090c12d8d30a71b2aa49c68ab706ee2b52a2ac7c50f592aa61c08aa884c3088413054538a4212f2a28caf30afa2b7a543ca870afe15ec53c4a87950e15f453b544f8e921d2c5d58bcf0af22f0aa26cb9f0afa2ee2a25ccdb063919e6334867916012f963a48be4a7cb1d249f25449954208145815447883611d2a22c5e50d3d19ae3358c88930f005c4c3544391261ca2a20c5070a0a316aa1fc30527fd29c63a5874914e150f62838505178d50ee3a4874b178550be21d942ea873166439654378b9e49f274ec6bb1d3926762e5899ca56f4adc5f3543587ba47d2a19caa7040a2c22712ce251f3d50262f28205060a5022938c59924e150c687f8de6a85f10e45fa542d8cca166446f5425887650928bbc70922ee4452a15cad528531d345845427978a1d3462b52b5a56a2f6a4adc95b06de005aa12c43917d9310e28385091885508e00b895aa07713fc27e80d4926724cc83f4981840a40ec4c054218dea145c9a743af8bf60eba302c7030c094d462169350a83f110c2a0541d80b61154a0dc03304294f662de93d8a8330df45ed54178d32197a98bc8030ed9181618283750eae4c5c3028891063a) (q (ReplayFast.packedGroup 6 0x34aa04ec0590d6a108430081271161024e06d809d0126131424d409381b60274208836f002e446c29c805907f2049c1c4839505e61154458860303b6024a179c0db006608b46b482f31ab1027604e809713ba278401c84a11a49024e0458def1bda024c24dc0990072258c68d4093a25201ec04985ef146627e451b8267093e126c2be846f1f0117be250849d119629044f889eb0bde1d543818511272134b6204816e800b189c3b780db07f2104423180051a57084c30d83951a960bcc69582411a9a35242408d4e9a5734ac6964d4b9aee3ed47dd84851a5d0bce14782b505e61d244f24463846608bc1a9889a800b1dbc06d8d691ab20a3c15a809d13ba001423184a11a95356677f8eb31eda445a68fc3c30782036c87a82dd2a6e03341fc81d90f621ebc3b78ea71da614e42ef87670772117c4cd805902de102468f446381b601ec77e8f750366118a687c4490a01118e0338463102d000603d80010072205c69184dd1a49266e29c899a80830ee4020899b881e05ba020c041012e0a2c8cd807b1d9e343c4cd8ceb1ab2355c6bf80f708324b546974d0f85220a2c0fd808b1a1e35fc6f784831fdd3b3e7678ccf09063b32790c02d08a93c1e01c80969e0b00e40208d289e0327943a489e29da754dc29c853721bd3a9ea9b853925d60c22752c0f7027d3a8e16e80cd2a6e14e487a8ea302de04bc1ca8a1c9d4704bc70cc749143533de2f98cf69b2354dc29c85df0b9642326bbc0db1b2209246bb8ed322b23c926c8cd5319d645646674d2b8072096c04b828f1f61347e06d8d7f22c234ac6b48d1f1a2e3ddc7ba84832a75347e1208d1f199645646724d699d6a3e2c78091591edd34ae06d919b1a1e354c6758ccf22b234ba687d53b0476078c2418fb6819b54dc29c85df0a6e016416e80db21ea0fe403580f9039a07643d887af22521dbc0ab80cd01121344846841d1c0e4db42e3860123b6405437d8361082233dea529130819b14e42ef81cd01f201ac29b80591a1e10441e280cd059e44c49728cf711a1033620883c3077203bc1e083c5039a484c03584ed1ad215142b3814d1de254948bc8035215e140426284490132033401c8d2a9ad34d9c7554d0f8a72343a695cd2b1a49266e020919b1336025a695cd171a564b4c6914d0f8bbe073497583e31d5533de3a488d699db4b741404ce9838e0ed49084ce78afa1c0434583810e5243a49ac4cb189e64da2325c1b529e507be0f78643045d0b7616e95368b0f166c0c742dd85ba0f742c390f5032e066c16e85390bbe102c29b845f07820f0c204816f242632c46758ced19e6192c6748ce719ee092c6724cf78c36544a673cced19d6226c11f8ce699eb4b748644ce9839e0d842b38eaa9963066c65884831e52095c7904cb18336065c04594f11c310b762c3819b032e43d416e8411077254dc29c85df09da117c67492e319ea192c276816f242632c267ac0ef1a1d33a60cb845f09da14e4077819b061205bc0e68ca529ce32c4687864a996303bc79b8cf3091a343c79c42dd85ba534a2c1c63d0df50b762c3819f0336065c87a85dd05ba376c29e83091b96392465884831c950b760cb83b908be161c87a819b09da103c1e080590a6e0f0c2ee836f002e0fe429382dd1b22111c2c18ce919ea3f8430f8d690be2424a67ac3c1078622c42fb861f22ba42bc85c8cf31e4209047894ce98a4e0fe487a819b0b0e177420783c107860b746c88583033643d430d844709da33d485c82ed0e81253e1a081408b07036c22e864b0c36055c67481b503ae1ec43da883b0eb633dc241854b19d6339467785830526253a67bccf71e4609347834d6981e203e46b448b1877200d41c488b09b2301641b7801708aa00cc0168031083654ac1ca8cf50d32192a16ec53700b2161c87a819b09da103c1dc83c3078217741b7801707f2110c22484ff05ba0e541c482130d323a8401a864b1d463a942468f372172226c6c84ea59e4a3ce412090b911363c5a751c69919d633941278cf88c97192c241848119f1192e67b84851e750b762ee802f005203c407c80fd2a2635a427690b92126422c37d85f90ba2192c327828705b935a606d807b19d2018c0da81d70f621ecc88d813f19ea152c2308f311e460ae405b4cf599e63c141268f2099d3331c75384831d49292e27680ef0a011c962a585808b0f161c38f80db21ea066ca9b85390bbe065c1dc845f09da0fe429387252a761da43d9883d03ae06c40db81b5149633a42c0854519ea3c9c208872701de3ccc687cd0f0a0133d629c816f07c6476a674c19b032e022ca9c8e18949710240ab8ea28e4b161c06d90f5033654dc29c85df032e0ee422f83c1078613b402c83f90a4e33dc39281b703ae1ec43da912910761d6c2c08545149633d4675828f052633a48b08ce499eb1c7c20780ef19da1c9c67c850108861124268908b0d1e33d4679862714af106426e84689497292c52b840f070233b252bc3f919d6253e15c874905e51c9667b8cef08121c94676458781b643d40cd95370a72177c0cb83b908be0f041e183f90a4e35a4a9c8587107620f43d8876903ae06dca9d8cef081633ac4a78a811496539c1b98a56929f0a3c1498ce9129e3392a9cc0db07f233dc01c80750ed21ecc0eb81b71e62102ca78c2571e4535a60cb845f0336022c1fc8d691c32) (ReplayFast.packedGroup 6 0x96c12480c501720064043802b010a21dc4ac83bb0772232491f83bd05ee08447b7834d1f112326023825d10ee25641dd83b9018e031406180210172199402088b7872e0bfca37487791ae23944e8804704ba095412d8249018a00ac464822f045a1c6c43b83c3120252b43ea87e3228e4bda43bc877078e24848a387df21a61fbc9889149079e47d49868743136a26fc2de90cc90ef031405c80870056021417b890104ce3df47f58f1910ee22da479d481234252b2472d4f31a31232646b88c9010602146fd8f1303363d2a464c047090a2622455c19d1bb1011e02391871192258ca7980870cca550447288ab13a227644ac890105d6099c6a048ab803200ac332838b274a0e1c108865d1156238a472c3c322ce54f2464c0c5017232e245ec3c305fd011e8c386652a8a011c6f088bd077a4c9245ec3c712c623243858083010a1994396872f02ca06bc9d588bc91930e5c1de80c501860fdc0158235126e25ec490895913960dc41e88ce4808f258c023475b9b9e1d6a023c047119232541de83bb003200ac108865d11e619dc4724c95818a030c99283f69193461c062802b0cca08b492048ab8e9a23e232ec083010e076664c81d9192a0a3464d41d9851e0a4468d4047a30e53cc044808300f2021c04286652a8e0764aa188ab126e27444bd8d330cba3bc44ac953707a233bc6a28c9f1ae2354c669826904ce09ac06e84dd083206ec07b8047016e444c2508791012205f232ed4f3018a232432e4d33a30e53cc4e8897b126e0314043802b010a19944e582350bd634cc4ac83bb076e248437c86f71afa187c4df81fb223a1f7c8ff850923ea26d2699d53707a218b469955439ce619942ee88deaa6f021c0428d492a6e33ca464cd11278522f646486771179076633295432a8e07644bd554787724c920ecc9370cca0fe40ec895907a2551a0ecc0210186031c05c80c50082021c04283bb076e0ef41cb86f90de607644f05547926e0ddc1fc80210186031c05c80c5008253cc4e880870cca55144e5822119ca3ebc1cb8267078e2402aa2c0b90042030c06380c5008249062f887130cbd32f606280c31d420fda32ec65d010e02141db8cbd248118266ce86091b51550e46f816727495506043808507da48faa9fc53908ad54f64bd874d13b154e61be897aa30f50b468c49cd9102461c706495591f2273413389549a33271433e89d89933326468c82931a813bbe38985f91ddd54de1ce8d6eaa5700cc0188318866311241989254a5971c4c9655513806214842dc952d0b6512a625485c90b6553ce043808923a13a1e2278e86a9e317dc1049254a2e3175c8b854ed8b1e05b2151c2a3225d2bee3a68ad48cf312ac357466f8cf22bec3378afca9d303cc0e1813ea94b079ca745489870252229c8c74b17914cd626793350c254e3e374831ca63b080c89f47e18fc21fb2989c0df00e94b564038838a3134624a7f52d389a603a42748500a4db178c87fd0ff0c1547be5e291d78e922f0a8ddc76f13a9466e5ff87491801457626b923ca2b304645735103823228727ddc74d17bd3ed61838fb184ce0e9a7c5c5f90d613e067e48edd068240c27bad14d29053db643287de9e6717e436386b09e6303ec2ce4eff84060dcc18292e68b77198c77f83570df515d62dd921d0ae93c8e2ac90ac9dff0b5c9b04429885216ac2614efba8c200d2779c5b908be16ca751c89b1d453bbe36386589d4f00748dd4ea385ae0d5c1164e9d80a202a272fc2d7069a4d82729c6c719a9392e36389b69a73436469c91349c93112429d4ded8d8e44d26f1c4fb09e648c26efc7130d8e196a6e6c22106160d126e4c6711d3936466c8938f1a5136466c8824104763e526c8cf7b049a3eea66bc06100c6019c66b4cc9837606cc6644d7787c610426b4d13523c643626acc0f3036a440a072c04901c9353e029926c8ec3141c2f2843b0c1612843b04d4b9bb61624696c0590a75347e284931285bb347c16e819d1ddd34ae07d80ff0b6934962e593889a3f067c16e4d0f833e06646e24ce5a05e18b47de4a5985ae08b2519c6d509f61d0a4fcc2d5051127c6383822129d927ae275847693c327ac4f889e1202208dc7e449f193e2093c11e8fb293e33e241218f7093d727ac12c8253048e3dba4f5c9e10472092c7dd49e19f2a3dec11f8f9a93bb53543a1499b933606740cc8de2933737340cf8ef28eb71d6c6d547558eaa367a4b1c0ed23dd232e07688b1a116007c84b47b59b5e392c0cd8e5e8eb739740cd8e488eab38fc0cd8e5285bb377c0cc8dc8819b0b7406645ef8036425a24fc19f033a3bea24dc5e321a110860ff820115fd0bce1798ab103fe2962179c2030402291216ec6750d021a1c63e41d9809a4c62066c0cd190a19cc63f40cd8cda19f4644409d8d063212049c0db033e27548eb81d880834c7406a400584823802000cd1f07860f0406d90f505ba54dc06683f903b21ec43d7876f1b223a8c7538ed30a72177c27687ad0ece0ee422f80411336001405f82b30126027404b8039000206cc672409d811637bc04e8d1b09063e3a04ec28f12c6120c7c040939a1e084a002cd1f07860f0406d90f505ba54dc06683f903b21ec488d87af0ede36447518ea71da614e42ef87ad0ece0ee422f8041133614dc2dc87b50eb634b4208800506de005c04e809322ba))))) (q (q (q (ReplayFast.packedGroup 6 0x3684237862722d944163be8db3191a037c06781e726de4b646d586270c8636d4272922d1b52016c30d937a8efb323406f8da70362033c06480c30efa36d4aa6825504ba36746d281e71a224b84a52835306920cdc313864d1b561bec24292c11b6207246cc929d222e44143ca90b51b5220443b4925900ea148c003846909ba4a7aaa6cda304b632323becc8d01be1df46cc81c90d721d12960c0df036202f406784850aa2138c00182b9057e368c6d0829f05f51df69608c8d2aa236ac272954d0ef9554664695512a9b079caa6555181ee4b04646877d09c236b4aa684230362034406780c9004232346888337220a36a402d90931c0e4054327954fa8f611c23bec0f700fa06c4067877ca583323416082c7057636846d38da32582553612a8d9caa970cdc11652c1a1f20fac9605549a12e3232aa2c4f908f1550e0778da2aa6f072c0a95501869a09746d24e4d85720b1c6d18db501de13bc8bc40eb81d6425c07582cb1b66393402692db9b3a094c6d2412185ae03b46cd81b512c643d484b95011b5200746d88415045e1544313812102813f3e7e78301859647ec1e18300a383094c6d94fcf8496368a36cc62705a236841658da305b236d403182b301a602fc96d8fef10a244a436186c50db21a746d98dad0c9236ac23784151f9e14023dcc39d02fd08960e0806306820034896913b0f720044112400d801600348e0547f85660b2c1668d9f1b4e07941a0935b844a441c9ad547187fa205c3d687810ffe0cdc1a89233235a365c1cc8d99224a527407892f6a8df06d40db8d9706ba369aa2bd45701da3232a2bc64304aa36ca9c5c73d1b614e161ae8153020651fa425c84b0b891c6616b802f020e4e1437d947b0e3208d29c2c02f05ae19341175375a24636729b8c5451b2e06d44a7d0f51b5203b484b9123116636746d58239046e39446d28da3101a48ac85a894f1b4d22ce0268d9d046e368c75f8d97047236946cd81b5047a36cc0ee801f05da36d4162922b2406422c6d386270a8a0d044598224a6db19249468472a64b02e484b531f80d203ac06a531187324bde0cb818ca21f06dc15c881687f7079c9bd43d787f606dc03f82bf016e443c3fe8197235a0f5c6cc839903193fbe03f82bf22590d2e1a5815f1b4a4b2464684db029a4bdc6d584e31fdd4bde4f584710e3648241ad82451b3d4b260ae834aa2ff0adc15e8da322fe3682778c4e309ca3bc46d8434b869603bc0768da3191a05c41a883558482367a1a5c14d029201ac9648c8d02e20d441aa834b1b3e4bdc6d5930fa412422a97bc4db09ba13946d68db5011203541678e34a59305340a4806b09b6056c6d288b11b5613742728dad1b6a022406a82d9059e367c11f8da2a52b094411d8da506a2367a92cc89f252907be15982b5056e0aec6d08d9f03de36d2920c40303ad464e0769192a30f36741278da29efb4dd47be516f9d7e367a214c4f30851459e168912b817a0bfa7f7c5dd1b613fb611b82411b3a46ac6464feb89a24db27e7c4d11b513ebe0718d9a9f5736640d98d9a9eff09346ce4f7da1ea36a27bdc4831e9717746d74f0f82b6057c64684831b5d3bc639e8db49dd3037c6cd4ebfa13236740ad82391b4939de0ad8da49cdf007c8474e518c661054272846e9c87494c8a4463f87560f2c86446398c7e18e271ec53d21be49e2716c2dd1c8536fe2af8563113536e66dc8291051a36fa6dccdb9051e3ad2710cbc5141e046456a4e058ad21bea701c50919a537ee00f8472993f01fc64f445980b611626fbc051027137ce02c81389bb3425c00f858f2115375e3ee93c51a7f004c2334d1d9a3a3e6c7e4823b1ad5347669f8249047a347269fcf7104aa34c264bcc971ef6097468b4c9784a2094c69f4005800a375c64d8243192d375e124825b1be5001670a8005195526364c6945728e1373e710938b1a2536460b38046998b11fc7b24c99a70a326466282411ced32d6083818c993332641218cb4808f36446eb80471b9e36446eb80471a35375e6c8824f04aa08f46974dcf8486345a2a9c4650a12154a6e3c17921ad370625080951c5935f62f58f7e9ae3144c9644d4582f24bca010c0211a8a1a1c4c24d458d1600824f4c38524b1263e282857b0a59255647c895513d2263a699c1791b81346613389e98112020c0438085012a38146e384a102f225423dac9e90f6933be2248d8699cb0064015821692e71d2c3a4897299a712848b785a2993f0afc8924c998492096c737492f85220a3c73440218042031c0168665125e1c3c238492fa61e2762472c089010e4dc2464c6f30dee196245bc19d0535133e04a84ce804350b40104877925e38f203ccdd71dd2067472840478492096c12a8f6e804321dc1e288e513a2011c1248061018e03140618021017202240418079010e02144bd88c9008224dc45b89591de20fdc1e88faf1e1e37dc7e78ebf1f9a09ac13480d9007206ec07b8c9589ba4c7a45bc665008e097446480210186031c05c80c500820eec45b48c992f621dc47289d1008e096c1248061018a02e4044808300f2021c0158085119248fc4ac83cb05ee24041338fab1fe23fbc7018fed045e121426e841901b20f541e986272255232643b80470492096c12e88e513a255044ac83cb018a02e404382f71202099c7d5834d1fd521de023825d04aa) (ReplayFast.packedGroup 6 0x36d400380d701aa13ac27684e91b5636c46d686330b3e051c43a881d2a3222243ddc69b26ee36820a3c4ed1b6213a46d6859f015e213c2e140079b6a1f2c0a381011b3201f405a81bd1bca367c03290bd0f02214401880071b621eec31984751b551eee05a95190d361eea003cde51b3e42f401891f91b56001c6d282391fda09146ce8da321323232003cde51b3e18cc03281011b3201f405a81bd225a1d9c894815b1e1e001c64650bd8206040427384e509c236c46d58dad217a546a3e5c71325151eee0808d99037a37946cf806500fa02d40788031005e4ddc6d081e5073a1eec3e5833904da09cc6d2828b0d3a056c6d68c8d22fe02dc3c88241047605fc6d18d9d0b363f84261838f242d4a2e6da81011b3206f41e78de51b3e019403e8105020602d40788031005e1bec2fc93771b4207941ce87cb04e61a746d6917f016e1e440bf859b21561d1a8bfc103020200c427384e51b6236ac85e908a8f9701f405a80f10f9644dc3c8877b02fe1394270859b1b5642ec6d647bb99221eec3fe83da9bcb051494547198c9e195c37d465381de03b4aa640b5816a36d432986c722fe0acc017822e816b194c8bf82b3005e1ae49ad917f056600bc11686530582368435682bb1b460b1c6d387191b5645fc05a80ad056600bc189835f0df6148c11786271bca22cc6464de5a45a42346d447198ca645fc38c8dad1bca4a546da4de5806200bc6f286550d4e0c4c9675295856645fc017822d0e3236b427886530582368435680310626553a38cc65322fe0acc0178497252a0c4c9708da706ba1c649add231045d1c6601886552a8a147c38c810aa5c30c4c329917f00620b1c15f8db51b42195435492cfa8f6551294ad17f05664a2e017822c8ca745fc159802f045a45fc3298db50582368473e82c707da369a329c4ef22fe0acc0118029005e004c06a86530512368415a82bf1b46369c98f8c8d045e190ca2b8db31b3a540487c465380520acc011917f0062006c0178315251608bc326c64d0ca54a2e01880290046006c18a839922fe0acc078802f020a148c0848d97098636646d6928b0c4e19546d58223139a4e2a111c3bd04460eda945c23507da4ddc91f517f8046367c1628db5002613bc8bf51c18e721aa437d51878e7e1bbc357516789ea1a9c9675105858a1544319935a9f9f13942708dab1b5a022443d4e6f9b460b6412d8db30c864b647bf49639b4e06dc6cd494f84a23672459c0ef002601a44b18e651b6a425c1808d9f129e22cc6d5494f9b36053c6d881b91d7e365c2a8894e9ccb0b3c8a24dd7a35636726dfc41509ca11ec313846910221dac01e93131b3523a634e86c4917b0b04a4d414f9e9622f44748da31b6603b40a748e989da08f607680131b6600848bc823d1b3d22f607684ed028236ac6cd8069002622f46d1896301aa45e48f182cf1b3e369c6da81b71d7e365c2a5894e917b43d48d58d9d01da13b40a08dab00d2004c6d4841508f622f46d6808901aa23a41258da491d307bc6cd80e31b3a056c6cb81b50a9623a42728db505b208dc6cf48e9a78a119a45ec1411b5636a423d81ef1b36038c04084dd117a36940ad8d97036a152c6eb48bda356092c6ce41419cde13dca4781411b3e19246d98021002603b48919179230d08f611e82431b3a42646d141419b3613dc23885651b2e06d42a2948f0c4e01a400980ed0efa36d4176873d1b66369c010834101aa050416a87931b421ef63de8c908efb4dc46cd400780ea001c23446c382ce3692236c0bd019e32e21f0c4e30d8636aa009c0131b3e11b464691ab1b3a033c11c823707c11b0e27384df1b6a36b421182ec88db004c6cf80cf048209141f0cda311d236921add2dd051106c61248d9e8243134428040c98c9208ba009c1b1017a033c0648d97039a36c40098121046634446ce815b02ba36946d78e6504a636d46d984e7243219246d48dbf1b55048606481491b2d032609080c900250486067822d003a02f484b801281d707243a140c9819202f407586430c9236d46d584e5066e366c06791ab1b3a04846d392e11f9e038c6d28da3071247ea075cdb301d6368c0a7c24f26e9032605e80cf2515030e2728db48027033c646801325b208cc6ce929504a2365c6d2834d07c1004e3be8db3191a01840d880bd019e189c32186490c8e36d46d584e50026365c0e581c51b4e36646cd82c700fa037c916877b0f0236a489b88510d86030c116951f03b63684136828b05d60bec6d140c38192030c114929506b6053c92c8d9c80271df46d986431b6a19246d584e5191a11b40098db1039e0f82236cc8d017a033c11681e71b3a09346d182ff191a09446d2824d1b4610341f0c8bd1b35004e6d585511b6a189c0d8833702821e54408846d08de01cc0078013224a0b1c15d82c11b4e368c6d083e122cd1df664680cf04aa09746ce8da51a220d441a68d970efa366a732c0cf0292056c68882331b4a367432191c09b7f151c732950288db154423648bd991a369c06788bd066e0cec6888da51b3a09344748da2917b1df46d98c8d01be369c06880cf220a367412682511b46369445e8db5058e4b846d58649045e45b49fa8da10a8a36fc03f8db109ce39fa45ec0bd019e22f48f452e183620b1c27292c10aa236c40e48d99253a01f489252c1a78a39fc03f929f801e)) (q (ReplayFast.packedGroup 6 0x32c6cc81091f5e368c16584630c4e06f2082c00d1b3e0cfc6d18faf066e001c6cb81c3028236ac2a8802f04621b64116400d800e365c00683410316369a006cfed1b4605046d581051b6a18cc0a380071b2e070c2a880b501e206f4006913a8317366c7f68da3028236ac0658d99000e365c05a80f100360cdc19e8da5081a4a0c6d0807f0316035c06f95488317070c2a887dc828f05046d580071b2e03c416482cd1b42369c1a083d9236904167f68da3000e365c0e181411b56154405a80f1059e051c3ee80cb1b3200c4017807f010236840828dac82ff1aac4fc410589ea1aac144818b0985032e06582731b6a008c0148013059e041407780d4820b09cc2778db48197368c7d780071b2e06ec05a807d00c605fc3c188530196367c08283411b4e09cc6da873d1b6205046d580071b2e15440dd85c482ff001c6cb80cb1b3e04141a08da704e636d40a08dab09c64e2a082cda3020a3ebc0658d9f09f2008c014801309b60354076884e820b3ebc1398db50196367c0038d97037605046d580f10062034c16d82d51b4e36841a0839d020a13e40bf84dd0b3636b436784c284e7032c6cf80071b2e09cc2c18da31f5e0d0c1a78c8d068215a46d3458384e605046d580cb1b3e18cc0038d9705920b346d08da703ca51fc1a091050a963d2c6d84273828236ac0658d9f0c66001c6cb80f1004600a400982730b06035c7d781bd01aa368c1a0833d09da13a46d38da51b6236b420691911399160e0658d9f0b0616867f68da28b07001c6cb80cb1b3e0d3c19e8da5068248a46d3434f8282160c6d54273828236ac27280cb1b3e18cc0038d97037601f405a80f1066e44940dec1411b56001c6cb80f1004600a400980d701aa13b42748db11c2636b2065c02f037a09cc7d780cb1b4509ce0de8273005e09b427c4273828236ac01180290026136c27284e31b6a36c416c913101aa03b47378c8c837b05046d5802f037a0b5c139822d066e3bc427c42738c4e05046d580071b2e03c40118029005e004c06b8faf01aa368c27684e9229e36c46d683371c2506f61398faf1b4622cc0de42738c4e369c1398db30c7a190c1a781411b5636d42c1c4e509f3001c6cb807d037603c405a9124869f05046d58db509ca001c6cb81bb00fa018c05a80f1006200bc19b833f1b463ebc116951f0ef61e040698da10f3221441ce817f0b361ac426188e91b5909ce0b98141000e008c01480130cca0d3c16c827309b613e2139c007028205cc332834f05b2051c6cb81bb00fa36ac03180b501e2008c0148013016e42d413991b51b6213ec27cc65301a90d3ea6688c90cb21bd40854141800e365c1a784f91b3e0d046d38141191a00a400985690b0621ec6d145838282213a2b4c2cd1c6913e60a08c8d09f20d3c19b802f0c92453c6d9825b1b4505061a78337000e365c018801b005e050484b80bf018208b423890b91b3e147c2b7833d0d85129e0038d97004600a400984a689f300c490144a7a3c603bc6d391790682367a1a7c4eb00360d3c8478c8c869f0d3c6d1803108e609046cf864907b7096c6d9434f800e365c0788031069e0b2c16682c91b3e369c6d0847108e6151431386c107b3441c648434f8052004c43d433f859609ce017954a84db0cdc11841058f3e1ffc3e681e5068209b417391ac800f001c0828db5059e368c16c8d9f048208fc73b8c8c820b0cfc00381011b3201f40828103016a0d3c6d182cb1b3e09cc1ec8ebf191a09246d983db0c7636aa1edcd9f00ca1394774877a87b309cc003834f1b460b2c6cf80650202366419f807d016a42f43bd8ebf037909ce0808d99000e0d3c6d182cd1b4e0b246d0839d0596367c0f2833f01a602d40788031226e1e64139817f0d361a742cd84c31b590d3e7f68d9f069e32340178103020a096c12b8db31b4a0d4411886470b050d3e00380bf0bdd0d0e11b8dd6867f04047d540078052008c009800701aa37946cf8fed2a85001e0038da71bca367c0608fed1b463afc64682451b4a0d3c20683bd05ed06f67748c8c834f09149158da4800f37946cf80650202366403e80b501e200bc0de8007028e19443c881a709b613e427d84f50f0636ac6d88dad103e167c7068419073a1eec25341a7800e37946cf8105020600a40d386391b66004c12182491b464c7c64641a78ca21e440038147020236640de8de51b3e041408180f1006200bc40e8569034e36b443a9377215636842cd87b8834f00c40038569028e04046cc80b5037a37946cf80650206041440e86510ffa1e44078802f0f8e4ddc6d08737073a38dc1ed86fb02fe0f641a1833f0bc2168442e87a50802069a3e3c0650d361cdc37d86a90f8d15a600381470202366403e80b5037a37946cf80650062040c082881d0f06207c328879101e200bc6d888891b5a167c706839d1b424ddc354869b0df6129c20c8dab0ad25512444cd9910ea16d4261487580ca1a6c35587c78f8e368240ec81d1b62138c26f8dab1b5a55148b38e04903b21d46d5881d09ba36b243ac5652a8919460188103020a001c0808d99037a01f405a8de51b3e01940a380b70052008c00984db01aa19446d8913101da368c427c2411919207636a87cb8d4e1cdc37d465189c636ac3289372828f008c014801301ae4512003c1011b3206f46f28d9f016a008c014802f0026) (q (ReplayFast.packedGroup 6 0x1c65b8f7e800f0414646806f05a2368416b8da7000e366a05ac06f05b236d41688da100fe0b5c6d382b301a6031403680410c8e089c0848dad024236a420a80b4821336d46d0807f083202d631384e51f5e041464680610006093412b8d9d1b4a02ac6d4847f1b7e11a46d7912902be44b40e08d968157016c30d91c324b101be03680411f5e041464680610026447c6d6808100de36ac26e841904b6093412b80ab1b3a36946da92d922be34441a882bb0c4e369c6cb81c1225a44a423488811ef636c2037c06d002613ac06a802d004236cc32492028083368c009806f1b66010427580b51b3e042417c8105191a08ec1558d9c816b0b2c324934c808302d40208d9f02130414646840f048a3692020c0b500de02ac6da8143020a004c03682cb269a01048bc917b11ca0ee404280891b4236646d6869d12a20e746d3922b06ba05a205ac0b52a3a367a05ac1431b560414646818b1b5a04846d4847f1b5601bc0a1818b1b5a04846d48415015636d42728109020a323403084692252069c17f8da71b360b2406f80b4831704146468ee9010201bc0558db5058a36ac2728105191a01840d382ff05f20b2414589631b421e0434e81e51149050e0698cb8821304246cf8627028651646da86331b5649bc6ff909309b1050e313806f1b66050c8f482fb059a436434b414380de04246cf82f50c4e004c0558db50c6636ac275887b005a11ca084c2cb197101be0098021028601bc6cf806d021213ac6d58629001a36d2037c1430042004c315862d1b6a36ac167806e82870414646814300da06c20a1c021020a323400180130286092412a825d1b3e36746d2917921f2079c1a9915f09b60d2477492591b52062c9168daa831713dc3a3414f913608ba0a1c021031504160de80ed028636d40828db3004201a400984ef029d062e009800c829f035416c82431b3d050e07681051b66050c31386291b5618ac6cf9097251a37ea0a3c2bb2259050e0828db3028636ac87a8da908fa051c6d784e5082a11a4406883d01da448c304814f1b62151c2c287271b4a056c2b68c070c4230120a3c0ed020a36cc0b3912325b5050e27581051b66008403480030286368c121824f04b2367c6ce8da5009a079c01a841b084a109ca9183270e321bec118871d27e9050e082823c8283050c0c64105837a051c33280ab1b6a05040769097003e422c9b68104828f07bc7d78665015636d40a08d971b36053c6d884e7036a36ac8478551003a013c9e28da91ca210546cf846f0c4e09b496041418cca02ac6da814102b636940a78db109ce051c2a28d9b1166368c0c5884b0f5906f64598da283173ebc92041479b3606e40a78db08283056c6d288cb1b56000c0098153259205746d78d9b029e36c40dc85470282368c7d7840303ae1ec48948f7c82830c048b741098026041e0779178800f037c19b80610006004c0838da30212369400383d68213041c6d182cb057e01fca3780df066e01b400983511b2e001c73f8c9f253a02148cb887b2415001e07782cb0026136c7e79179000e36d2083c2bf00fe51bc06f833700da0184001801305be096c12681071b663674a3881e709b604240c58075028236a402d81468317136c0368003006e00f46d481479c0e42446d684dd1b5504261fe876302121fec0a1c3992465050623f848907c236ac6d78db10c924a1a084c00300261d8c3b487fb0f6646b4a4e92f71b31041e6d18da5066e3ebc03080710006004c1eb834b02d104163be8d9e819717cc31140b59b4206dc7f740ab816a03b464680ab1b4639bc1aa40b58156368c6d984ef002602d400740c988360bb205ac2d90c864d32055c2cf01de32e2011c2cb004636ac1178627002602ac6da8fcf1dd248b2055c06d0026190c6d980210019008e1658013019236cc010887a801b03bc7324007800600ac00c802d011200846d68db309ba36ac32090b0800700c40a08dab0196366408381090006136c27284e309ba36d46d88dad0b5e1f2c2614003801a36c40038002801f3fb46cf40078046003c6cf81411b56001c6cb80b5015604146da8633044a369c16685a08157034c011800f1b3e00346d881411b56001c6cb80f101563ebc6d184a7059e0b240a18db51b421e4c31987bc820b008c0078d9f000e365c05a80f105b60b546d38da103820d048c64023801a36c40a08dab000e04146cb400f9b36003c1688da100fe02d41658da31f5e001c6cb806305ae369c0e088170f5a0ff40e081d6801f00346d88003801e05046d580071b2e008c014801309da366c06a81b501da323400181058a963d2a001c00d1b62032c6cc81411b56001c6cb80b501e21f74001808108fe36b46d485af2119003e01180290026035c88c400d805e00346cf810505ae552c0068d9f020a0b5c0038d97038605046d58551019636640848107016a03c401791b50f2a20440a3913b00fe02040078da11b5a11bc1da86271cfa08d4356835f0df5051e017818a820b00346cf802f1b4e04140a38faf1b460b2c0c5c1bd0c4e08ba0a3cda7028e05046d580f1000e365c08291b50f2a204488d800d1b3e070c2a880cb1b32041c03180b5005e44ec7f7800f1b4211bc1688627046a1c5c1b34147828236ac07880071b2e04148da87951022446c0068d9f0386154403180b5028e44ec7f7929e828f) (ReplayFast.packedGroup 6 0x1a5c6574dbd8aee05b26dcc17922961f7c3f387ef0f52452420090ec9b6b4bf486d4db399864bb44f84db1839206426d7ce8f21ba330a6d6cff3229536ae80a80350c024d226d4c0191e4107c6363936703e23e2a6d3c4f5097536960bc931c9b47020c1584da1a1ea54526cfc031003e04e26ced48f27811b2e36592309b3705e42838d989b2f365c3d84d99a1aa54ba4f3c9e706fe27d26cbd11b1111352e8608df29a3b144c29d4d03a706436a67fc0db013533f689f8b6c99870f44a974cb98dee191a654c3070379327e5be89fd02322afa161c1c706a50afe16182bf1f592ce659c85b2992f4bf41904c8f8a36175c64787150e863d540e38cb4992b17cc30f926b217d0d6e37986f906b532462ed92ae991b040ca9b4c05824e04cc01a48a583662292583c1b329890d2601e8348960b12b4a8949f186ee27c216fc24105bd0d7626e93b286a30d741a8401381de004a568c5f91bbd27e606c953a93bf151ca8149cd833247ca4c0c3892a15258e03d9528929f144c6a54195838a0652499c0e922b9087e0f4821e91d301a4a7148e58e1a3a5202fc06300bd232e77a905e85e3139417842df85be38ea451c2b5114506262ec818891930c4496848b380ae438a452c0db239922260dd8ea491030a3c783412189d2048243ac6f119510b2637786f70591213e16b82328f27178c334857b0f25212e76c90c290771c1c6e6481d8e1a3b049be93c305b234423c9c79321851ffe3eb829c8ffb05cc2dc41f9845207e23fdd4e702a51f363c98e968f97164ca7387c7aa62476c29e47bd8b2a437a3ddced704451ee62f8925486d715fc1b5479f960a1e7c582870b0e9a49c4568479f8e922c1a3cac58f0ad91e4e977882e8f0f19dc1108fde8a630464298477da1ea05aa306c60d25d21962393d2fb07020e0c56843798e4e2b4c584837915691c9e3938b1f06fe2d32393c37106ea2fa238cc1ff04022bf236cc6c724611b0e15883bd13f11b0602c953e8807100c6dc8dbc8cd73f8456e46378ce618da304ca7f0c56182232cc3070641194e8c58de68ca3080c8c58d068c934bfc191464786ce0da416b814e8c733eb41ce8fbc8c5b1284499869e8c571c2c938462982f254ba307c70b1bd118263a68a6483e30f3c0f845ef861622122e6c20510b6439c9c7860c8b8b02ec37a8f5a8b7f10b40868980855702d432d429f85560a7a2d0d41117fe10dc6154583887613e22b4c1b503a914762f187050dd913e6183944a89b73a249a344a78be602ec065933900a60a9c8a0447d8c863a0a234c7130ba6118e368873e884f19a478d440d831a064c0e485b2801f13840074403811636e475982931d8d0f86904847087b70b5c8f243d9805e00cc9e8896d08ad0f5e08c8cc2815f160441c883b100e1ec423380b3015e07521afc4e30a8e119c96a858086ab1c4c3a14353a2ea1d0a1a8c1cb05ae0fda1a7cdc51e160a4477e434b89be16fa1a4c4891b0244f4989434381ea1e1a1a0c4df25590cfe0408c94864f099c9d743018d424bc41d042fd86e607ba17ac0fb031d0b4602890328597014405142c9a41211d215ec5230a424222155cd1d048e325a136c9df04da321214fcd1d192e091411c8d2884e71734a46426d8c06277c335425580660a0414382d5023907be10181ef0645093e30080ba849309241278d0304763d12127c24d046e33fa124cf3f19fa090479e42438086036c0cd92a702f908f6017801b0429089e21d860a844b0c341c28131066907c613283a083df4ba430741c1861a0e1487741bd84064b9a0d8c3e323e901b6044806d05b241320d3c4e909a612fa020c0411c2a37c41468e0883170c3ca5e4147878a0ee40c641438942495c68f4141860e08147da82671a860674190410982324e0c2984105852a468418e40c38af63d8a05dc4b10d6902d637b86ef06c901be0718146808301047fa82911f290106149828f1f0d008e0e381ae80270b3c17e400f882e4aa2005c4ab2461001e1cb872b02d5000e0058105191a000c6cf82b705860af411d82451b46369c6d08d9d1b4a103414f82f88007002c00380b90026000c7268da680070414646806f069a000c4a78da48017003c6d18105191a09046cf800f1b46002c0828c8d1efe079c00380bf020a3234117800f1b46096c6d9936f0c86030c6d54003800e02fc0f3822f0e3602ec05c8105191a000c1a683571b4a496412b8da90046368a005c007017602e40828c8d0006002c0208d9f00de0d341ab835f1b4a095c1288da31b3a079c05a80231b5101be0038105191a43ec6ce824d2a85002e003954300160414646824d048201bc6ce81e71b3d01be00380bf020a3234120822d1b3d002e6d380072a86042403e8d9900160cdc0378d970382041464680030026366c1fe912122aa1e4c0cb87ff0281042619b806f1b2e070400380d7020a32340308817225a1eb488d806f1b2e070400380d7020a32340308003002603bc6cd8da3222e0ff49178d992622527205ac1e724b101be00380ef020a32346d1835500de05346d18007017e04146468d111efd01be0828c8d0006004c0a9800f1b4601046cf8351016901062d0800f81de001e020800f0082041464683db0082041464680071b5619248c29203084e01bc65b851d03e202d612b8da480df04147bf8c8c800f041464680b50082)))) (q (q (ReplayFast.packedGroup 6 0xe74385880f14af2fcc3a692711739203e8ef880f0e16295c7f4cc150e9a3c7e9388ba294af477c70c8cd116be2ffc5fe8a770bc61d345cf891d0b1a2fdc284870514ae2b64183820528613346283843b1e3e2dac53f8c2119a2089e61085e311be4d143328b29044e0c2c7f44cd18aee009c417885f19a13c7e3859271183330643a68ba727463a464308831004e15dc48e4e198e1630743a69271174938161ca932694af0e44993480f87860f1c35a85e11bfa0f2c8aa86c58d8a303c5fc8c151806509428286308d8b44f48a68507087618c45b58c2114362b7c60583070e0a3812318d12122ce199c70c874d060e2b0a1cec1f52232477c2289117019a1a3c60f919b0d36141c21d900122063cd482d849905420e741cf904f0e7a1adc83285e10bfe0b0487f948f20ae18c43628a56854310ec5b68b670f26173c5b041f584ca07d48b2880f0e16436496e86cf0d520a0437d83c3078e37f415083cb06064554228914f227a43b4748914d0a0e10ec8b78b6b175605e41ff8f1ea2df459c3338e18a2cf1d345d34e198bc643fc3a687051741203e88c81f51c32445c8b2868f019a11444078c1f032e459c5af8a7702f2025464e8dd4a2cf141c21d904f1e6a05e489b839aa2cb1c4c70d480f88a203343478c1f2336141c21d904f1e6a45741cd46c5901e1b121cdcb6b185230841cd86ff24d945763a4874d143a0f145d651378e922db270cd119226e18fe6ef83cb1c3107d613283cf0c7e07d43858cf507860f1c36c8dfd1d2245565f991538e9a2e72748ce91229f30543a68ba29d2344f4748914d97fe1d345cf4e918a0e3a443a68b6b18422b7c60587050bc60c1c7024e91969e2b0c5d38e911741451638285e3236544f660e913b8e9a2e920fac63f22760b4c0fa513ba23244de1e186d9222e11448cd868f019a307c21d8f3502f244965b591218e9a2d3a88ccbf50e922fca88bcc15220f1d2460b51058e922ffa881d06320b6167c79a4c1f983e1d2460e463f85a618fc0fac28103ee07d48e0463f84f20f0c31f90ed94021d3450d50e3889e4d4c2a050df81524cac02980caa1bb497c2d94ce9896202ec67485b6a17b3004a178c1e8d4f172c37a86ef0b661a9c81950a3892e4152849c5931fa1424600b91a4a0db16547e8505fa2063002826c6c729e940ce2e5873e9feb0fbc7f7c6cf0e813066339867d18313f462e585de9b931c4c1aa873f079e1ae41d086e90d4124d6363934a92631d345d6891d8d26237a1a6c34d2a3d1f36221853a887f17ac6e4406b882a10fa034c4390bc61f3200bc06b06de01a4498801726f224d41b983c11239261e04a829c92631d24035836f002e4de41bd893080d701ac9f2898680d73f44034c06b00d216640b74fd1872a005a75dc66d20d9373e11d8eba800b373c0cf80049ebb166c25d4ec58b3605f24c1cddd035d256e35d879e920b216c873938f1a0d005e4ad836f002e260c482495b920a4b94a648ec512b624143a592e5120a0ddc49a4ec5920a4b947ae837d1209260e3a689828cc335543308d5a92ef08fc68d495b8e2e4dfa491c43b0f250cee19d83391d890cf619e8fd0920b25dca1189231fde508c4bb895b26fe0e044824fef8e2e25dca11892386f6248a4bbc9770e16256c8a889769fdb15ec8614fdf849a34ea7e7c5e30cce182a0a0c85910c61fbc3ed87e902813d0628a907c9c6f1abc35a82d519d90d6e169835a92573e243958f92911b1b1c69c4877889222323ced4610a6e22ca0f3c5f703ce187a2acc55902d901e603c88768cff19fc6418f41191501e603c819f0332370a32bc04b211d193e84586570c9e1e744958229029a38dca764f0b9c3a067c7af4e3780964c9471b492b8caa195c8c9822d05ae1d023ced08f003a1e74785409d813a1a04495868b183902767e7809d18513f3e33e892a9e1719547854faf812a000a7d5cae10e922b7a7bfc61d26f514c62988119192d3df67be8bab0e922eb27b5c3831ed53df63a5874d18513deea268bd10af22f126e8c07b010237422d5c5ab09e652627b5c68705de40427a6c9732a793d2e5ef874d19093c967ab8e1503363c920f0c19b03c13c0e0f38f029e8b0b9c1778aa69e7b1d245ee4f219c82217c44c8e609e3741e42a04f0f9e1e0ddc1bd8bd09e1f2cec1c18b149e17195c3a04f0785b208b2781d49128ea4d9a1b3c30d070a0d9a77ec50917753bee291852100693bc67788b4307062c62778c37b06ee2f7a774cb4d17d20f445cd4edf8e963b663a48bb4827b454c09e4ecd93de3b1e1be8a0e9d7f516c5844eb3a96a2eda757c06300ce3b32752cbdd0d022fa273fcf6b1ece18cc7a64e7d81fe2b7273bc537214939be2f586bb19a5399656e8df30c451c461c687111e05362606884ba99c702f405f85cb02f61d12664cd891b29331e6648ce3036a331a72bc60104f21ac26aecd65076d32d60438d5c8767071c1d98cb49ca302fc9064e4da2ca1ca26cecd9d214538ee0dc81c31d5d0cf619e8ede9c6f01a40258efa8247048c0d74e358b964d2a497c92f0005384e1ae917d29fd38368a6826288bf233422f853c9c0b0464282843b1cad37fe28481790c59123e2bc90c529ee123a6fdcb492075379e3a68a0e9bcb1c5c2e587429bbf0f2c1e18a0f0e9a290a6ebc3f3169137361f086629b8b392437a92549b7f) (q (ReplayFast.packedGroup 6 0x3c520fac0cf017a0bec4c040a983ea18ac05441c3938e54ba054d14d03ea50b40fa80a9224a070c1c5870b0736307453f8adf060e08142cc88df0e624bac34985e10bca0e44612439b8e1644ec3a68a6515860c1c102859929ce50e4349873125d62c3c77f85e117520e4636c86c7215a3c521c5d14f0796070c1c58bab15be286c08c81791b5e539c594438b802e0f2c89e850707160e443a6895f073637f41e78ba11ce61c242de85d521a237ec2f18ba687231d3450041c3878e453c283913d07222eac53f94e716520c2c1e8839d184a0f2450d81791b36330c2de87f31bda30842f181c2873b0f4418585e504ce41dc18087f30d72217444b870918150e46283838b0e9a29941e48a0102f20e445d4839b079e436473991f50d8e16f45d08ba70e12126a1cdc1790a0e36642de927c87230c2c2f2826725e60e9c35c87f3112e21743848ba087171d3410cd4e7161d07d68cd809d1efa02a460f897d03ea305c614850707822b8418383c3150208141c8838b0e860f142de821887231bf43898c230bc650c21c5c989044d0a861f3903a8433287482f81790431089e00b83e707ca40ea0facf7d183e25f41e08749182a2b7c28381f516524cf42de83c3078a29fc50d820502f2046410cc5a51d5a19620fac5070e060dd40fa86050e523934449860724c507d62bb857b25d6302a0e1c70710b902a60e1870b14ae070c3858fe9044e02a40e182190e160a842f281f517fe1d345cf838b078a284c0bc83910a0614245fb88970b1a173c38786410ad50e46316907f0d72212486c8cd50ff20f3ca978b2487172ffc2508bfd123a4cbc2c6886d10e22fdc42385090e0a347c42e85bd06164cf459241f5894210ec28381f50cca237c2bb8027105e20a443790d3288a4fa42d142a18152070c3858c250e9a49c45d442279c32070a10ccb6916ca2d7c5b18b6b0cfa07d621d84a10ec24fa422d41c3a232466c054845103861c4c60f8219182a309404e84a1087607d210cd107002e02a422881c3183e10ec10c80210cfe128423484bf0dba1b5c80c905d2a6a003210cc43b0432128499b934084331d2461341f58ec24f6422d41c3819a1a3c0fa8c1f0876070c60a8c2518523084250879308b6302c35c88968387441c82d850708763f3c0e181730735070e79a81c3032a3b820facb6916ca2d8c5b58b67094210ec35d845a815302a40fa82a104322fb45f98beb17de2fc428384cc8433086405481f50542089c5ff8bfb17fa15545cf8499274a0e2c1b78391073a2c922aac825044f02a40fa82a1032a155421d8227182a30447e78861106224742bb852b1ec6140c94b8c02844f02a40fa82a11c0a141c2aa843b043202a40fa82a1044e155421d80a903ea0a8460c45559c3207d224cc0a903ea0a8434943a3879e0e8a10cc0a903ea0a8410c8b5c85431c2c6f685f9119a072415041f5815207d436385f90e261cfc3a081cf119a0a8694c86fa83eb44648cd80a90d1e03340ca817308a2307c21d8ee103ea10ec60a8c2103864e8a0fac19508763b8482d843b02e63f3c88381c390c220c442c90d30a0e491c01385a50a5e12642a481c31cea5412054c1f508561b640fa82a10a0602a45f98bef17e2133634993a50e9a2e741c5839116463aec56b40a9854208640fa842b101e18c45fc8bff17f62ff42f186c50e9a2e7c48e855514ee1b3c95f8281078200741e28ad9015213345094631854207d428186ab087629d43188cd1123a30442bb92371f9d29d635582a1182a308466885e30d891aae60e913b03ea0a84215880f078624743558555a1b244d48648555142f00bc9fd46ab8d9e0a0400e802f0d5508665b2821916bd0a8615089b98d3218fa4bed13716d518fe77785730db10a8688c82a1233518360bc8095034910ae37894990b5647c2150c1f5019a1a3c150850308a2307c21d839b9e6a3df42158c2918420e6c37f85e3209e43fc1f1830b165110ae79a87490c7e305a150c45116ca2d7c5b18b6d16ce10ec3c982a116c2440ca4c839f8d9a225a1cecad90616393a10cc43b16c62dac5b38e911f9d07d60fa8573073a4ed425d842b073e08645ae8bf317d62fbc5f886670bc625f453a874d173a0f041e28ad71422081408c860c92fb2fcc1e19152873f1c2c37d86c71ea63a8c86c4219a76a12ec00f8033073e2fe45af8bff17f62ff42f186c5043120963a68bfe843329dc5fd874d173e0f141e08a1301522b6410c84cd812a05e44dc439f892e0e7c6078c15182250942f18fcf10c2209426686c514f6025450a874d078a2e8a362c3c3078e0f2c6fe86c4873f125c4be839e844f30841138577004e20bc42f866d274525f621d891d0aee009c888882e8c630f0c1e38dfd0c610e7e9da84bb003e00c460e839f0e9a2e94355ca7d07820f1450b897d027202a47d7439f983a0f0c89d439da23207d42b9839d0d323bba1cec1f50ae6445c8cd839d0d1e033422885070d562dac6148c21183a168437f85e31e6a40041cf90fe8d571a3c0668451183e10ec79a863f0d55416e3a48c228d5710ec5b68b6705421e4c7e78b6110c21c54a06856a873b1aac356919b019a141c1ce8c29184230742d087930bc61bfc60590ff06063d521cec68f019a114460f843b1e6a415c832839d1afe3f643198b670c7f05e48ae439da26e05e431f41f583ea) (ReplayFast.packedGroup 6 0x16ca75bcae50f3e128457b4ea58d0e1a2c6128b6b04ce29fa751d0f502e104a62fa85f702513a4606780bd05f526ce345871f136619d46104e75870a0c4c36b4e698d0e2eaa38ec5f1089e371a1f5c6ab06c7295ca6c414982920fac1b141518e3a054270cc44924ee3922703c0210cca2176312844510b907ae0f5861e9b3b17d46ce4e058bd6334a2edc71707ea176a701c5e51c0537ee019801f04291d4e3a984f31bd907de0fb86b28caf05b432b816e9bdb14547794dcd8a2a1bea6e3c6ab135536ce8ca83649b5f0fcc06a43e9847a149209bc3e907d60352094c137025136ae2fe853d0a76110c52b45fd8a2e1aac52b844b0a8517ee2fe86f50bf6295c29e46558caa15b2696cd2d0a79369609588609b1f073c06a4d698e963a9268ec0fb032533de3a58bce89f74cf427d8cd499a31d2c5694cbd8e9628325d2cba5229504a6094803487bf1c7c04e42ab87be08ac208871b059a0b3c15543138626533a259c7490e962f72254c5c90b6612a425984b71ae932d636986d101a9325e2828119192e14b260fc38306f62c3a2c4cddb0b12347408681a09833141ca0a914a9823162468e41a1834200040d24c0f826a4cb22c6c58d24612e8e1858b6784ce183a3fec4970ff926261338e9a92630c14213460f894214240bc8f2d0b5108762ea85de80bf017c10e860f183e08745b3805f07823eac49889851852286c3708b2d29a6302c2de85d50b962ff460a8b290a120c144c483b916d643442f285e3184a45946104989879e0f746e38b6a92631d244c48a1d165a534c60685bd0baa172c60b850917fa2cac182870912620ee45b690d10bca178c5d14931965a303428483cf07ba2db449890d697fb0f8c66a8389001a10425fdd14b0a122e960bc94129747308c8b28c26926305cc0bc8bfd182d1e76216810d26b918265198740872721644349404843b2d9c02f8bfb181e08745d28bab14023df438f909d11be0dbc3328b2d2126177c5d08ba30b7a14241c98ac30e2224c458783051dfe080c5d4831d209a1f943ef8a6505f2084c3eb90d305d63cfc14e819b0b490e4e5fd879d1ef908765fd8f7d213a0e4c46f86930cca0dbc02f87110e16303c3a68c1d15be2ca477f8203184a447482686c70fca2cb42348a7f0f820b9ca418609043a2332607cbfb16ce017c6078ba514023df446f8711161e1a4c5a78b2d1fa2177c5d08ba30b7a142438481791b3243441e785e521b21b1c5d44c0f97f6017c7be909d0e220e4c84e836f16ce3f443a68b6b183a286c56f8b29182a0f446d24c058e260ebc37d4c03826a27a25fec5151e552fee02f85931ef90476363811c97f354d41a9411d823a11c47774bf794fa1d025f8c3e3197a24fa5f7c5d50daa1d125f5d02521e6176e2ea874288c71c542ed8462974f0bfc1584b67877e1ef402f46098a7a14ec0868609085a363a5b2c6c70efd008e1a980230e852c9632f934f130754ac1f048cd8dea1be46e647bda9761ef409785950a86177c02a84d7119a260a054c7491651017e05483b900bd2c8e3a48c0a81cf039c053479d8726427200bc0170f392b5e00b8f1a94fb005c65a4a77802e3bea53ac0171b5522ce00b88b294af005c60242bd802e0af21ecc01707b10ebe00b83ae89b7005c26d4a13802e447a4eec01724b102ae00b80aa938f005ca84400d802e00324d5c01728cd244e00b89129303005c4ee497d802e35a24b6c01719ed24fe00b94d491cb005c7034861802e405218ac0170629217600b896c904b005c8bd480f802e4a8a3b0c01723c11cc600b91e28dbb005c89846d7802e422206ac01701a900d600b80348d57005c83c45e9802e41ea2f3c86b10cd10f61f691f480bf453400b86ab12be2eac5d28f7d0e1602a43628ac3077e280408c859929ce4b9446f8b0f06de19943498eff04061944a8b846917521b9c2f385e90fca1f7c7fa904d1bda1b1c7e8885f0fae434c532821305f216f42ea8ba326460bac9e78e690b4a03540ab85a3087a3ad47cb82c101ae138402f46ab8d563df4054874d183a286c3628adf02320ef4a1b8a7f18160814282859929ce237c5948eb70d26084c17c866522ee500417385cd08d217846128e690f7e1b1c6cf825f043a2392362c39325c91aae1df80a88cff172c4d54631802e40ea316c5cb1e56514c2db46079062263a302c6d90bf2163685686628aab178c3829430899b0c2c2f28267060112663a68ba0854348442db40a9854202a422dc5991fa10a8615080a9183e116c24c8f7d0b96005c99e8b2b0616262427f839d1846178c27e94d513ba0f0c3a286f115021ae479589ab02e64bcc61344998152172c7be874908b6307c15080a9002e4cf4594830b130a13fc1ce8c210bc613f44ee94d507861bc43a28a7f1e5626ac35c817325e6309222dd19b1efa307c05485cb1fa215dc22d8bf318521b8424c809d0937486ca214499a67a0dec594445b81523df47e885cb267a307c150874917ea42f4595830b013a15dc2e58499269624d435c8c2708b648ec24b85030b6512662e5933d1656308c2f187071bfa43fc2828c0c873b005c389846913b90a864be8b5f16ca24fc0548b6b224a0e745ae80170b96535c1508e72873b10ec2e594371fa22d842bb8505218620bc42f8fcf16ce37b45b4867d24750e6e0bc8db287230994754438b8bf2))) (q (ReplayFast.packedGroup 6 0x17a637a86f10bd14556077920ea2a74a14962913487e310e41f89342a29f099c545514d859e1b5289ec43927e63a5a89dc671226310d42474ad788ca123a198c33119de11247588f4900a62b5ca789140a1d3176c38b905f0b9640cc15084f5097a18b483cc0310319417e1f68de4a0771c5c81950218bb6375c318501d8dfe1c045e54ed18bc23b42096c12d222d3cf60fd829a9dcb13fc0504dc199de0cc492a81270266244a620c5eb29dd2ba657494ea825333bc09a812896ef165410e85430f8e1df2297c6e70a5d04b60968be496bf0cc422494f115d3083456b4ad98bc2188a554c57f15bd04b66fe812c941b3b942b6498f97862eac5da836b17b104b63a5812c916f22dc2bf857d15d122de56d857b15b113065af857d16ed06f6620857d17fd04b61bd8703025a06f455484c101521c7c3a48bc3141a2f3c89888930fa61fc44158fed131e10b488e83c703f60eec5388b590616099c45b83a689831c7c2ca8c0f026a0f1c2a18449265613043a4912514e23df45068bd9176a15f46e04aa9825a1c0c054871f15521d241bc8ad31786283489890e92a2d3bf638983b30df52aa638180a90e3e2aa41cb8749224a3df43058ad30afa043483c45fd99de53c42fe8e489d47087444cc7c70cad182e2ca8ea30a8506f61bd8f3d0c1606f438180a90bca1d245e18bcf2262141444985ef20751d5ea1e8efc8c1706f41bd874917ba165409a87030a8610b4054934110be2264394805f0afa44920dec71f271a182c09681bd159a282c5de875702321f9c418905e837b1d240548ad3060a06f23abcacd1416545c5de460b8e3e4e34054805f0e921654381901d0c16043429e85430a0610b48108bdc8c174074381913d22762f742f2860b26a21d5a89dc70310c6217c3f48899227544f638187df112244ee72287290afa2b22810c5e521fd40761828ad28c1f11249304129889204a4881860f0a8104b61e48aa9079204b255cd0010dae2172096c0a9025a44ec89b8703289a1ca444983cb077e2ae4810882b21ce1c0ca1e88850bc244f4013842d0e92188c80e8ad2a27b2b2c9108a6aa0432ae405487030e52224c43587f10b961d245388ad316b225bc1339021074144ee8eb9137877e1ef2096c703015204b4293944d0e52224c42d805f22c63cf2898d4ab0e5104b61e480a9079644c4096910f8afa017a096c703025a0f2c394889310b6439c88785950a8610b49a09089159904b6097812d177a3bfc5635131959229a4a1f8bc895730c1455c51258e922cb45e751218406467288fc2e7152144769df8624a2330bac534449b9786126c5da51178e961d2458f4ab986162ae2887cbbd14ce4fdc56351058b7a4082094d25519de04a41984d77871235da142c0d9050936762f88d9c97e30f745f8488181b222021ecc02b07b10ece37983b29cef107c73b4c918e2a3242800c5f52001374603e8dd086b70ec41ad4c8d86b23232881c517283d0cfe033833ea1db072c9c2428580860a12875c1bf2a192076346881c87b300741ec434b83720d2a868c0e3221d36466c889e09c7b530471e4015810200524b6d4f312d910fe382843ea1131d2c3a48bdd0b9a29c283dc74919a141e618290eb0e5141ae37888cca0c7418c835847f1b291d4e6f684bd01a249e43a943b38df20ecc79550778df6227c29b94da9dfb3bf45dc505f9792263c5de4fb186163ec2334cbdd0cd22f826b4c7491ad141761c1837b163d40ee1dd8b589f9f12849004f2d87ba0d52775c119131d231e8fa88c7112d3a96626857b18c122ae1828b0a8eab1d5468788ab1dd526262f584a113112ce618592f2966f1bfc59b45e9a7be17a2054c0a9136526261858988966f1c043818b3687af1bbc59c40a981520f7c33285f107ae52fc010903a81531a2c38f8f7d078a02a2307c5190dad02a633283d70d16017c79685f101521d246128bf314361c4c2348b2d07723f3c6058ea516d63054185860e81531a2c78a80a8a0b737b4933504f84ce05e4754503b9d0e40e6a6583ea8767172c1d94fcf8b9618b46e683b387661d0a796c5f11e35359e81c84851acd39a60bc8fb487af0f5c345910487af0f5c7344d2597d606042e5835287af0f041eb8d250e3e3df2692c3d71e2a1c7c34283791a4a0f5c3428cd09a4b15fc34283df0be23c54332874b163e4f0c0fd919d0fce20c481d90c31bfa3f3a1ebc721078a0f5c1ef8f150e3e19947d585f10e922ca450d8375060a046481d920687af0f141eb93a88e4747d427f893e87af199478a83df0d0a1c8c38985f11e5a07ec827919d0fce20c430e842d07ae009c8618a35145e3494647504f93e60f5c81dc42d0c39181ea6e81190c0e1f9a59cc6f50b962ce48195025aa8a47e439f50158e962d62800c4450c393fa61fa9172997b1d2465e4fcf97421a145e74f159e2a0f047344fafa9f2474436684ba9e2b3c544d94f979fc243dc1088525215d3d8e38b8f3f87120d9278acf151e7e3d8c02d866507be1c5c7a9822904220f0c7344f6387be17c4332861c9e7f3cfc4d94f538be24df420d934e9e7f0f7c796c665278539a63a58e688d0f1c5c304874105b20db233ac74b0d0e19d45f04795829a1e520a8c51f02a11c76223871c9e37112430e4e698d1639a278ac71f03621a2c7be496f84ce3ed44b786a29df70b5495f4ee194ee) (q (ReplayFast.packedGroup 6 0x14092838f0666381c779813515ae44721c7c005066a2c7c5d14335800a36fc10585f31a3204944e3898a865f3ddca8f8dee847b05e478441c38c521d345bb415b865e0016002833507820e3c65b82f90d2215046fd8cb702b64cb422c81c3025a033434882f900be11d472d832d1eca101480f41c387ae08f468c84b717f21bc4795818d017a14020adcba3096a070c0ad8668871f001419a8cb707820be41c786970a83263427f9122871f0e3c3058541261a172c15e83d71b7616ca2a0c12d0a82461a1c7c60b0be642fc1c790bf0d2e42348f6438f8cfe36ea0adc74920b90016002815a830f08c40234005a65a0e3c1b78187000a19fc02f832d825a38e4a1380cd065a2f8c0348bd0865b04b4a1380cd025a38e48be9343228a1d3442c8ee919122d343f5883a800b033434882f9265a3f4402f832d1ca2470464e823300090cb61b78fd10aee18fa0c3c5cb261a0e3c8e191e30d2e0cb455c861f0a461bbc0c351e38b962fe43788e510b6613a428086d519c5470e1968dbe9ecb2c845f18bd108ca1e1a5bbcbdb17be29cc5908be317a22d6c5f485091ec9056e1c791c302b62ddc3148f4b23c629cc5908be317a22d6c3ab8f6584023d928f1c38f2386056c5bb874d0c51470e1c7815b06de2ddc334d44f0cd112d6a6c84b50b2a1bd421585430d6a3a9c140400582ce00120adc32d02b536ee34b926a82b70e3c17c8dbf025a478c8f48697223a187c21683d90dea1bbc6dd91c3046203ac0ad810b10ba381c041804082b7056c02351e99b7e2e8e0968ba2a3c7536437a918aa3c319948f680a897df033c06883e717dd475e7588dfa830f061c1a951d5a61a40ec81086c721d1474e2fc86c723a64f1c21285249f171b1c7c5893527ce09d48f242c388d21c4c161465b8e264f9c1ed865aa32733a456844cd94e62f7c5908b5b099a2f9a161c5cb0c5a0b0c1aa4f558a363d5271ccbdf1c724bc48c94fe98e2e3fa28e6cd5f0c4545165ad874d173518a66448c6d1736315c6428b4d0c5214148a2462994862e6c7748b4d0c5231ea83ad0d320e9070e02f80cd03861d345ef8be317a201a45e241c398ae321421c81c29de7049409885cb261a244c31184d11de60a842db86f1038e1d0a56bc42d03863df43a68be317a22b5c5e241c3948631b45cd8ee918ae2d3463d81c31851470e52e8a6313ca29cc5408a8b15262a5c1e881c3a18a05e40e150bda9ae1b5272dce5b21792c7e2e58b1f0b6a1bc45fc4f3580be396c79a4f658616155279ac0cd0d1e389c8e08f3503363d928c9cc83190a31fc9d79193190538e65a18c83172638e454e51c1947e28c451480691479346635a86af0d9e4afa5fcc5cb17f1264e4e888d712b224044c98d19137d2e8e5d185418e9a1502828cfaf083a474225ad051096946ce5458c2d012a28a28a2c30b2289461e5398b2117c62edc5ad875717b62f9c3838988974729cc5078b21176e2f445ad8bdb17462f9a864d1b31c7136263a68be28a83322c61f8b4d18da2a9c5218c7b17462e6a25ac6f10dde36242a086b508aa12d49b450518de21bbc6c485412a4e3a9c47290508eff1dfc10d87409fdf0fdc3044281850243247f74dbba19236ec3a04d89803e1bbc8ce91c1230e1ac46c48744a383007c00e86cf0d9a0a0425d86b481d706440e380ea9b13432416983f7006636228dac74d154d46b65538e338e9a29ca39bce331e91074636787370e7207428d2c1c70e89399e4978e669abf227c6af519d8e6e5444357519b803200b422b8d86837b06f42bd857f1815424684891970df600cc8525197a12200d4853918c8f2737942ed85cb20760fcc92482a08b431d243a58be1179e16843c98bc2a0972f0c2bd8bcea09310ec93650158e92405231fc12d0c7e12ca6b9c1790b5133a63638713126a0f6c3a04b1faa6a49e2334c4b30e9619a43a48b588cd32cdc3a48b1f17b22f843348bcf061614242f193cc8c7f1d24370874b09361994334863f0b9624d233fc5cb0d4e19fc6749204846b034c11a41d183a218c26b7c53d24ba1bc4a104187830e16d26b6cd6d1ade35ca12ad1d504aa11426b6d0491ada120c8255195a8e63aaa6b7c48908f635ba365c5f90d964afc35a51939726099c54e425588ae1bbc12a514f98aa453c5bf51918bfe095612a899a9cbb03b42b84e5b9cb63974627518d8d6a414683886ae9cbb10d421c8c369cb710dc21c8c2c9c8f240413389589af311cc9b9926f01a607da6b9cd7308fe414264cd44525ae1a7a4cdc4af0d69262e34b91ec915313b428045718ae2262c6bc88a8800b001464c475b8eb64eac23f899b0006396c0cd8e469cb7396c23f8e5c9ae317e46b8518b8d2e187a8c2c03108ad0fc61f88aa4a2ff00047b4515da2ba410a6cad51f08fa53e269acd3708f634d2122d0451b2a09147f3517ba15a19044db507185aa0a027efc6b10d6602248484fb78d8e53e27bbcf7720e2349c1208f929eef3edc7ef8f76a01b016422b4d5b8c3645ea69dd00d1a7608fc1228d5a9a7734ec12b8fb69fab3f5469d4d51a012401c23f8d50a2fb31ac6418069190d45eea0d8456a2f3430c5484fd59faa11fc7ed5177859a37e21f8ca8b07e22a727b7c25704a209147b75175a66239028b9c0df03ad22a64c588a8a2df15dc2448483202e09347ce516389da177a8aed3bb1ad5) (ReplayFast.packedGroup 6 0x133c53d48e398262fec50c489b91362e1452f8b6f13ee2e040ff8f72913715f45b48b5d02862d8a3c9c71f0d2e534c2768501017e03b411980468c9b089438f8caf0772193434b46d7860e2c2a32aca5328a20cba326cb2d0669175e722831f1d862cca22ccaa915d50fee9ea905487d32bac4f68a5315ca2b7c21a83e907660f5c7aa8af327b620bc41184ce87d32b9457b83e927aa009a1f8ca150afa28aa1f4ca531d6e41521d7c7150bae3d549c48318870b09e472b91d10d9212ea1b3c1c901a908960968225195e365425a858c86a31c7c3a587491efa15fc5e14287a9e63f4414383cc86673984449882b0e921d2c5e78fed17850c361498e28850f3ebc13f83ea844b04b4107c71f1b7d082e92883a706162ad209ac71f009904c63328caf015104966168095151501361e483bb000a013409281c1029a04a644b85cf0b1e1952092c04d000a47541e38005061a082c0268717025208941078135024a04c41b39086841f082c09491ab009a0014186820f0c9a0a1c1f48129009a0014186820b2356083c3268717070a08941438367028a05a2143c5190a2e0a1c56b83fa850f0a1c36b4225841604a48d58005009a190c199820f870a0f049b3835102d104a600283c1070a0c347f4819104161c5c1b283f3257e04a409a804d22d605540ac831323a60be47be820f08b234ec3a68f7a841f513c69d4129800a0e1438b8313041601341868129041e0d9c6fd8525044a00648dc4225809a04a456880050782082c1c2830d0e2e0c4c10783671bf61494602805325962774474836507e64afc7f4819108d20f8411243678be22d6c30e420f809a04a42ca8d6e8253082c0268005061a04a4107802b00322834948937a841f1a640268005061a0e148b5871706ca0c4c09491d304160fcc95f83c11fd21b5c1078b5b24123b8c39e81910bbe05748a0822585f23df43ad8cbd1bce1162094c20b044a00ac00c80b9018e4dec0948500844b001410591d70e2e39d434c420b800a01348ea8005070a0f1c1b38d7f061a01344f48135024a082c1e082f90d3208940418021008223e44808f6b11c50896026800513d204d41c2830d044a04941e3820b06ce1a64234822b1afe0f0417c8fe90e2e0ebc84880d51abe017c04e83e11cba04342bb9141008229c41f84367800a0c341c2804d13d204d409283c704160f048b5815505f21a64023420b8e2e17c48ea91cc809b37f4002804d1e06001402683671fa200140268367070a0f1c1868fe913d249e409a8225041645b41e0871702b2191c29082f9019a1a443c9867f08aa3a740208a711e690d9e4f4813507821c5c1b383510e8251d450b889a86cf0e1418683670c8e285ca48420b809a001438b898d10fe082ca3a8740931b001402689e9044a04948c581f383e6244c062822e809b00141e08385078e0be438b830d06d201340aa869713190136002830d070a1c5c1b483c1078e264c348804d05f23f440ae898c809b00141e389e9132637ec3488a25070a0f0417c8717062614948dc804d1319264e0028993061a1c5c1c28313078e27a4105820f163e1e4a4c9c005061a1c5c1c28313078e27a4105820f163e28941e08b5b0d2e27a4107820b078e3dfc4898d8713252d6e30c8d5e963f53cc8cb4a25800a27a45128ad780b65252512ca25000a0e1418689e9078e1c5c1b283f31fd24dec01594950c625072512c00513d20f1c8eb87171cea0a1e09480b9018e1402140c281050d288e0438083017203145d34a0d805200b429243e99bf60fa24c9c97313252786a79860e8fd70fd46d746f38bba18c4334c3f30e8515be83e8ed70add15ae506856a8cc7078c69b82371aad00161dd8004899b3d145f48f45099916362f987130d8e163232dd51b0cb50e4e1c98e408cb75514359463f976e2f9c2508bda8c53111488e460f8d9e1b3406a43358e261b1c19a86d88bd319f463d4005879200122d0c3e5169115d611c8f168a8349942a0433189420cc22a0c7150a36175c8b8874305b61b5464884f50ae913361758a72896b1b1c44b4405874e491c132838f892e4742002cdfd00090ca628a83d71df900161e3800485870ca4511850914490af67c5812c800b0f0417c80050e2611a41c7812d0efe10141d9930d0b9640cc161835506a61ae41e781c707c23cac2db84d109a60af434c809d099a17a402091b4857b1bd415e8622880b0be41c7812d0e261dfc075840508b32a9c5cd8a4319162fa463d826702f20b9c78c4405825a38cc09682f905d61d345078b5b17ce10145ed438f8e2617e43638ce923260e3c8bd8662880b099c0bc8f18871f24d436385f90d32196a19ad0ad07150cc699785e70c6d0cb66c48c88800b0f1c00243298a0e141451543258e9a2c8212bc749166507463a48b90800b0f0400286f303a21a4417c86f92a0e0c9419489e083a3001419481d084ab183c19841d18dee462a0e1ca93012a30c20adc2311b2a079a002c3c1000a056c7e883350386033434882f90b9605640b1805f163e19fc58289eb065a403478790631992095ca3b41c3981e056e0ad83330009056e0028135066a056c09681c282b700140988125026a056c19a838f261242448c8847504aa017c34882f91a3a13fc84b857102b207447ef951f13c10e3e68e8e9d08a23cd433485a11de10cd61e08335025a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102199ca8314c2160c544432980021c4c1dc871f009a0744303820106660ca444d80eb0e922afc57289ed012a05e464e8dc286671c7c026874915ca27b4575809508764cd2000c3330e3e07e434883b903a20fe41018f9b0e923d0c6fe86ff0b9a224c7308577037a534c10e8c9d0f8e117c1438df11d723c246948f050002066c7d08a1f086e192a37fca5b153e2984185842686671c7c0fc8691009a0ee40e883330c0e0804a6985951e86117c64e8f091be21d240cd89ec8c0f1d2452943338e3e07e4348804d0e921b841998abf156a2c04575884f0616178c1f88533a3ea2bca1f4c20512610cce5298ab516021c648d741d183f20ccc1f48533036243a41dc81d1060e1d2454d8c81186a28ec6308b6718dd14ce0fc83e906661c7c02683b903a21d2454d8c81186a28ec5a087192442099c04a91a287e315ec28293cc866707e41f483b906661c7c1f8832913710fc60fc871f0d221d240fc8a9b186a28ec0ff8095193a37c2199c3f103620ccc3a48a3b18c2181c62643f18a661b1c44b83f08a670fc48fa83cf0e922a6c5c88b4118fa07fc18387e110750fc63a48b4115363a941f843e98e3e01343a48afc866727ec5bd8b830af60cba18bc20314a50c4697493a6855310dc02f4287a1ea05842a14277aa56429a11dc58f0bbd07e609a8311142207e2112c30f270e4a420fcc6ff07960a1c2f886ff0c4608941888a2306661c740178e87088e263413b8193135614cc0fc822910c21c6c83b831708d2177c46682a90e7a36cc11d8cbc84ef17c431184471d0e09dc1f444c1898215eca3446ff862204d4508875306221bfc4c7c71f0e9644942be8f7c8dff0c4409a81311cc2224c873898f0e921d2c53886ff2029263e14385f10c460894143871b0ea60c3c948954107da0c4417c871d0a6608a46d98f76919344e428a927511921c724c6d1390a2a26aa3a9c311026a2844199c33306220d42199c2870be2188c6fe8311026210b419946ffa9022b4a25bc74d28990a1e25b9137050d12de09a8311041e0a1c11283bf0dfe12dc3a4874b0ea620a44c748e591ca3b823a9c74917ca1d2c37090150eae2b4c2e4cc4117c1154e911873e896f40ec6f283f324450dfe2e484b711e10a1e2a9898d0622089409a858b0b2a0a1c512837f0ea61d245f2874b142928ae1c08ace944b0a1c11285db21d2051250cc383296524261c183811211154e112828721d2176c4c685530aee0c4409a81450e922f943a586e1142b40542ef9125176a2b4c5f08bd9060e16f428485eb1f9d154e112828721d2263418881310b2a398444888350e3e1d243a586e11efa177c8928be117b216f42a941458e2e0c3c1f693670d0e18240a282d51ab90a1e1128717131a0c4409a94f3019617cc227844710c21bec6e685330d56414413c8286931b04d41888a11062250ec1888dfd289e04d41888dfd0262285438085050e52224c415874b131928563a58ac9065e281a508c749141b1d2c1c08ad28f2b513c3a48cbd0e962f0c1978ad28dff231c2e78c910f290dfe38086ff203a0dfc578498d8a5614b47c28119140210d450141f38dde1bdc1b2898d028a07ca357c5ab0d5d27de35785ab0e8d27a60f186631a45263637a8cb88623089418881b107c624044f488f88ea7416c9339275083a1d4a47cc74903790c461e2831087d307e438e431187860c442f8898d11f2089438f83b9294e07e46f083e90e3a44723aad4611cc90fa6188898d0b4208942ed84fb1bc24c7c47c90e90be20ee40c881b119aa04d4073871b0e3e4f0c88e86431a9643046af830304761d244fb83e8847701e49d5823b0ea927de50d8a2f19ce278a4f4ca4b29a50c464c688f9044a0f8c38b8cd5059e28ca13bc2771b8d07e618881f8932705342c78d9c931b35dc11249018712104247cc0cb195e1c7c32a8696844b04d43ff822491d34bac0de44598e9215dc544857b25d62a42112c22508b204b245bc57725d622da44dc74915ed089622c822507961c7c09a8397195e365406582f921ea26a22ebc74915d511661e28225844a04d43ff432f82324cfc7658728844b0cbc09a81310e9208945998ab513e6046437083af0e52224c873882b0bad0ebe599857f165108961978749075e089409a845915d630ac1e18a2718a62a24910809503fe1f943eb829b04ce0ee45be44598e060cbc3a481350262226c572845915be1ca4449882b27b637f457948e38b1e3e0a44dc225075e1d2444d87030262545c3f4889d0e5215fc6128225065e1d2444d81310e06545c3f4889d0e521f7c869857f0aee2fcc0de8fd1182a50d4283907f02f22daa2c6c5070b19226e09a813113da0f0c4f183f10afe286a3afc75f0e511ffe3a4879387020dec55a458d82325054a8b43af8e3e32bc34b80cb065e43049e88d950be6089409a858d126a1b641d78cb08cab11a436387130db240cc9b4464d8ffe1f921f8c7031fe64882197c22507860cbc1b783f10b2a195c87a81550a850fc61b794d30b2a2cb48ca432fa2aa2cb438f911d02621d243c986e10b2a089464e94d309da14040769533021a04d43268655065e02fc2de93dd0a6e10b4389832907724d8444d824922960fc400087e5266630ba197c729065e224c7458a5a8cab2cb432a43f1a2961f94411857d11c60fc40a18509174a28421f8cbed07e2) (ReplayFast.packedGroup 6 0x1f841098a5515822be40c8820102f21a647844555a9ce085412b8ec7149a0854a7382570c06017c04e855528c6046421c82031495155610a94e704ae516c3a6821529ce095c596948920da506428485950bbe16f4a2d86030d32027402f82030aaa0f7c21b861310b222dc84f4555965a165414586a1214215545f14a4d842a539c12b8a4c949f0be45234a4d8c06084c10182f9099a291a525d0370c25291e04e86991f2929161be8a729467314408c8a3e94574204a604a23951604644f249db8d8e0e2a4dcc2032279090e07b8242862f080418b4977840608045284555860e1552497c003125e0a4c73c424b84963dbc4bb8d168497092c11c82511a5d24c60bc8af8922b05e48a448b782f24f820a0c2050281199e58486671605206e2bc93ec8fff14142bc92388ffb014c8a046f3a15a0c2426c46338e2e18ca21dd14109b108563fe80c50172020c00c808700561bcc78a871f0c06085440d87ff05f610ea40dcc0323360aa23ffc38111b11ff64dc82578bb62ff2053c59504ae029a3f0c3e31bc912ae25581f68de704d437946a18dae1c6c35046f387862842350c5fb269e08a46d54681870628aa33cc5db0e2e1bca189c313006912be06982db1d290a9e37f8443095e0a9c26c463387da34222f7c0871b45175e1a89137075e175c301805f0afe50ea2ebc35107960ebc2eb83510e3e180c34c868120860f241cb45d786a20ebc17c84c5032e1c7c30186990d0217741e4839704263d7c80890451f36038c0dc81d50f5e1dbc1268cc11ad6467c70e450d8d721ac2254c6f10951142e1cf88b288b312c40c085b687e313fc27e8980875f0f141a8439f80663be21a8c9310ffe001215ec60f0cf1095e258905a814f16547ac905a800b1c7c00280a6841738043198e2a814f1a041058257060a029c096869b057a1d243a583bd14e208142138be1168a3ccc1d593e6857b082c12b83050e06029c0968a15073e1d243a5867f17b20d443a98509079a0af42ca8be10bc6147487f87e9085a3914086854286a31d2c3a48bc306a20cba1cfc0a71979095e053907a8417445c053c681014d081e301805e814f1c7c00280a683fb1ff492540a787860ee43a4820b014e0ee450a820b04ae2cb4301805f0e920e7c9d685e5098a245c5298af328a2245455f8e611e42099c1858893040e07f4442886b0a16143428486a11036492a1cfd3ad148a2ab42be845884af0ee4105839f07e23bfc12b832f0e920eba1f8c39f04163bfc511439f841617942f7839f0bae1c0c3a48abf07e22bca2f7c74915691166394889310b639521f8c30b07e10e7e97585771465082e1e1820a866b0e7c391420b88b2180c1058335165a017c2f78749154517be2e68749112631a42be8e60866b285438f860307722cb433f85ef0e9229844f18a91152a05e4a69859500be117c19a857d0d1e3cea2f7c6030b9a08143a48893115639842138335221e3192105c4590f3e2cb4105874928a1082e50a83b90cfe2cb49d68e6111261fc4420874913b62afc55a8af315ee14240bc85ef0b52082c2f087e088b322dc52384590e922a2419789e2948f17343a488930dc21ca4474c57711d122de45b8a338c061d247308aeb11264cec02f4a158c061c7c0268a14828305047204a158e962854154871f072e084c3a4812d131a32dc88b8be10d22385a455c30711552896596945094471d244f94a1f8f3a184a50cc8310185285615489fb8786084a4edc74913d91f8624b82650d690aa63f081f909660aa43f089b98e3e013450849558bb61c5c307873f26ce174c6d742a985521f8476f449b84020a6a154c71f009a0aa424d87490e96255478a87e1077a29c456985cd1126263c730449b855225543f087490e963c54370849b087a513a154c74b055113e62fc89aa8553255478a87e103f21d245698203202a0aa427c49558e9625524cdc59b0ae525564aa87e11db125563a58954931b41347c5495592aa1a040fc898d04061c643f2885f0552184a4c6c7e10e3e01343a48ad292ab1f8488b49318e3e0012468c43709f10e8e3f783a28fc31f84466c3e319aa240444dc2cf078637e241dc5951b42304232bc14d0b1e195a3e6c3810f991f8638f80050ffe00023e6c37b15611e7630182a88ea71d2c892471986e644820a8c03102a11bfe2ff899a8daf145c3e646078d8a01322c1c3e31ec501a633d806887bf286475942438366090a199d0791ae900060fc83df078a0002194d03f0e7d07462fc951f0d61029e1018eff0dae4b9a020c57f065d00061e181d100020f8c66a86b9036237941dc871701d60ca438f81f9267a16f427d82030e921b8419986070efe01042c188d112aa26f2020c6910c12453402080bf014d181e0e8800107c6335435c81b11bca0ee438b80eb065207e4101871f22ca1a441c48f9a86672a4454a89e314c20ccc2848ba509f21e7472643298e3e01340fc832922ca1a4437f82010c0d1bfe784874915ee27b4325c179157d0ca63cf85e5065208041c9917504ce2aec2508abc865329344ed8a4f14a237fc523400187723a8400083290b0707e438f81d104061d243708583165a192c2e688931cc2327402f86990afa37c46178095145d192e5308a91221e39322c1c1f903a21c7c3a48203066617344498e61037a47d444b83e7001a2d9464e843b8d32)) (q (ReplayFast.packedGroup 6 0xdd459446d1a2862daa2c6c58d1829197e1dc8b6a870f17c4346870d269e344406982d908e23b0211ec38715be08f41dd8b6a870f08f45b5838707722eaa1c3c65f14fe539c18d83868cbf08f41de8b6a89330dc491082e71ee908f6385823d24e22eaa11ed4e71652181c56f83990e16017c1b89439070e1a3453f8c21079627c450d823d0fda424c87394dd17fd0e1e5948adf0e16017c91081ff05ce50e43f286650d1a1f048398c208447088c3038ada8447302c1118b270e92539c60642239816126453c8acf0446301c117c67305d608847ba92208447017c568822315621c6c1c3822e84472aec56d8ad10e3617c455e86d10d8e1264578830f07da0f84948865f04460efc6e58f9895e329e455e86c71812302c568807916c22b5e17588f28933302c1e1849895a32b4453c8c0b15762c8c606874d17420f0456d932106de0bac55e86c7181223cc1dc8b6095772aec6054ad198162b4455dc68d15752b4660585f1157a1874a5f8749181a1c347838f5290ab080c9e787d50fc621549ac86e91a0d2b3e03c8373164d2af6605805f1a722aee3a48c0c91e707fc4794ab1826a3032257c2d7095d027e04f8bdd05d629b2554cd1b1f1e120c7c94a9f89fe11a45968631196a2d2416b906a950701e453dcb2b06e62b8253bc20d041200d252fc0792719294618a83b6949735d47f58c1a948f019c04084dd225926a6386868d0e590f6e23e83da8497092c4d44a0d875e04b2501c55f07c10a9e10482a714ae2d7a4dac04d156d264e08c81790cb23ab492349839bfa27ac5a38b2b0cee37f459d846507860f1c1cb938d0d2e40f24bdc98308e1256631b8f6d1c89158e2b1855f215d02ae6d495271d4e02aa493c0bf017a0fda484c6412589233673583bb24f20f0488546638f16201c2a884e31a7e1f22189ca17215d078e18981e3119a08dc331854b19992336691854b1995078e0f1824d04824e62464c0cf22550c4e189854b1d6a373c6674815a54a0b3489547bb9ce643642ea860e83e707cc88c8bce8e4f3534801847f1ffd18ce363860487b743641ed9134892b285c52c448fa2de0c4c1efc47b1aa90e6e8538d74870b006c8c243138cc63e3a0a8c70b02a23fba11eca1b18422ca45b5839b182907ce177911e83d7213c74190d882a303442ea883a829b1d3450140b59f82138c7e340798c0e01e446694e7016904a672389d0816b2424a9c8920813f0b9c870407980f2539c0264079813e0f2c1b7815100f2163c0a685cf0252543c8774079a9ce02d44e4815112f601e4189836f0cae07cc3dd85790bb6375c8ea81eb0c620f7c21a93db105e20cc508874d228a20543f48e2115aa19641298251092907ce03c94e7016a0c4c2f8809f0b2a232474385fd047a08941ef80330bee0e1421687270287249c0a1415180f2539c05a831306de07cc2c7814d1326162c0a88e6502d907ce05a94e70c661eec340897b1392119403c8313013e0dbc32b86970ce207cc216848e8c6701e4a7380b50626027c34b8633297e40e2189c959136907cea5f83130c4a1874a48820d03e52726a43948a907742f489a47bba90a518a11ec23d29610c4e30e85f506251a06340949317c5195e5068ebe80bb0174311463f8a76111c52b43138c3a1894377820d062518ce106844f223917de2fb82090c450fee37a8e870d5505162ed905f02890fae611857918a10e0e2598fba816b0f0c04fc09f016a284211ec383295d08962ca83eb0d56111c29d40b583ea2ff204fc25729ce027c1ef80b5226e518c6fe948b099a3afc112903b0d7225ec9ed882f0eba1a2436f4225a9ce095c05a913728c6027c1ef8dfd291608f41fd897b27b610d441788230992125c725822487f7095ca738ebf016a44dca31809f1bfa522c3a68a4b17c5027e12b80b51bfa539ca45913728c608f41df89c9149a25eca588727013e15e4810883b1d7e1a5c1fd842d0c3a18947f0891287f7009c417874d228a21bc1938be2825f04bc2249494816b0dbc32b80b485574f6c21a83fa844b1c9c1ef863f09420df457c40b584ae08f41b780b523aa0f340f5c30f07da18cc11291650f7502d612b823d29ce0dbc05a8ecd10760f7c04a8ebf099a0be44bd8697193a1a2470a40b5a9ce1c5c34b83cd10ee0fb482f863326ce0b6405a414f9e820bd4a6c40b5829e1a5c05a81eb06c908f611e8a51042601e4a738aff00f20dbc54e81ff0d32321415582eb1bf2291a11eca51042601e438b87e107720f1407594e715fe2a7434a80cd18e22e4c51e81ff0479294603c94e71369293627f895494972eb45db846522752916942951b08ea10942d949c98cf23f424dacaff06fa2f7a4bdd4b715c20df45d6495987060e04566487790ee17dc78d48d7845229da45bd46b21e22724a3a86f70c8607aa43bd00114ae21da2aac5150aa920ee5228a548e5f21bc19346a1889244722aad29b26310b2602d8034847f0b24a23861c845f1a34397405d80ba244a0a7c22f142e053a10ac445089a218203cd4e7009a01e2100c23f205901e6a7382150c060dbc1008085003200a4041892119ca080c1be897b077225641e288d700f2043409c86592272534c3ef89bf107616f48698179219a26d2100d4e7042a08042aa83c52855155610083cb1499080610a94e70aaa50ac301805f0d0627bc2ed83c30772) (q (ReplayFast.packedGroup 6 0x1d44a0581970336166c2b78f0c83cf079c783438f8e1644d48f2874086db01e41d787cc867f084c17c8f94865b15ec2bf822285d315e49d042d58e9a31b2136c3c31ef9093e2958749144d02ee05d86bb1dd107f64078bf683433a04584417593c21b5205dc12d17ce2d2c1e88b98814f06dc40b4003865a0f0c001408f85d648840ff864c80070f1451f804d1606000c63f9449014e321c0478c5115a240a2047c0a7190e01340018c7f1542023c5a38b03060a308c0d08c6702ea31d405d83b9172906866ed85bf182105d6384850904da5022053c04d000631fca24808f168e2c0c18283c5014e30e40ba81a120da31d20d0c3c5154228fc0268b03011e2d1c182800318fe51240538c3902ea02541dc8b9502f2534c2ca8c9d08be084c6e140a787722e54026800318fe51240478b4716060c141e28a3f03fa029c63a8179049e0c840d087e70a121ea42c48c66849f28fc0868c2329a61654a4a826d1266117c347849f1ba9029e0fe83b9078a029a0d0c3210fbe1f9c86987a90b5206940d08497011613620fec04d000631fca24808f168e2c0c18283c51396314451983210fce20c433f833518ea319c1f590da833b0434a9990f5292905d62628c51146623f419090370fce1844084c8310a5d000e1dc81fd190e17cc0ce8c751bfa319c28483c5147e023c5a3804d16062a845ca8179021230e486f80950006534c2de85a502ea210a001cc75147e2e540bc850916063144519925b00061e943d18d1d1cca20b486980f921b616942a48db682130f140fe8c871bfa319c0478b47009a2c0c1b98108842b0a4492d41fd833a31d40478b47009a2c0c1e28a3f15420ee45ca81791f6205d43f9419d91c641b4628808f168e0134581830515420f1451f8c6707d607fc64b41758fc6488205dcaa104ce2c0c18285150bca512495587f310da07f47d8408f878a02ec03c83b9172a023c0268b0307862a8451f8c39012a452c3f387a9034a0f8c6f2817918e902ee03c83b9009a2c0c1e18389147e0434519953329b244bc51582dc811f01341e183b9172a2c0c183817518fe023c51f8079232251248a387df0fde02ec1328d7f1d520e840b98179079e31d47ad86f10df23cfa05dc08f07722e5403c819d18ea093c2e280bb096205cc90e86f70dde1acc89f83cf28ea0db20cec3b9172a01e48a387df21a6023c51f8179033a1ad424b85a70b7a4cf20cec07907722e5451f8179227e0f3c8a387df21a61fa4183808f0bc21bdc1c493d7298e319c32d921d0a123ca42d2854f0dd905d60478a3f07722e5403c89cb0be6013458181750212319ca36819d0196129c0fd8a7718ea1bfc0bc8390833b01e44e5842d089211146288a3309b6306463a4109947e0674216844918a20fac084419d947e032c25381fb18ea451c0bc85090fbe3aa4869817784ca0e3c2d441758772023c8c88aa1147e2e5403c89cb160607fca4087df0fde05d4132916d1d5247140b9817918ea129c7ad82150de20f3c79f417580f22a8458194810fbe434c0ff85f31396474405d849718ea05e44c985a918a2140c28490e324aa319c7f08a74811f0ee45ca8c8707862a841338a3f07822c0c66c82d500f223cc0ff948128ba0b841748ea90fca1f7c2f285ed02e605e40ba81770fae21bc3f78c7f18ea0a6c3518b0512de022c047819d092e523c26c833f0b7211347fc93071cf50b561f18cd50e2e0b543044ad18872308a567c4d1211a048475384512a4e4d5c9394abd81be1d4255dc61b08a12ab632182d925b12a7e4fa81191669078e0f18f7694ff2b9c0ff8a8494f70e045564a2386e60dec57a4a1b8b5e54424f8c417098e0d0498b8098930b13b46c746678cce2bfa497c92f1ccd0cf603f91e686773e0419d833c92272d341d78b4091d3244c30e489d8b3e43aa390c19b1c391b465118a5488431b44210820314a91b462108a9c8c531c7c31481f88b1b1d24103423d847a0f04298858d0cbf01e41c08a7a8b1b14c411e83c11f5514c61b792e4847b08f43a68206847b01e460f836f25ca2eb2103c23d1efa081c1e28a1a840f08f4103804d15bd081e298858d13e208f46148b2d04463df410387df0fd2434c44e8e610aee3f44a698c150b7a14242d281790cbd081e11e89f11852081c7be82a903f6451c32f458d847a30a410382a903f63c5459490c70fca208c02f8665015247b421685f317e63df41e183b914fe428c68c4531847a30a410382a903f627c45ff811906461f9c4188eeb044614c43328f1501522ca402f85f323da49ac21692150b1914c611e8c29040e0aa40fd89f102320c8c3f388311dd6088c197857723ea3f4438a85cf079e30547be93890da1081e39088e9047a30a43908bff040e30743328f15026214c40544721840e307411e8c29089247841038c1d0e420f3c0cb89f1047a30a44c286e11efa2aec1dc825516d604346d685771c92386410e8a9f0d2d2aee22491ed047a459434b4721840e30744f88197047a2aec2f987210892495425381fb182a3df41dc86d08e432aec1038c1d047a30a45ff88e90cca3c540988531a3da2ca40fd842d060a1c8429848e993e208f44748c28957727c411e8c2901522aec474cbff11d20cba55dc23d184a081c60e89f1032e09540868f7d07860ee453f8b6b1563099c53ccedb229527c611e8c2900f2) (ReplayFast.packedGroup 6 0x49e406a81370566029c7de40fd80423f0402c8fc5090603da078c0211f8201647e290f51a62120c87a8d31083a134405989331bea00847e089f90ed21ecc41e80f10a4e536a078c0591f8a02cc39285811d7a151c07c80fd1f8d0086078805901660c2497180210a6e152472481c081fb16741478f0c81e303c46fa80b3126503c620d80f91d7a03ec78681bb01e201647e284f7027e446c3d8828e80b302cc09481ed049a3efc02c85390836008485994db01fa1bcc90185f11c210936126801702c634c40f68df50072036403d8061025217742758f471f8e06e41648fc309be105c263846f1e1a0214236917307fa207c3bb82e10f050ff61fc8fc30166128c2cd82f5038e3ef41fe910b1f6511b606c803908de3c3404284c70372018400b87af0f5a1dbc96682e199fe0acc17080d508da3eca237c19b13e10b261648128849b0a2c05981631a6207b46fa8039025217747a38fc7037222841de819b1bfa3c34856908b01f6109420641ed802e02cc0b18d31262a07b47b882ad049a3eca16fcf231f8d07b600b80b3055e4c52094cfc10166058c69885dd1e8e3f1c0f68fbf00b224cc29c8df502b2163c2cc8ebd0aa2088c094848529b643046a593d11f9200b44728abb07760aa40c982df146107b67a385dd1f8e058c69880df1f8211fc01e807503da1d8a059c0b3035a37d207bd0f51a6102ce05981a91e1902ce7a3846f1a6200e406c80b31f7e065c00b88a50f621ebc88d876f0132131407b88a90bbd03de29c85dd29b63f1c0ac841b1d7a3f0407b87c888df02cc0638fbe816702cc06d8f46816702cc7e2846f1d7a058c021842d032e005c6988f470ad21ec43d787670ede27e404c93290a171314961446f88de02ce0598ebd0352142c233cf0d091227e43b487b3051f22947a340b3816615142a58fc10086065c2338099051e1dca233c4c7215a3f0a059c3c50086065c233880d0ee602cc04c8fc1098a1526275846b802e1402233c197051f1ecc2b48f468167105423d804308d6119ca7f8627016613947e18fcb1e8e228414580131f660a3c6498fac89af27e406c915a893f2f2c3368bc888df05647e2445380e205ba20cc2cb1be9070634c809d1f9104a669884d71bea13447e1849f090a3f2426e8419025226bc23741299a62036401c84c500b220243b7887901320a2c0cb819b1ab63c34466824a818f016400b90968043008402c90b30836114c6f983c1157204d41e392030d1a133417c8fb28043016420d90b30056021c01480c7004253cc8588fad1be611c47e4868d07820f1c1dd81c1025a04a227bc5450a9211c427b8fc68a5f005c8f5450b82aa34c226dc483093f46244fc445599ca142a203c8530f6e07521d8cb071e190e460cd859b05ea3c3216fc19b1e19096e0cf910929c9087e0ae8ebc802f035c07780e901da3ecc6fa8f471a6201ec01c8061002e3f2c1d8824d00ea3dc412d83b505be34ec2038fc126520e4430d821f0ede1a647d68acf056a3f0c26e877a880f005c7e580ef1f6603b469880e91bea0ec416f803901ae01d41da8d3b121219042c88696876b122424684831f7e3f240648fc08763005c7e58f4704b603bc7d980ed1a621da43d98f47080e45ca195c59d1e190b262c790ac84b706e40db8fc70e7a3ef20f6c66302b23af200bc1ed1f8a0fac0778fb3057603b4698806101d237d403d8f4701ae139c0dc877b102e1dbc3d680171ce2067c65d82e703a5005e7a381b901d237d403d80ed1a62139c0778fb3057607b47e280171f7e018470f876704b63f241649329049602e402b81591d7a0ec42a285570ab6230485780f1006a108c19592088763422c4f590ad084a18ec195cfc306561e3c14590f6859327e469841ed802e3efc0778fb3057603b4698806101d237d401c807b1e8e035c24493130ec607b47e384e70372205a0f6c0d701de03b40748df51e8e005c7df8d3100721224989824b0ed21ecc3b2876f0ece01847d980c1017e07b4786819b03660a144408099012e074c1a18e1f1f863eb4262828b07fa39c427285ab257e493c7de80571f820ec435687590846222c30e41ed8eca1dbc3b180171f7e03bc7d982bb01da34c403080e91bea00e403d8f4701ae07b486888171f7a06d475e81010592131c7e185af29fa06540cb888106c30ed47d642c9813602641478197258e3eb20f6c0bd017e02e427284e11f823f0c3189354802f03bc7d982bb01da34c403080e91bea00e403d8f4701ae0b247e084e508aa3f1424193130ec6201c86888171f7a06e40d981b51f8e3c3475e824b01da05c408080b9002e15142b3856108ce104c4594017820203b405e80b9194a32341b089dd113e07b485780170b5a285a22ac2c91f8213940778fb3057603b4698806101d237d403d8f4701ae11543bd876f04960e4602d803905be186c1c88dfb0516026c65d84c51ce214e455d44559e8e06e41f5c5dd1f8d0e4622a86c1098a275473842c981de3ecc15d80ed01d237d403d8f47018202e420d8309217215141c891c90aba155c7e38ebd09ce230412580f1215e0b221c8c3090182106c85c80ef1f660aec07680e91bea01ec7a3839124263af41f584e11f86171c84643eb8a8a106c05c88c1049603c42b182c8872303b46988f470a8a03bc7d982bb00c203a46fa807b01ae02f47e384e70372)))) (q (q (ReplayFast.packedGroup 6 0x39c40088fbf008a3f1c0e7801709da203c7d680351f860b040078731010a020c78681af1c5a37d445384c72779003e01a8fc31f5a1a747df80171f6646ac7b8928f0f9e207c8c1800e802303dc7e381cf002e13b44078fad07d63f1401a8fc30102008473880df0022120c1da8fc11f960c2490982c10a8a421475e401181be0084738803b1f8e073c00b84ed101e3eb498987650ede00446fa819f012e220414591771f6500463b291010ec61f143b380df004239c401d8061039e005c276880f1f5a0f3c01a8fc30106449c4998761130a1cc414581971f964c6c1598fb3117a0cf4138928f002206cc8db404fa42605b2024d19f1a6100d601a8049009e0b7a024c0491bea3d1c0108e71033e07047df8045006a04fc26280b51a624ca426b404f9e8e06e40248df5004239c406d8035215a15142ae825b1d790126269813e807f166c2614035804200fc6fa828f009201bc01a8fbf09aa093201ac0a3032e01bc21184f1006a3c340278fc7037e008473880f5007e37d47e291b10f0a1e5c0be859b11b5028e01f8df5051e012400b80a280df00fc6fa828f0092005c03780a389a6028a037c04f1f8e3f147e0828f004239c401a8f0d01ea065c063813a809f00fc6fa84d3004239c40278fbf09e600d4786803f1bea3f14037801f009212ec698859b09122c1c7a3406f809e3efc01f8df5002e028c0cb8f47004239c47e280351e1a03d48d8878900de073407d404f807e37d400b92df079648f201ac03f1bea134c01a8197110e0a3a01ac0ff0b62005c01f8df5009e3f1c2698fc5006a523444389331e8e34c41a48fbe806b005c01f8df509a6284c01a80a3193a006c47a403581fe005c01f8df5009e3f1c26984e91f8a02240c18f47037202bc25e828f0d360acc02480e5006a0a2c13a81db1cae3eb41379455025102be0108e71082610742118fbf1f8214a423d8547015d03fe00b803f1bea013c7e384d309d23f140108e7126d615cc25d8fbf1f82104c052c52908f60d7a027c4d3011216bc0e48a1b034e00c400f85ff21e60294307827a807f3f140108e71007e3d1c06d819f009e3f1c07f8f0d0b5e42347df852905a6356475e42d38b5e53f4167c3bf032903fe7a3804f1f8e0084738819f1f8a03d40d980fb039a01bc3c491b101fe3efc3d7908d0f323b12037c7b100dd013e14780211ce200fc7e2801701b606e40cf91d903aa131402787b11f7e44a44ef8fc109e21402166c0df01b634c4165d19f1be90b260108e71038a0ec47a3428f804205c2142d18900e9093620e842f0ae5087e0108e710a8a1574a748ebc83db00840b641c1802e04820aac4c7094904de0da80211ce2036c12d40b5804239c426981371bea1dc43b9876f00f6036c88d87b3114a3c3405a815d215a3af42a294e4816b177405a4149a9ca3af205acfc100ce008473880171f8e02d40dc806b0ef6527c1598ebd038a284a09fc4e908d503fe0108e71033203d47e280ff236234c409dc04f1f7d04de0108e71098a134c4ea8df480df005c50984e9004239c43cd91a700de3ecc41282cd0c7101be0108e7101ea06cc3cd817d0b36005c50981291f9603c47de82d300de3f0421190bb254217e4901406f836601f403384e500dd04a616782db1f6603c47de404f883a013c3ba40ff804239c407d80df1b020d0c7e38fbf242642347e0859b09062c1a07ec59b211903ee0108dbc81e3038c8c740c793be4f8c8d840b381e61f22035c5470aa2087c7e24059804239c40e681c91d7a3d1c78681990ad100860358fc10042016427580f10166304429d86f10df20f82059c0c71d7a03e40108fbf00b23f140aa8d31091202ca078c06b1f8213ac0788059018e3af40358fc108e215942ef40f18eca20140358fc109d6005c20980f11f9214040108fbf018e3af402c81551a6200f47e28489098a1104301909a81e30164010801f018e3af401680f90cca1cd447481c0818f04ec063852f1a61031e02c8452816702cc00b89f91bea03c498a40a7807a4c4a035c0211f7e01647e280b308f6029c293853b01fe01ac75e854b0e4a20e4403878b0cc653fc4448fc706563f0a035c0a70042016493a85271f7e3f1423d80b3002e3b5c7a38f0d02aa34c401e80df00ea1d943b488050f6601ac45284c50831029e0598017014e37d498a80c71d7a03e4078c3c71bed031e02c8fc500423efc23d854b1bfa088a053c0591f8a00847df847b08ba02cc0538ebd0a96088c2b685c70ba20bd47a380d91e19029e05380210116031c26c40a780b23f140108fbf08f602cc00b82cb1bea029c7e184c701e23af40aa8d31050a27e426d87630a8e200c7e3835d1e8e07341c840f1814e3f0c26e801701660b2c6fa80211f7e131c021841500b23f1423d854b23ba384c404880d0b36201485a883d088222242c28f0d06a203ec17a81490325029e00b80b3059637d422e80591f8a031c75e854b014e02d47a380d91e623c3206ccd971149031e02c8fc500423efc23d80b302aa34c44fc8763100e277c7e394fd08cd029e00b80b3059637d402c8fc500423efc23d854b23ba2034408883d0ed616144fc82a9235634c2010c0591f8a02cc00b80211f82019c4998df500f603c47e184dd01fa031c69889f901b2136c3b187690a8a151c2a587b31f8e3af427681cd1e8e46544528f0d010a) (ReplayFast.packedGroup 6 0x84c2108a4e807701341e58d87078a166c26284d9095a00ec2ec85af01aa06bc02287170091011617c812d099a0112024cdd707e61d0416c804902ae04ac4308686809336941b2404594be0e5c8ed8044807701341e28a5f07960be46c3859b098a00ec2da86f10e861cfc16d91a901aa0fd40968397099a01168038e0b1ea23b241218f1c8077060c26c84ad0796361c1e28197098a06140c080d5056600ec0268a5f05f21c4c38b8479025a0e5c0a984cd200e382c7648f51201e4024757807b01b6010c0da84e3226500ee3348352806b172c81982db0e85008617d893f23f9005e119871326c100561dc8a5e80230c1c6a2400f9d0a4aec70e8ffb20223c2c45140099e8e003c7df8009037200d47e180211ce200440aa8df48023013c008800f001206e401a8fc3004239c400a8fc1059a291c01d911b00cd005600a804f002200d47e1800909be06e4040801700b2157410f8ebd216a018c02480b6807700440108e71001e3efc0228009037200d47e182cd148e44a43b3807529fe00ec6984059a116109400f8031035601aa00ac015006a3f0c0078fbf082e00240108e711e1a167c4e687a1103e0d0426284c7086a37d45838d31110e0f2c0724015804239c40078fbf008a002401a8fc300b23c3407a81990b3e005408f4059801e3efc00481b9006a3f0c0108e7102aa37d403080df01c634c47d982ad00b10186027806f1d7a057400880211ce2003c7df8045006a3f0c00484df037216f40408d3100c22af489681970ece3b5c03a92150b664ca4290908a80df00440108e71001e3efc02280351f86002426f81b90102005c0798d59012e1f740cb8df50a8a15447e0908b0062007c212806b881a0ef40504067a6520574035814880b306ac897404981be0122027cfc5001e3efc01a8fc3004239c4004804f1e1a07b402c859b059e3b5a02ccfc500ce20e40108e71006a3f0c004800f1f7e013c78684df0a52105c00b81ed00de0d2c2c0884d08f6206402c406f838a16f401a85450a8e4a247e084eb211611dc21292930b66062a033c0351f86003c7df800909be105c00b88071006277c02cc4a30a163f02027c0f50332167c8d88015932a2732008c0170022151400a8d31007622c47e0403b80d6002200ac071002215140078fbf006a005424593291f9213ac23b86410c8a3f2c91883e1058e0b047de835b1f59005600780710022151415980211f7e002400b803b1f8213ac845802d01aa00540b4403b804239c402280ad00ea1d8c15980351f86137c00b922d0cc6189c75e8015007613bc0ba805e80773f2c35f8206802b00d47e181c522ae0b22008c0ad004239c40078fbf008a00d47e180111d7a0054698828f00763f04994828480770acc00b84eb0aba422c23b8223005a122c8fb8fc91f7a19041638fca802b004475e804f1f660acc0078fbf001216f401a80211ce2005407a8f0d010a071401d887b032a3f0490f822308f601ba00ac0111d7a013c7d990991ee202c4056800f1f7e00240dc80351f860084738801700b23eb415f82c103be3ef47e5801523521ecc04280831a1e075202cc0111d7a013c7d982b3001e3efc00480211ce2021c02c8fcb058e3ef40e5887b1f82019c063806f82ba3f12033c0211ce2065c0cf82a31be9016601a8fc30012137c0108e71001a071478681991139013e00b82b9056a0aec7de8fad1f96021c8d44011804239c4a72911b0f6202b41598009037200440eb400f8042003c87a81688077021400b82b301aa13bc7e582c705820d847de400fa1ea34c401d8f0d00c2003c01a8fc30012137c0dc8081157a04040e28085002e0acc06a84ef1f960aec16382c11f663ef47d691fb078a4b1a01dcd3101be00847388061001e00d47e1800909be06e4040859f139a1e443cb80b70f5a0acc0e9801187f20b948fd8fb2801f00847388197033e24cc6fa40099f8e0fac01a8fc3001213747e084e11f96003c7e280211ce2013c7df852903da07342b291cb2116242439980310a7e3f246008f1502a5003e7e28021009e3efc2438fc9121215940b6400980123f2c1f58fc5001e0ed4698801121ea3efa008c0091f960fac7e2800f076a34c47e3847b090e3f047e4919f121237d42a28565026e3af2007c0091f96003c7de81b71f8e00d47e18081004239c400b80671a6200ec06f931300221da415f87b300b229f2033c0091f96003c7de83eb1f8e008400b80a300ce01bc15f807714f9019e1f58fc700ce3f040318ebd0aca3f140108e712426422c7df853f0a5225fa051cfc707d6008406d80e31bea3ecc041800d00ef07340b6406f80123f2c0078fbd036e00d47e18081002e1dec40b876f0f5a01bc03b8df480df06dc0108e71033e32ec07881d305163ecc1fc8012802301840374009802237d40108e71033e036c0048fbf001e3ef416381b707d63f1c01a8fc3010205b49098fc100ce1d42037d0fd262500460048fbf224e0f2c4994009801e3ef416381b707d63f1401a8fc3010200847388529002234c403780090596025e263849280df00d47e1808107d63f140078fbd036e0b1c0088d31004239c48cf8df501b6131c8dd877a8023018424480df21fa029a007c3eb004205c40108e7107d63f140088fbf0a523f1c01a8fc3002e003c7e588bf0ec237d404284c7092603d4786400f8042)) (q (ReplayFast.packedGroup 6 0x39fc71d81a701de01d4203409b8b9640cc37892d30b65010e042932d0b961d1481d804720661bc47959283038e225c94485b32a361bbc89a804d0b3605fc0bd818d254a0b5c00d80310302017c068804309a63772021c3cd0d620a2c0968d750006131434780cd1fba39fc71d80ef109a1dbc0d380751976026c0218e8c834f082c7184181808e05fc67185cb20661bc42d986ef226a048405e417f8b9644d402680850e8a40ec02390330de23cac0e38897251216cc1f78a1301da4e020bec1c3146103be2e185c108c2139c8374085834e13bc7e88599009a06040d3817d010a19fc16885cb008e34ac7e885950a0204e456e953501de0074150817f05620f320c0c08502fa19fc02386a707663f441de81b30de2145483b86070b3239f40c041b3810a1a9c0be83b303661c2c37d41b3810a172c1dd817d077a011c3538fd11a5616547328044834f172c02380850d4e40ec81987450de23cac94186b0810b05f42e581a709fa064c3788f2b010a1d140e383ad24f102160d385cb09fa20ec0268fd1261a19e40be81631a56011c912813f05b2165456e8084834f05f40d3903309de064a0d3cfd10b961bc438585b3009a06560c58d74832700d436a9032831716546cf417d82fa1bc40c2417d82fa06160d48f2a82fb06a437c86f5006a172c3a18fd1008e16dc2a983bf09620f241e5817d124e41dca73816502b20da496c8181819601120bec5cb0b6e40cc01a84ef0aa612c42804175809a011ca1541498e9650a20a3c003163a2d3459d843f0bce3262072c351096503462689198817b1a5c30e404781a20f0c2e5933d07723f441e280bd1c6a0ca43a283e717e20f940c684ff01de03b401780e5250253e402340bd878a03441dc85cb028e02f427f8149126a03943164149828e172c27f83d7078a0ee405e82a11fa205242cc85951b7505262e58147017e03b444d8fd107864cf4023c3c10b321a3c1198213008d051e44d8fd101a20f0c2e5930d073a2fc44c08e730de201347958149019e0b640a386971fc236420a4c5cb01a24c341ce83c5027e0344280413f8cfe1b5209dccfd15c100f66628f66807300e401e8e2681a3172c1dc80d109d20f14150413789525342094c3230cb201e4586412592b62c2207fc355000503ee75d8c6281ef49540fc40f5898a0aa2078c5f12786031c7cb40e586664842058c07901621e7a071c125012a456206ec3051035031e9f7861e816b3cbc3908f5e81630dcc5a540af953e2ada056c5f50c45029e52590dc80b328a45188a2100b244c2051d0f722c232ca050c4211f3502161cb824a80ef01e44da407581b603747ab4005800a41ea037c8430fe61012002c075010a01bc1e1805b0be60014575807715ee141c0419397041e028468c8ab5092e4cf41f185bd0b46210c44a8e610af614ca02dc6c70b4224d4389805a81430cdc1e1806f00ea2c049cb815b0442083c1e28085157e01dc57b89ed02f2020c03a806f0be600145758d191fc219ac24b8193248e38fc78b88430c36225478885291cc101be041879f010a2afc03b8af720f6028455a806f13da05e405187f31f620f0c52940a38152001457588951cc215fc10340a1a0f602a40428abf000a2bac03b8af70a0e4cf40d885bd15e615ec7308893108216940bc83c513d901de83d83b900ea41ec1e18a5301421e7c03b81f9157e490c133806f13da2afc83d80a10f3e01dc054807503f207ec572800515d6294c8658095053638243ea87d10c2e1b842e587e1191e1fbc4348dc9156a2bcc580830b0a0a3962050c0a107863342050d07b00ea01dc0fc8085217e125c52985f315ca001457583c513da323c57982ab040d025e21691e080ef41ec03b83c50cfd01de03b8085877241ea03bc077025a0f1455f8077156a0c2c381812d157e1e7c0028aeb12320f0c52982670b9613fc1ce8b010a822fbc2f58af30542141424b8e9a80ef1f8483d407595fa018403b8af3000a2bac2bd8075112620ac74b820680eb1c0403a872880ef2bf483d81b1075d01d678a83af20f50016512800520da2bda030c71f00f20ebc1bc4005a0f6001489b82a913da2cb4579850900ee2bf403a8843112a0184730808380f21e4a030c0050cca02a4030939480eb2b9403a879f20fe0ee43254075877201d203bc2a903f6285403c8f151cc23c84449879f10b6394c93f8b00800b0014037c3c520f500160378afd06a23c54002879f0e962b4c1e183b919aa294c55f86b904ce0c5c1c9400580de2bf41a8800516022464810400580de2bf42f1835100f2001457b891900ee2bcc28486e11e2a2b7ca2884650e52224c4488885106a1b942de933d19a101de608894f0a26110c27c858a80df04bc224871f123201bc06591ed292a04cc15391611e661a5a03ad0bf157e125c6b9406f80d611242ca927480d70954224859502661b5c2fe80679e9202847a7843a800b1d2c569806715fa1f8400240678e962b4c1e18a530a2a112472483b9094e49842bb8abf1bda1e7c0548e6104ce125c44987f110d6172c3528dc90bd62c02030c65523d9016e7db838b1bc635fc676855f20d501665188465143900869c98020809f19bc3334049934e548440e805b237901160228749008a12cc0228a71008a41ec52f8045009217343a588931cc215dc975898f209501266b48045899a) (q (ReplayFast.packedGroup 6 0xcc300827903d907be18e813683db1ac46d386b483cf503c86141d786224fda0eac3c31d2100a60149526839b15e485b41cb9faa34d424484831fa5070e0e1906920c211fc6c941c3838641642418d82838711ec2448d8a838311d423b8033046906fe1758986813705b40b89289233e1ed2000c12d06de0084054871f0782534c04d80ef2a6604cc8a081bf0426000436b805f238e1a642b8917f1c5d06fe0969533021a06040fd812d07820084054871f036f398444990e7064606b63a48136804300842be858c804323e40d994d309da15dc1e181ad2a8e06dc0df8eab01da2fc4208802121ea1bc429d41bf8aee23e40d983b9001e06b450683c301360f041b781bf0302317c5168aef18b22e0c54681ff209d06fe0d983c311f2026c077953302664504086836f0aee0ee400794d308be0f04921821312c604bc3a48c6915e630bc5c389ad18b601b451741b78aee08720d6c1ad036504be2fe812f00cd06ce4c788f8835b176c5fe87491361019e36b8255089204cc93a8066834f0bac1778a6e832b08dc6904193800601e41d78680831b405c3304029805e00a46d58384831301e453d8b3a830b0abc0d6931483070c14447402b8056006410841098232080c19181ef02121f9a0c0cdc503f104762f98f1a8017002c08e417f80f2279a0bdc373045d05d623e81e682d30c6c32f4167a02a45120acc00f17d5051e03c88ca827f01e477a413d86da284209dccef10ed04e603c93ca826f0014584400b8d92002a028c0511dc904ae37889f682431bbc8ce40ef82ce0a1a068c5f715d1029e08c850702f22e9497a8e4281373b4ca4b40498d1a0e1c80094cb009102463638f33209a09d41c740858d0644f203ac60f29f1016e363871319ba016a036c4a102f2433c721914b036e1f943ef87e710de434c3f787a920fe169c92881a50dce143c288826904d60244046869f09ce444a023c5f3003e113c7438faf01964afc68c80d30975010e3a48004807b01e41b98b4c807738348a3403983fe38349ac4035886e1a0c1018cdb0e31008e1b982210011003e01185cb001e24d4023803523aa04b201ac039001e38d436985cb06aa4c3401a8f2b038e18c201ac02308b601340238039006a003c2e583550e2600ec01e83bd1bbe47541a981c70b6e134c9c68e2c807b00e40078e350da64c3401e81890c6100f6011845b01a100ee28d803900460ecc01a845b009a003c71a86d30b9624d41aa8fd10e26011c9868167261e18c40c481c70b6e134c7f583cd04da1d6c6ef4039801e11a42e589350c5a0d54389802321d2011c0214023806a003c71a86d30b960d542348713008e4c340c183bf00461be479582731a4a03541a3835901da05a2011c035001e1c4c98683bf1fa2011c2e58039007619e42698022807700e400785cb126a1c4c1cd4039801e1c4c22d804d008e48541e5930f008a003c7e885cb11e2116c71a86d3261a0d542db81c7126a00d43898469077e03541e5821b0c6203b407480d7008e060c6928079066e00340b98197009a0f3c2bb80a70cca190c01c815f007607ec01e8749000a1b8402ece4d202900f600785cb06aa16dc023871303060efc692807902e6116c1e78175227e451201dc1f9235a24bc2018249027a15a201cc6650072186c1254039809a01740fd80390e92081c00286e11aa2393453082e716b100e62668d51027500d622d804d001e172c1aa8fd10e26011c9868d2b007200ec47885b70b66071c01e8d7b06a605940ac812b006900f62f88e648077003c01c85f10b9634ac22d804d1fa2165473285cb001e24d47f592d31bfa116c2348713007a0e6c27f803a807b1be40c240398072172c00783550e26011c01e85b70087071c1d68352807b003c7e88595261a37f402385cb126a00e4695845b009a38d436984690e264b4c7f5803d0df20e6c27f8631031200ec56e8139079a007417f86c2807b116c026800f1c6a1b4c2e5893506aa3f443898047261a3cac0e383530c6226740ca403988b6003c71a86d30b9624d41aa8fd10e264c342ed863107ae43a46fe816502b204ac01a85b3215a505c1ab839a806b235c43a400f88b6010c09b85cb001e033ca9a86d508b204fa007d30d008637f404280470b96026c00786f10e2e1ce42d98f2b251201b2007d30d1bfa02140268137008e172c3a1803501aa03b400783f71fc6054c9c0400fa61a04dc01a80d501d203b40c9869b0c62172c3a1809b00ea0ecc021800d1fa237f45228085265a01e47cc82a1192612e4077828b05621bec29185b114ee017c066868f08a221fc01c815f001e3fec0f28fc88073418c3ad8e3b007233e46558cc919be03646894039807200f44508e0104823852077c5cb1f32034602680470799026e09b809a80eb04dc03a809b8dde1a9c0c940758086172c9868085030637f402380751bca1d0c0a986f10b6601b634b804d072e125c6fe86b902d203b4307806d024204b430e805f019a0cec0a3407580864c3404283bf265a013409b80470e720b6c0c9863107961a5c64a80448087172c3a2903b008e40cc3788f2b250616cc44b9135026e010c1df8ce300ea53e428092d3024200ea03ac5cb0e8a011c81986f11e56071c02183bf02f60b5c81d92a5032e4a0c44b92890b66546c37791350b36017c04d86b1025a000c34780cd1fba) (ReplayFast.packedGroup 6 0x12c08f81550cf6180c385860726161c446f4859706de0be4059897704263e4c3a68b1714d60c149fb80390fca1224a70404b82aa1c2c3038de9009505763a68b1682ab165c596860715ee237c33286030e161c4459e86931dfe31dc799951f0c65047e08f820682a701e41ba8b3c82971d2c5ec411f81b6441a07ac3cf0232060a06dc74d01b503ce0f5802281b71c2c78f40b385d60bbc53540a58e9a2f4a032c74d178d012e3a68aca806f09dc25d402581da01ec8cf8e1d212e448c90c804b1f3640d47428231208a00dc81e84e301661dc43d880652086057476e8e3b1ebe3c2c079855101b6009465d81d30fba404414583f905660bda032c415014900de1189045212e012c01b92192246467c6ec80f5032e019207ad0351d0a410c2948e1d1ebe3c2c0dc84a51142055426280f5051641042b9873524c246ca032c07b0462411484b804b1d0a486481a91231f3600dc00f919f1c3a054c23984710c9e1514004806503ba052c821815d1dba38ec7af80f329ca46fc3c6876f22022754219811e82973e6c70e8009046e404482285771ebe05b40dc814b11422094a544231a12e012c00f8231207a471c2b285588463448c90c9035046211ec312805e846317748214153a12e012c8cf81af01a6425c0258e85243240d400c919f1c3a13ac81e823509d2411482084c701661dc44ea8f5e816744a488d89df208605740598edc819f1e7c1018c82817731e45208b9929be31aa01ec0170e261c2c001867306e61c5c3778607072e008c427951f1d060ef43588697206202ec82340178e261c2c00187170e2a1bf437786f10c0e00f45a68c6d04420c141e183970046213ca8f80171d0608c41de86b1019e034c3a2802f00663ba45cd8c8b2a5a054c23c83451e4e3fdc2f58ed5205e1fb42a692bc84f327d44f2817b148509d663d8b3f02f62a5a139c8ab03dd041e303853104e20dbc52f83c5001e01e48fa83b908220624aa383c31d224e4c13985bd04da01e41b7826f020e0dcc52e89f503fe05e486688430fc604a4086860b015d041e28485bd032209b403c8ab714aa27bc10d830b219a366442483390ff23ec41d380b104ca041c4b6800d0d6653ec109834e84e700343a242718c0e020e3a4808284df01e459f837315f109b603c8b0d06e62b02134c07915ce0dcc597425b807a04da0c4ca230311090e622825b16f2090c03c83731661090e1838e4f188e1d24625870d24e2090a12dc3b904871d345dd423589da0d9a119d111105e14ac6fe92348457451c3719304835719b47eb418183fe4f3a082cae713de025452a407da3c206da03dc07b0e9601f2040c30f077e0edc6e5835480ff4a442f8871701a61b4c11593c714061d1a03ec181020a270430389170406041403d8081030227041d78607122e01e403e807f046906060d5823300f6090c0988081026a041400789bb122e0f1473088cf0aee09b40c0899e848708cc082808100fa01fc0fd8607122e08d61dc8ea912a508ce03d813500f60dec03d80790702240a0d5c08111261fc4082807b0e3e0ee44a98d61078204da082c74900f5020603d874912e101ee30380810466241c1398925046a238403d807f244207fc8d14081810208d43a688f68103096c04081ff0d8a090a040c2e704e609bc0d5807d00f601fc14a87d50fb21f8c3d4808124b60df40828323125204349968268810309bc173807b00fe0a543ec87a90fa2434c0d5807d0102181c007890d248e0694138890a84e7539c12d426f84b606ac13794e7116909be0d58235115a08cc45d8607115e04161b8830500f601fc17381ff020909b603e808100f620fa11ac25b0c0e003c0d5807d010209bc2c9930b077a177c1b785bd04da21242d3890d129209c411a426d8c0e09bc12d83bd001e06ac119807d0f561fe413682731ac2330ca73890284e701f403d8273117109be03e808104de1e943d187e321a609d492385a90a1237f44cb427584b6181c00781ab046623144b4890d1332046474794e7125909be303826f035608cc03e807b1176241c92d896084df06ac137874d119d09be137860700fa01ec92d824284e70694138c10d04d109be3a6899e84db241c6b0893884d71c34346943884d31654a4a94d9126642342ef8dcb1ba106ae0d5825b846625e43a689d6849b0fbc06a41ab879606aa125c00f277106ae11986070356241c121c74d122d06ae2cc807b00fe0efc3de94370486092c4a1893d128a15e40d5870d13521cb44a686650872500a125d27d0b7a01ec03f8d610fe61fd441b87d71a86092c4b2896b12ba258417489a90749092e1be8d610fe61f8ca40424380fa020447388dd1ac21fdc4239247001e23b20d5c3bf127a251403e807b074a27ac2328e2903563cda119c62b078a235412589cf13ae0f0c47f82331346090c03e807b00fe496c3d387d710de33c414c4233878a23541e188ff0496273c12689c300fa020403d807f07820ee448f89571f6a1fd43eb882310de08cc14d8ed10d49093612589cf049a0f0c47f424da49a21cc3ed807b00fe126a125c243078a23541e188ff00fa01ec03f83b912ae35843fa87f70fae208c3d48d4324b6270c4d182331e7a032a121c607123d08d69298d60846710b4040807b00fe350c4e1905508922642117c6070c0604f210fc2131cd9086e4988ac08417))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c09541f583ea07741dc8a70825717c438d830f0df604ac1f6807f249e02020fac3bd03bb010c0d9889321ce01e40fa81fd03ba13048a383cb03fe2a1a0eec5f1008601e40d9889321ce07748a381fb0c4610b40fe83cb03ea20ac0ff874922f22a220eec1dd03fb07d4021831b0366224c8738079040207e40fd914703f908060fa8043040208c40de81ff150e0f0c25b423183ea08c48108749134108c62f8820103f6188c226842d0c52010c0d9889310563c5403c832f0be214ac8618503118626aa100c1f5008601e40d9889321ce451c18d81fd86461d2464f41f5808617c438d81b31126439c03c80f703f607d4100831d06460c0c0868dcd046207f412a42318366224c87381fb00f20c8c8a3871b21961d2480a89fd01d60e2416e4201808601e40d9889321ce17c407b81fb228e080438d820907f64d8c37d42018366224c42094f319de251c4a8894b1282347c3a585bd267a24ea0fec5f101ee1c6c36590ad13b507d60d9889321ce010c2f880f700f207ec8a381dd878a4052095c6c70be20c3c1f6812b2521010e303804283ab083474481f88367075478a80791cc215dc97581b283ab06c41e18f1500f21b84394802103ea0f8c99e8cd512021b3c6f086dc838f509c3038aed03622cd462b81c7096a074e0bd8002838f181c57681b1166a0c1444b86b923ea0f3c0078c4b286a2dfc14589a518aa453ca5183010fea17ac43780032106118c3918c2c837f2b5c4ff41ada1824f4418c407b8baa2602036c07b00d9064e03d8750831301ec889418380f61d3a05bc07b016d05de03d881682d301ec3c0415da02e355a0aac5d303f903ce3f790d302f205dc92840f187f618fc29e409b823236d419040778c0e026c30380f100ee0ddc1bd8ad50b3201dc1bb80f106f64e7c56a40778c0e003c0798077142103ce03c836f01e24b9455b40f18a620dcc18d8139001e01da04dc00f013503be0ff81be813703bc9ce8dfd031201dc1b980f106f60574576857901e60f144f7807906de026c086815521b505766fe80ef00f20dbc751415590521fbc08383dd079e09b410d952e80ef03bc9ce80771bfa0622042c0ed21ea448c88e407781de177c03b823d01de0dbc042854500f20f149ce80f3010627d404d810d02aa2cd40e68829106a14242de90e502ba000a0aac07906de534c0c18898810b15149ce807906de08f42be8579010901de077939d027a01e42a2836f00ee02167518b3480ef03bc9ce813d00ee01e45a18203010a2a0a077c59902aa05a41c0837301de199403c85950b1e2cd40c4819313722d0a0c9c15506e60e042ca858f02d203bc2bb815d0d2d060e0e781d5082105762f88079166a24dc079810707ce0f741f2871308d203544bd815d0e7a3b8c24a85ba82bb13fc49a8b2f02ba2d2a0aac0830b1e06242ca80f101de15dc576869701e624840838469127e05542de84ff126a09a4058815d886a12841194155820e0f741e780f300ee14240c140f180f22aac1bd8a8281df03bc1b793a5047a027409e825b01e20dcc57f85770b2a163c5768af508724cec3ff8069227a204c3cf819304a2124422e8eee81e304f403c8b4300ee080c2ca858f166a44f40c440ef8b1e44340778381035903be0788155221a041c1ee8a83031201e42ca815d169a03bc344873b0ba61cf41e1897b1dc62974205800305d61194811418395820f146cc821b13dd03c61b9910d06f62b840c48595026e057408383c314aa0bac20580f1047e473c00140f18e2603c20aec07906de05742088cbf21f24f0a0aac15500f21654083815d909e43ec52c83d90c41055688681550b7a071c03c815d0702060a0aec5bd02ba2aca0e3c07906f6060e001815d88d23cb438985f11649055688681890c4e055411e846502ba08fc3c3415d826e1d2403b415581e615dc03c836f00460e0411e86770b2a041c59a83b907ce2c3418383c513ea06440bc8575192d03be0aa8247047203bc7d441559fce094c12e82591ef234f484c8fb881e7055430380f306f618ac137415580f203cc3158b3f070204d455740f380f203cc58b837d0c0e2aba079c37706e6181c56540ef86de09147f39099040102960e381c91ce5012e3a6804a80cb01943158039014a012a032c62b009616644d4915301660194025862b29ce057408f85990e164544a739439135207ac3a68bd5044211947ed8579177603bc0e5861b13d102ce31588c9001a02e406282fe801b00344be404ba9ce00e4637860715ee2cf40258bd9072a4d7c0798c728097012c62485990c0e2bdc59e803918de237c4d4866518e61c1c1108499152a05541e583bd146a2e2c08c83d10305012e59e803918de26f43038af70e16047c9858de90b2e0dbc5ec92691352199463981eb0e0e088424c8a95165a316c8a98465077a2e2c1e881831f9a04344938815280e3ac4a4a921913d2146453b4039a9ce02cc025860715ee055408f8039189210e41fc86030e162cf4a1c86650d26042477f8a3518ee50dc1df86c719d218120aac07906e22cf2059c74d009700e408f860700962bdc6248bd90d06080c6e9913d18b5012e01c804b0e16181c9388aca8097047c33d86030486080c21c861310c61fa438c862b29ce2c5a01cc6030e16047c0aa867b009600e43888de90b2e237c349898d0e9a2c5c77f8bd68073) (ReplayFast.packedGroup 6 0x1c2c3898003016a1c5c38a805f212a033423280551cb611448629057105e4b140e0885f20ca3f649d1862f0079015606e870b0e26000c02f8465019a425405a86070e2a27ac06280eb008a0e143898715002227ac262860707f20f141dc8df323223d9c74984570126015471540eb801e415c21c8c8518e20e0c1e283b9147a2e4c08c81791d26347479c40c58e161c5405a87130006017c84a80cd01ba27ac06284650c0e0f0c1e58ddf02323a4c0b2818b201a40f482b8439028d03763858715001e489c38980030e2e03ec59d40c58af24faa01ecb4301ba318a008c7170022005e000812c80231c2c38980030022322c2f5870b001e1c5430381370e26000c9138717169a47fc3ef801724422a9a00bc6070e1604dc1e5801680231c2c3038011007a031452a83c315f503163858715001e489c38980030e2e181c0628b3f14ba0f2c1e18ddf077a2a7c5908a5f1b722c32062c5eb0dfa0c1444288670c6d00f638b870b0c0e2c743cf8aa5079600f2008c70b0e26000c303871700222adc092879f0bd6003c303874d15aa0f141dc89ef04362ce45604011801e1c2c38980030e2e031458e8b3f0d760c943858713000617ac38b83c5077227d40088b0c818b1c2c38981d2816b181c38587170e2602d4054800315da2cd462b817b151502d605483cb0e2e1c2c3038aed007a2cd2054c001287500563038014807b0f0c01e40a384fa3f7a050c213014100061e1800081071c542e7856b23e90106091929928bd00de3038036800304f4303804100020f8c66a8389116d0006000804107723a84028c4fd0e450106303813d00020f1405180c51b8202a41dc8051016a00840418e611126439c2c68749000a22ac9ac8040816b066c30f4051827a028c2f8805109f60f8c1228cd480a304f408385f10dee1bd40288607001e00041e280a3018a370401083b901d602a438f8ea1166e447434b842d089a217408580830e5202d444982c31056093a05ad1410169014609e8001078a181c00780a3018a370408387551b3e00841dc877f01d602a438f83f90e6e18546f980f902a63cec8028ee71f4e06ec0288e2f1ed20214782829103c1054e303800f027a00041e280c51b8237cc07c81070eaa18542f886f71b3e42940b281630c8e541c14f40c5814604f400083c5020e031412a82010a6a019a062c60721ee028c09e8001020e003c1898211089a014c7a440a3827a1c7c303805b014601e40d98cd511261b3c6df90e703f64b640f7858281470ee409e80a300b6083a020ca890082278a051c001027a53cc051800f020e031419a8312818b04f42f9805b00021c7c05e40a3800204f402d85f30e3e028c05ec6971e35028e09e85f3020e003c090813d0be6028c02d8d190e3e147c4e380bc814704f42f981070c0e491437d4001820e04f4007860703f20ee405180010be634642158277215e0a047d74001818a16540628b2d014604f40fc85df000246ac8ca40c5820e53441dc80a3027a07e40fd800f02a6231c1e280c482a737f409e85f10772028c0fc8107001e0482062c6070dc2054a051c13d09f60f8c66a81b100fe09141dc81b1001e041c09e81f901460c4c1408607048d028e09e81b100fe0f8c27d83b903f2041c0078607018a1824023c0470145031666a83e30c0e031416c90f71e7e1be493d88608243181c7f0831301025192083c3b9078a04f408381f903f61c5c38a86fd0de2003c3038ea102de007400f812106c63ebc0a9416f827a041c0fc86ef001e181c0b790f722c207b20b7c3c50c0e1c5c09e810703f207ec38987150dfa1bc40078bef02a6165429d87c7000243d40b7415380421d2400288ab036e09440a9837501362cca0dbc005004202a438f81b71c9a327a090c13d020e07e400792bf248607a483883e50241041e09e87130dde1c7c05e813d0e2a112447c87172a8e089c1298107077207ec38b87130dfa181c4d987291126439c3a4871f047d094e389813d0dde1c7c8c54251800a0dd44f94247a1ee3eba090c1210e8904f61e2813c848b453448041ef86061d240f7413d878604f43038245075e017c007871f0e92244c51d8c6f1536001418282471722339c6308715165a029c62642478c0e0014182943519ce3182122c3e304ae3784480407b88d2168438984ff00f618c2121c60704ee130a09ec607027908fe13980048473365434b87130c65066e38f807f0d2d057e679819b194502d605a815f0f6908de214873e846b1424079423184622f2c3a68c64846318ac118423382324c02118c0030e923192114d1ef29ce2f0c1148bbf162608c4533860702f62b1a118c3cb140a50ec5e28229177e2e7c589870b03d6003ca1b822117760ef44f58bb916a203ac23281791e2508a68f78bc3173e09ac5de867b00ee2c4c3038ac7060a08a453393ff10aa2f041328f32845309ac3038bbd131a2f045638bc3173e19ec77f8b12816f1ecc05b420180ae07f6303931883eb031c8b041dda11241ea040d0f71fc2149203fc1fd0e3607740fa828b0be20c3c37d83ed00fe020400793c904020a0a0fec1dd077e08c411481b31126439c02180790be203dc0fd8323021a07f438d863304a908c62f881fd008607d407b828b0636077438d830f0df6145c0158dcd0d561c740298f4904031c6c1f68e1a83fb07742f880f703ea)) (q (ReplayFast.packedGroup 6 0x2d4c06383230fca1f9c3e0883121b6530c2bb88df0cca02d45e489a9001208c4a73848904c22c52063c1ff077a29a2062c00f007101f66418aff147a2e4c7348a9c80cf00cc01682248043017c38f8021089204ec6088239002d01962fe80668043017c05180210c36111c30c80c504e2181c38f80090b2a000409694f3018e089428a837f215e1a2c1cb90b900ca410a010c0c5014607ec138860700be1c7ca4a85951822043429d92750dea145c063802100f9031ea7981ed03d20892062c0a300be113c02b94948147017c00b85f301ee0152032c271001215dc051806480bf015402f913706a1017e000874b163204d4566830500aa002402f8a6d165a339c5e4405f80021d2c58c83cb00bd028e00080a30e3e181c52f83970049028e345800880cb45746b38481091a358a024c17503a100e601c943700c900e601c874b2566000401ccc7b00721d341e28bda8073012405180392569030e019827f1f5d012e2ca80c28073012c02480c500722f4a062c04901462f6ca738b170b3228243038acb00ee26a45ea87070442019459691f501ea08a201cc049014600e45ed40c3841603c2051c74b256201260518001009102a610180a88147539c0514049878631ec54b860715f2028c03c811f07722e340248e5315ae31e2024c0a30092000c99e807903623174942869708ca0e2481e40a3823e030c31580c518e2028c33d83c3152e036c063862b0c0e030c57c80c518e22a5c51b83b9137e2e340a0801d18f1036e3038af9040a19ec51b8c33086e025499a40c7818618ac0628c71146e181c57c8c4b0bd209bc0848439023d0316315860701862be459f8a37137e028c1e18a9704ea488404782eb00061f943f3808b012a17c43eb875d106230cc0c0826500121a240628c4b023207340288c5c818b11246e090f71e92143436f40c38e92028a05ac4390011028e315800118f500762ca8dab0c0200bc00e821d09fe0af430780a301a9017e19b80e4809319c43428002801300240248207016a459a024c0c50126017ca90868d0e1e0122004c0930c56024c02f82070e9a003c06d870b0c0e2b0c4af823d0c4e030c5ce80c5161e07aca1c817b04420cc40048a6517521cac1e5820b140203c411480a7077a2d3a062d4e70125030e04982070e9a0864049805f040e1d3400780db0e16181c561823d0c4e0cdc0bd822103d650e453280090e560f2c1de8a01169e17f40538228816b18ac04940a980ee2412049c58d1efa08f41e08ae1078a28740498c01001e004460b80a707722db2049c05f001e024c2f983b916da0f0457083c5143a08f460b8179015249540fd91470fbe1f9c07987a90a12162411140a987722db41e18a81078a28741e08ae1047a081c5fa9481012f4684077409387822b841dc8b6d07862a0411e820715ae309a044c0010e3e181c1de8044810f17cc38f820f0d2e07d2034c08701121ad2030c6cd0955015602a83cb0e920184000800f029501866fe8069002e003c00880930e9202a403080970be6048400086070e3e195c37080cb037a10b43af4097815200040348097096501860008607000a01a400b8665232601840348017001e00442f981210261025e000871f0c0e001432b8cf70bae1d2c5389117176a4fdc97e80c281270efc02a406980aa0efc000860720f61d240008093012e06cc44990e700f207e40fd8068812f00042ed809723ea0fcc4b98630812f000438f8167012601fc00786e1000206cc44880970e962f943ab85c8812f53cc52640938002017630381b311263c5403c81dc80ab017478a82710002181c3ca805d0c0e000402a843d0799017613886070002003c38f8f7d0e921d2c83d9117197a50ec5ec81190afe4c0202ac60700aa01e40d98893077a0174000907b055207ec873806880df451c0b3405d80aa01749848a4c80d3451c80a405d80aa06cc44990e71e2a01e4000871f0c0e50ec83d8cbd065e5374010843d02cd01561a88055000212ca02ac6070002005c4c6815b0e3e0e5c3a4874b20f600f688b802317c1004601e8011016a015438587130006181c02e8aff0e2a2bd409b806915c1017600786070e162be438a8af50e2e2adc389805d078a0ee44f78ac104360c2c037882d15c24314216898a80bb181ca154055800200f4303907a807b004405a800f0e2e1c4c38a870b0dfa181c01e800100aa024c1df832d00ba07ec09880cb085a025c449882b004e1d240a540978e521d2432b405d8cea445c1ba805c80ab00f400080b5001e1c5c38a805507960d4409f80970af61d2c5e98b190466282a04bc3512721015602a803d00021c5c38a8097272200f438b8055012e1d2c0008a6d16320c14673805e812f08bc2eb405580aa00f405a87170e261c5415481fb0e96000404b80c516222c544918b1a818b1d2c1ba8305218e109c3f38bb3143208c204bc001001e2ec45e98b19218e1f9c418836b00bd018625987490e9629c488b806107d22f8202ac03d000202d400786070e161c5c38a86fd03f207ec04983bf018a1d2480a80552882195c29580971c99031601e80010e2a513a049c03d000202d400786070e161c5c38a8cbd0e921d2ca2791170232195c9808bd880ab20cc3f490c7222d00f601e8011001e1c4c38586ef0c0e36fc34b91ed018e015484691d080ab0a948b0403d81ba) (q (ReplayFast.packedGroup 6 0x44dc3e5802b0c2a49541e683a920ee1df2015c91d0037225c89a85d500264e6c4d480290ff600d49ce82f90012436400c842d000e237c332909d001e1c2c30390f50036043473b900d1cbe16ec2f085fb00562aa40f181f280570bcc48888ef05fa236200dc013112e44d42ea87fb0ef9006600988df0192106c06d91348027539c00c800711be4e7401a8009003647d486c801308fa2424054401ba9ce006c015873d0bbd00ae275870b0c0e225c98783a912f5006e84e922b00120064003802b00360d34054402b8012539c00c800711be44d423e80a88037002446f909d2456001c00c801b031a539c332939d006a1c2c30385cf015207ac31e90ed1e6626a40b5809f021a00ac2f2803714a63bfc52d4037a13a0dbc9ce80350c0e1d343288a488057069c551401b80320634003870b003603a42ef80e5005600dc025828d1f3a120c7cf404b9ffa120c39340378056122423f8727051a3e8a015c03700560a346a6847b1a9100de690828d1a8d006e0c6801b006e34841498ca0806f00ac1498ca708f6328a015cd2308f6349a00dc01b091211fc1868fa2803738942418f9d0526388a00cd09d211e0584076919f0032006c00f802b035e4e7401a800f0e16458c10e850101aa181c1e68ff51e9100ae007870b014a35940ac400791be46ac01a939d0c0e084c17c80090c3643dc4d49203031a00dc7f0802b001e1c2c2ef94370baa174c3fd804b0976140405f92d90396001c74c86d5038605ac45990a5226e063c15b8cd701c2090466380c701d602ac0bb82ef1015001e46f80350c0e42741098617273a003c68c80c329ce5284003404b801e13fc7a480dd00e900de46f80350c0e084c30d800f0e16014c0fe80e9286e06142a18080806b012c1578035112e44d486c81cf0096166484e88df0c0e00dc3bc87fb0ba6457c059870b01e2015c0b540f1842e42bc835869281d703841628cd7198e02ac0638169032621449d8815e818f13842728d848157340468682f11a1500de01a91350ba643642cc88df0096003c385861b077a0a94a7c803709fe361c26c87eb048500de01a9135077a16642e990d9213a4e74280838d124d00d60258599213a237c007870b09de49f439e80351352186c1de82a501564744a7987bb09fe0e3401b40ab89de427438586d5017e140426c838d048500d693e873d0b9e17542de859911be012c55686b901664274332836f273a003c385860719ca0e7c3bc800d05da1fec66b80090d261b1c65a90ab09fe02ac6b683cb01e2140c2928d05077a150c0868607001e00e40758035018e1e7c5d2874d16ad031e06380f50bca1d343288ac481eb2dc45d28ae2818f334c06385e5159a01b45aa4035801e00e40a680f50c0e1e7c51c8035163903d666980c71cc503c63bc845502d503ae0fd8039077a03c4075804717ba380c5da40f18f3e32045cb88d1187503ae0638c3516e632a457240c7894236341ff80c681b7173c8e340b3a356012e059870b01b60ac4025927d01cb17540aa404b81da0ef427f8599009626a49ce94e7131a036c158951f0012030405f94370e16181c4bd82891d4e02a2025d4e709fe166446f939d017e17bc06d94370562003c38586070d260ef40a8838f0d52032c02581ad2182357a06ec0d5101e4ff206dc59907960ef4004893329ce50dc303870b0bbe174c4bd88df273a0f6c8cf80a8818f057480b83de8153072c7bb89e9091e45bc23d8194812302442418d1519c233ec656854b01b102467f28d93048240aa038d1350ba643640e794f9101e0eac493404780ee2f3c0238bc9001219ec3038ac901ba080c05480db0f7e02440f9821305f2098c19f80711f120024495872b09122aa41848f8c8123080c06e83bd16a632a41839147179a1f7c3f781f10121011e075822901ca2ebc3038ac901ba2f3c0238bcd0496003c0638039140e002425083cb0d1210d453482f903e607fc80c90270c363e42075c0e5175e181c5648047179a03745e78593135208c435d8593001e177c01c85bd1afa381443685030dd61f8c776940681cb181c56480dd179e011c5e680eb140e031c114844904aa269c086823112b20392075cbcd179e0f2c1df8a6915ae2d4a023c0f101d6011c5038967018e007411440eb81d60f2456440eb808e03744468231079629a45e7896709fe05ec4aa8b14808f03ac50383cb008e037438580eb01ea281c30385f3001e0efc189828121ee07b2023c0dd01d603d4503860707960efc2f98d19276a003c02340f58c0e2b2407a80dd0196281c9e8870b0796003c1df828120a103ae3038ac901d603e407ac0dd2a4208c45e789670e222c540bd8a69001e012a075c0eb0c0e1efc07b80f481f3031c11440f7841a08245648967018e089411440f581ba22340cb8baf14d2437c04a823101ba1c2c0fd8bcf21ee0be40f98673204a382c1318e151c1e1cac30d901b001103ae07580f18c0e2b22075d0e701d6281c1e583bf14d252045a940eb8fa62f3c5d78967001e031c11480ef009629a206ecbd10ea601545e840a981522f3a06dcbc9040601dc11880db17a2109c1828b150366224c42d81aa81b703141188bc901b608a42c980dd021a14f42818ebb01cb1c4458a40dd9792127c10180770c9208c206dc2310a0e3aeca738b14818f046429380550022003c5e88039014e) (ReplayFast.packedGroup 6 0x3140ad83e707ba02240a68d32809f01cc0a48091267a021c09b80c5007a00c406d80d929a6056c041801107ba0f941f385070e7e02240bc830b1b3654bc0dc87f50fee1f5c3d48847248e137c31880a9020a41fc24e804f034a1e7c1329071022e0444307829903b6035c1718188809f491c24b850720fe1e7c49a91d10006000402787072091056e3a194d30021056613b8f5c80e704dc1e1813c801301cc0044155886200220a9c67b001105462cd8524829f166c25f414d8b36064201cc5c7007100ee03b803a81a701dc654406181a60182097c595025d052e03b88f2828f01dc56b406780ee097a00dc41f0035007e00f8066809301240ad414580ee4d62049c0772901016602c809281c70a2c071414180ee393a09fc71313b504f63a6809082771bd4357405f860e0c1402f413588ca0022051c2290e9a00a2015c09f0e9a028a000c001005504c600081be81430004050412d8002071a082c001020904a6000826c824b000416a4123800209e2057c001015d0486000825a823f0004094411d800205f2071c00101c5042e00086d080b3000402c410980020682001c0010005041e00084208207000453f40ff8002260a07dc00128f903e600094b881ef0004a1940f580023a02078c001099903b60008ee881d700046ef40e780023882070c0011885037600090a881b7000449040d98002246a067c00111a5032600088fa818f00044ec40c38002274a05fc00112e902ee0008c6c817300045c440b380022bd2058c00117d102b60008c2c8157000454240a980022b9a052c0011861028e0008bb6813f000461f409b8002288204bc001148502460008ad481130004560408780022ada041c00115d902060008b2080ff0004545407d80022a9a03ac00114e501c60008b7480df0004531406b80022e6a02fc001161901760008b7e80ab00045a6404b8002283a021c00113fd01060008a92807b000452a4031800227ba010c0011461005e0008a28801f000495c8be70786000495c8be70c0e02c400780210079003e0008aa525722f9c0188c8b001e005c52086070f3e2744a69806b0baa30f45fe8095011e2d2a018c0010056181c05880cf00024ae45f38031007b0ee45cc40318002003c01c80171482181c3cf8399228e00840bc87e50fbe2cb489f885f21a602ec1e781ab0b7a03fa010c001001e00e4303879f002e29040188c54802f00041e292b68027111405640058a2a00e2000c0050552015400b800100ba08242f981d529e60892002c0210e3e1a5c00b805d023a0152000c6070e92001402a80170c0e000410982a90042012c38f8009019a1a5402f8013153202248c88d790b162a342be84650b2a419a009c6070002084c15480131126439c02f871f00421a54066804b002e09c40ff948126b20c8c1818089021a440c0048d79171e3e9423280411705000600080170be60084107860721ee1c7c02a8717017a155404381ec8003000400b87490c0e008438f839702b61d2c01e40218086008438f860700020112021c0210786010a010c017004212d403f40218042015200bc01700bb0004021c04b0965005e00b805500ba07ec596807f002e06cc44990e7000209c438f814500de010a02ec71f0d420aa202bd27b03f9014e34b813a8097012c029807900ad014e025805700a60aa402e8f150366224c42d81fb143d01763a4874b00a600045da405787960d42029c04b077a000402985d70366224c87390150406451a029c60700960f0c83d404b8002012c89b805480970d44301805c808335c42c540378d12002201ac435001100ce1e28138805b15e4004402b9e9600ac1e28a3c805700ac6fe8c6280570ee45c9800f007205e43038aff060e0f0c54e802b189e04640048579039a026c41488330fde1eac10a92508057003c01c850907722e4c0bc819700560f0c30389c5003a534c03e85bd21a900ae1e183b9078a28f4016807907c64cf41c4802b0822039c16e800f1b6100b661b83c3153a0f1451e8095190a181c0168afe80630044053402d811e2d0a015ca9d186e32143038aff07722e4c04b914a8053015462b401b8a6e403200cc07705760b1412f40138366028a003c599000d00361028322800f004c0048035224e4e6c87a801b00660064016801f0106181c38595250062001c9ce800f043a458c3fd800d02d600a489b814f1b56140405f822d1eee27a40f181f30492120c7678ceb01b2326a014c3bf1be5006e6fe80132736237c38585df0baa006c3fd9531020600a430a86fa8037006c2ef873d0baa004c46f8035273643d46fe800908fa4e7417c8019000e1c2c303816b005600dc80694db0c2a13fc3aa81a901ca065c7bb89e903c607cc2418ecf1a5e350467591691aa500de3039137079900ae0078e7709de181c01580370a02200405c936514ad00de87a800905f2112427f8693196a3ddc4f481e309061974475402ba01a18541df8754803744d42ea90d9112e0064009939b000e237c84e939d006a003c3858009003607ac01590f5224e48ac34980710c2a0efc0208d250efe1fec01b8def03b2120c4f4403793d2078c048823115221aec547402b8c0e00d4009939b112e436489a85d5003600ac46f939d0e161a4c30a87550efa0f341d495310df500ae00991350baa436444b800711be4e7401a870b0c0e)))) (q (q (ReplayFast.packedGroup 6 0x6c435c85bd004a19cc9f84041878a1fbc0628015010e0f3c8fa809b0246028407985090081026e04d82350149028600480c50c1a048a043c0c5002a24540914071801203141cc86070e261b1c23491650bf2394c1e78a7904ca056435b40378012031430380a9007a00541cc83c5006204140bc81a50f4e208c01b40518c0e04f400a8307073201c4015874d00a201d4041866501e205143f2875d0dbd020e2f980c5195e47b407e8d1880e3181c0224043885a525201bc4cf099610b43ce84970942000400791d101963bec4db40158106010c00a83b90055005603880150c0e00dc03e813703fe0ee417c8045077e025c04a89870faa1f8c910832300aa043407a83ed1f325364a4a8dcb193a113c91f91611bd500de303874d006e0ee404840378e9a00dc1dc8074806f01c40ff803680e30ee4078403780e2000c04383b9018a005430382f9008a0284363800f006e12847c8900b02560e5a050c0150c0e4f9c80983ed072d021e2348713002a37f430386b927ce33741f682f9008a0e5c2f88f8921ee43ec74a4071818a05ec313874d002a181c03887e5108a051419186eb001201140408f990b7a168c7378497001e1a5ca3c40718fae03bc1df83b90095010e041807100de181c04481ff00d604a40b3800906461f943eb80ef078a010a041c3bd0786059a03dc00101ee04dc829805480c33f843dc4035818a131401a913700c100d601a9137005100d61df806b098a043403d8083092e0f2c1e48137060e00d40b981af1ca207dc07484ef0a0100d6283806b0b4a16f42ef85770b1e02ec01a90c310520e8c0ad40838a0e16a40b983cb035e3944074850125a613bc0fb407b877e01ac42187e300f501861df800f0052043403580610fbe01ee3038137060e0f2c0a2807c80c3027c869886927a605cc1e581af00fa4c1413380012606449c6a78ad880a7014c0628cd5112e002405d80550a121c2403080031312003c1e2809702f2025407987a303490186004860727ce016c1e7800f02422ac2029c4c5060e335400480c50c0e0e640008019040a1c4c9f3846906420f3c3f287df10de1fbc98283a1001e09940ac91de80a3031435c889700a60024028800326964f9c02d85bd079e003c2508077060e29e418f82670fbe41d40204053818a131435c839900a6003c25086bb00061c4c9a5877f010e0be4078874d1fe2099c03a4053898a031435c8399136e266c09f80030e9a131435c83990d76003c4db94f900a2014c38b93670e7e16ac67a405380ea05ec04040518d721aec00794f904ca26dc24b8897018a33541e28123098a05e492887f50fee208c42384cb0b52142408e404f81b60524048807b003100be09b802f0b7a01440088743079e013c1e2813c80a300bc2de812f126a0282017c02f000604dc09e80db00f500be01e80c5026e014c02c802f001e0c9c3a688710122211c1e285a502f200c2017c0c501060164008839901b6464403085f3015e125c8c68e37005e1d340a88051012102be06280db0b461d344218091105a1c8c00480b3015b00b429640538c4e014a050c5f301790266021811900b9023e303814901210216025837102fd01fe055809f0152051c0384067824a011a009d0f70025018e3a6807480b3141c070812d00fd00de27a814e80330f0c30380cd0d22000c00480590032002400080030bc60334083927f00ee00dc42d887d00c64fc401e40638bc6194c01b4019820e084c00483f91e860004083927f10c61f0c10985e300ee0064050803702ae1af475c816100c606d4694917301be02da01bc07d006e04da02cc691019a041c10f4039864e000a01bc20525f20032012cf0100de2fec0204009878606743158037001200e408c80ad004a177401dc01109fe1d0c27e8bf080730f040ce862b006e009406d80a9002217741f84037801200942c78577078206741e2862b02120f0c0858095006e020c059803503cd00de08c80ef0faa1f8c1dc809300b9002606283c50c560f04018819d002e046c08980cf004a163c2bb8109006e00e41e1810b05d607fc1dc8043012600ec3f287e700121f043eb883100ce0a7414b802703ca02640aa81830ed900e600b80210782042401b84c5006a01648618003105e208c9fc84c9001e125c36c4025821a06741e283c10c5601dc0848037007200941c4803107720f0c204810b024604c40019165001d00963158171004a021434c4039878a01dc086803902da05c48cf8e2d0772487201cc0d9033a0f141e0862b071202bc01c869702060f0c0ce83c5078218ac084810b05d6038c0478083015200d4267805b0772209c00780890fb60404a5641038c5600e434b83892a8e01ea01cc3c30712040c01c83c5033a0f043158109006e042c7f082eb0bbe103c1dc87fd2a5a3c92081c19d0c560e2406c81fb223a103c9e190f507b2061a080c3c1020600d42678821018a434c9e983b902f2022206cc19d078a0f043158109006e01dc08680010d3200941c480d9020e080c0394025804a05c206cc3c10c561a644fd8039833a0f141e0862b021200dc0868f430332067c7848df1233e05ac0e281012512161c01c823a81af075c3098083109602ca043c4f3029d013e0a48091009e021c27e84ff01b601ec391893f000627ac05981351ec1021e0278149012201cc0188105193a) (q (ReplayFast.packedGroup 5 0x4dc00680b1018e009403c8307004e451c3f287df0fae1fbc526800f295a0ffca514027809a04dc0ff807c804b0efc0b3808f004a00a4013800107960154058807d1bfa445406280670fce141c01680b51d3d009e076805501620c6c32b800d00be0f2c03e80c51bfa019c01687091a06043401381fb228e44fc3f281730fae06bc04580f10539009e283802b1052009c216862301961784864800e80571fbca7794a3238a330c2f0800f04ca05cc31193b723a10096051808f02ce0c6c3a683cb1bfa020403a80f9004a297c0408dfd008e1c240628507079601d402f8031085a00cc0fd91470fbe53bc2f0861d135e000c01580f10296003a019c623019617842f8800f10ae1cbc00140318a5620cc3f48092804b0c6c0008033040a054c05a80d68047181c1e180c50cae03ac05380dc8043017404c90da803f01dc8a38099064500560538020801b37f400f809f018a00543038137060e02ec284802500fa003404b8023012a05e45b380530012069400786c70f4603cc00c400d803e027c01a83c5003e02ec012807d018a00543038137060e027c32b914b0fca1f7c43790d30fde003400784a104ce347ca5191050d450036006801f0176009400a8399010600ac00a8399004a1a5c041402ba2f604fa006c01f0176009403e80c50a1200543038137060e027c000803301ee003411587e9001e14740018071008900961e183cb0047007c303865701620314284809f002a04dc18383990186025c0bc8db9022a0434084810f0b2a536410e8e3d0bbe16f42d590cd21ae210c424840107aa0f4c3f187ab0ff2068c8a39251011a077c4878ef6803f008c1e18023003e0054007802b0002181c3a68025012100ae01583cb018a181c00a800f0062000c3898a5f00e61d347a680bf0096029c0368229021a2cb4068859500ce10b40a14031802a0314250932f10e61fe42f586bb0c0e1d34039804b122a37fc1e791f500cd009633e80d28047007c0118063001e00540a386070279008e03b801f002a181c00780c50012008c133802501520f1401881050c1a1e9c3eb886f05321b6c8414025802a099c00480c50732181c8a58a790fca0f3c437832700064f9c35c908300fd008e00480c5002a181c01e80ab019201b41e28f00803f01dc062801f0e261b1c8b285f926961b6409d899b0b75007e012860700e6009401b80eb002a0c1c00180c500461c5c0538141000253cc4aa80c10146031400a8399003e36fc7ae90be804700541838607072e000c0a080010092008c07f4037878600960288037002a0e64062800922961f943ef87e70eba1ea4038800300320f140208cd5267a) (ReplayFast.packedGroup 4 0xefc008800b0a7a1b5c69681271e9a031427f821d0bbe0c542c380e50ba609341db400b8b2a0042004c01107820054006800b00260ee4004401387861c4c1e280610f7209540098cef116614d403240098012002c00783c10786041c000809d1c82218c3f480150e261dfc10986991f0e03ec829811e8017003400883c3002a2cb4005805b0d31005600c8011001a02f422483c30dea1bbc02b911c8023181c01480110046003400a83b901110056017804e8023031401180270772004402e8dfd017200b401088330fd200a403781ff003d004603b8017004e008c0088dfd018a009400a40178052009c0118017001a00240628059007616f45d240298786008a013c3c500450096004914b0fce20c428280ac8047009c01580250516009c01480110045009601380250057013409b4025804a009c07a807d00ee07fc19187e71062009401380f5005203146fe90db005a02ea013c74d004a181c114804b0122039c0628dfd0a0e019c013802b01f2436a015c0c50a0e181c048883310621fa4441808100f253741918167077a00aa013c6e9005a14b441987e902720c7a012c00d077e059c3038027027a009c01280790062451c3f2886f1e9a1d341e58075149a003c81080388063009c1e5874d005707fc03a4027877e01ac1e5807d009a))) (q (ReplayFast.packedGroup 3 0x2cb44f580030c0e00244e48135079601cc04280c50b2a08740bc8e3d1e71004e002800902cd003e30380090089002e0068011001213fc2ca86d71e9a11a42ca821d0e262cb465a85fb01aa12bc9f34005877a003400880050dde005400080050e26000c2f18011019a1c5c37e86f10012181c596800f001614f429d810d085a4d04033885910c604d443287e90c6a1aec03d40058022165400880130dea0034002801580d20072002c0110026002400683bf000a150c2258f4d09fe177c0728014800b0044009800d077e04cc00d8517000a10ec01f84f5046d005628b84ff043a177c7a085d3049a2942009c009001a) (q (ReplayFast.packedGroup 2 0x40088cef003900060048011165a002c0018001026a019a000c00f07960044596800900ce004c0008607001e01cc002800b00221a3c0668015165a27ac00185e30e0a005c3a68097060e004406285091b7243fc0868042802f1c1418385e30012012c062850902f2460479c86b9029a07248d240158022) (ReplayFast.packedGroup 0 0xe00340008011025e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35680 : (runProg 6 (evenMask 217) (s35680,get4 s35680 0) p35680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h94 h100 h104 h112 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z7665,(R u1 Z3 1)⟩,⟨(R u20 Z877 20),(R Z4979 u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u64 Z1616 64),(R Z5670 u100 100),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2551 121),Z6969,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R Z5256 u100 100),Z1070,Z1070⟩,⟨Z1826,(R Z5857 u120 120),Z1826,Z1826⟩,⟨(R u20 Z2681 20),Z7130,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5409 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),(R Z6781 u80 80),(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,⟨(R u57 Z3021 57),Z7309,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z629,(R Z4490 u100 100),Z629,Z629⟩,⟨(R u20 Z1409 20),Z5551,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6861,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3388,Z7505,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3671,Z7714,(R u65 Z24 65)⟩,⟨(R u20 Z926 20),Z5010,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u65 Z1695 65),(R (R Z5699 u100 100) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u122 122),Z7006,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z294,Z3868,Z294,Z294⟩,⟨(R u94 Z1104 94),Z5305,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1879,Z6723,Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),Z7176,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z464 u12 12),Z4308,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5441,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6798,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3088 64),Z7346,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4580 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5589 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2313,Z6889,Z2313,Z2313⟩,⟨Z3449,Z7544,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z7757,(R u1 Z41 1)⟩,⟨(R u20 Z976 20),Z5052,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1735,(R Z5758 u120 120),Z1735,Z1735⟩,⟨Z2645,Z7056,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z322 71),Z4082,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5338,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1922,Z6742,Z1922,Z1922⟩,⟨Z2848,Z7219,Z2848,Z2848⟩⟩,⟨⟨(R Z518 u12 12),Z4380,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,(R Z5496 u120 120),Z1358,Z1358⟩,⟨(R (R Z2187 u110 110) u122 122),Z6818,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7404 u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4683 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5613,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R Z2424 u48 48) u63 63),(R Z6917 u80 80),(R (R Z2424 u48 48) u63 63),(R (R Z2424 u48 48) u63 63)⟩,⟨Z3512,Z7590,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,Z7814,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z994 20),(R Z5232 u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1770,(R Z5804 u120 120),Z1770,Z1770⟩,⟨Z2664,(R Z7079 u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z340 7),Z4203,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1183 20),(R Z5361 u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1993 7),Z6763,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z7270,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4431,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1386,(R Z5523 u100 100),Z1386,Z1386⟩,⟨Z2228,Z6840,Z2228,Z2228⟩,⟨Z3341,(R Z7454 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z819 1),Z4933,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1585,(R Z5644 u120 120),Z1585,Z1585⟩,⟨Z2507,(R Z6937 u80 80),Z2507,Z2507⟩,⟨Z3564,Z7619,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,Z7690,(R u1 Z9 1)⟩,⟨Z897,Z4983,Z897,Z897⟩,⟨(R u94 Z1633 94),(R Z5676 u100 100),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2576,Z6980,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3839,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1075,(R Z5274 u120 120),Z1075,Z1075⟩,⟨Z1833,(R Z5866 u120 120),Z1833,Z1833⟩,⟨(R u20 Z2685 20),Z7143,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u65 Z431 65),Z4264,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R Z5415 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),(R Z6785 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z7318,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z641,(R Z4508 u100 100),Z641,Z641⟩,⟨(R u76 Z1426 76),Z5557,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u112 Z2269 112),Z6867,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3415,Z7512,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,Z7728,(R u65 Z28 65)⟩,⟨Z958,Z5019,Z958,Z958⟩,⟨(R u65 Z1703 65),(R (R Z5705 u100 100) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z7018,Z2619,Z2619⟩⟩,⟨⟨Z298,Z3907,Z298,Z298⟩,⟨(R u94 Z1110 94),Z5314,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1899,Z6728,Z1899,Z1899⟩,⟨Z2758,(R Z7189 u80 80),Z2758,Z2758⟩⟩,⟨⟨Z476,Z4331,Z476,Z476⟩,⟨(R u94 Z1319 94),(R (R Z5451 u100 100) u120 120),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2151,Z6804,Z2151,Z2151⟩,⟨(R Z3095 u58 58),Z7355,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u94 Z684 94),Z4602,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u94 Z1474 94),(R Z5594 u100 100),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6893,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,Z7564,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7769,(R u65 Z62 65)⟩,⟨(R u20 Z980 20),Z5195,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1755,(R Z5765 u120 120),Z1755,Z1755⟩,⟨Z2649,Z7061,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z327 71),Z4104,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5343,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6749 u80 80),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2863,Z7238,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z525 76),Z4391,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1369,(R Z5503 u120 120),Z1369,Z1369⟩,⟨Z2196,Z6822,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7415 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4703,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5619,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u112 Z2429 112),Z6922,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3521,Z7595,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,Z7829,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,Z5238,Z1038,Z1038⟩,⟨Z1788,(R Z5811 u120 120),Z1788,Z1788⟩,⟨Z2668,Z7084,Z2668,Z2668⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4218,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u20 Z1194 20),Z5373,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6767,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2946 57),(R Z7293 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4439,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1391,(R Z5528 u100 100),Z1391,Z1391⟩,⟨Z2235,Z6845,Z2235,Z2235⟩,⟨Z3355,(R Z7484 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),Z4946,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1590,(R Z5650 u120 120),Z1590,Z1590⟩,⟨(R u57 Z2516 57),Z6946,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3570,Z7631,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,Z7695,(R u1 Z15 1)⟩,⟨(R Z911 u84 84),(R Z4991 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5682 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6988,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z265,Z3858,Z265,Z265⟩,⟨Z1082,(R Z5282 u120 120),Z1082,Z1082⟩,⟨Z1842,Z6715,Z1842,Z1842⟩,⟨(R (R Z2714 u84 84) u120 120),Z7155,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z447,Z4292,Z447,Z447⟩,⟨(R u121 Z1276 121),Z5432,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),(R Z6790 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3048 121),Z7324,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z649,Z4547,Z649,Z649⟩,⟨Z1433,(R Z5574 u120 120),Z1433,Z1433⟩,⟨(R u76 Z2278 76),Z6879,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3427,Z7516,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,Z7739,(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z5027,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1714,Z5723,Z1714,Z1714⟩,⟨Z2630,Z7036,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z312 7),Z4060,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1125 u118 118),Z5321,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1905,Z6732,Z1905,Z1905⟩,⟨(R (R Z2767 u118 118) u125 125),Z7202,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4358 u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1328,Z5465,Z1328,Z1328⟩,⟨(R (R Z2162 u46 46) u58 58),Z6808,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7366,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z705,(R Z4612 u120 120),Z705,Z705⟩,⟨Z1484,Z5602,Z1484,Z1484⟩,⟨Z2339,Z6898,Z2339,Z2339⟩,⟨Z3471,Z7576,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7778,(R u65 Z66 65)⟩,⟨(R u20 Z984 20),Z5200,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1759 u100 100),Z5781,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2656,(R Z7068 u80 80),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z331 71),(R Z4112 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5348,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z1951 104),Z6754,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u127 Z2868 127),Z7245,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z535,Z4408,Z535,Z535⟩,⟨Z1375,Z5511,Z1375,Z1375⟩,⟨Z2207,Z6829,Z2207,Z2207⟩,⟨Z3318,(R Z7434 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z754 u80 80),Z4716,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1554,Z5623,Z1554,Z1554⟩,⟨(R u112 Z2434 112),Z6926,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3527,Z7603,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3808,Z7852,Z141⟩,⟨Z1047,(R Z5244 u120 120),Z1047,Z1047⟩,⟨(R Z1813 u100 100),Z5826,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2672,Z7097,Z2672,Z2672⟩⟩,⟨⟨Z387,Z4235,Z387,Z387⟩,⟨(R u20 Z1201 20),Z5385,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u71 Z2016 71),Z6771,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z7298 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4459 u120 120),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1395,Z5536,Z1395,Z1395⟩,⟨Z2239,Z6850,Z2239,Z2239⟩,⟨Z3375,Z7491,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),Z4962,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1595 127),(R Z5658 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2535 121),Z6957,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,Z7637,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,Z7706,(R u65 Z20 65)⟩,⟨Z915,(R Z4998 u100 100),Z915,Z915⟩,⟨(R u1 Z1672 1),(R Z5693 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6997,Z2596,Z2596⟩⟩,⟨⟨Z269,Z3862,Z269,Z269⟩,⟨(R (R Z1100 u30 30) u54 54),Z5298,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1873,Z6719,Z1873,Z1873⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7167,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z459,(R Z4304 u120 120),Z459,Z459⟩,⟨Z1282,Z5437,Z1282,Z1282⟩,⟨(R u121 Z2119 121),Z6794,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),Z7332,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z653,Z4559,Z653,Z653⟩,⟨Z1447,Z5582,Z1447,Z1447⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6885,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3443,Z7524,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,Z7750,(R u1 Z36 1)⟩,⟨(R u20 Z972 20),Z5043,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1726,Z5745,Z1726,Z1726⟩,⟨Z2640,Z7046,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z318 71),Z4067,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5327,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,Z6738,Z1914,Z1914⟩,⟨Z2825,Z7213,Z2825,Z2825⟩⟩,⟨⟨Z491,Z4371,Z491,Z491⟩,⟨Z1346,(R Z5478 u120 120),Z1346,Z1346⟩,⟨Z2177,Z6812,Z2177,Z2177⟩,⟨(R u127 Z3255 127),Z7381,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4636,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5608,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6903,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3501,Z7585,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,Z7802,(R u65 Z70 65)⟩,⟨(R u20 Z988 20),Z5216,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1763,Z5790,Z1763,Z1763⟩,⟨Z2660,(R Z7073 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z335 7),Z4192,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R Z5353 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6758,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2885,Z7250,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z576 76),Z4416,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1379,(R Z5518 u120 120),Z1379,Z1379⟩,⟨Z2220,Z6833,Z2220,Z2220⟩,⟨Z3324,(R Z7446 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z4724 u120 120),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R Z1577 u63 63),(R Z5629 u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2443 127),(R Z6933 u80 80),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3533,Z7610,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z194,Z3824,Z194,Z194⟩,⟨Z1056,(R Z5249 u100 100),Z1056,Z1056⟩,⟨Z1817,Z5833,Z1817,Z1817⟩,⟨Z2677,Z7107,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),(R Z4244 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5395,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),Z6777,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z7303 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z609,Z4463,Z609,Z609⟩,⟨Z1401,Z5543,Z1401,Z1401⟩,⟨Z2244,Z6856,Z2244,Z2244⟩,⟨Z3382,Z7498,Z3382,Z3382⟩⟩,⟨⟨Z859,Z4971,Z859,Z859⟩,⟨Z1606,(R Z5664 u100 100),Z1606,Z1606⟩,⟨(R u121 Z2544 121),Z6963,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3596,Z7645,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7669,(R u1 Z4 1)⟩,⟨(R u20 Z879 20),Z4980,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1623,(R Z5672 u100 100),Z1623,Z1623⟩,⟨Z2560,Z6971,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3833,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z5265 u120 120),Z1072,Z1072⟩,⟨Z1827,Z5858,Z1827,Z1827⟩,⟨(R u20 Z2682 20),Z7133,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u65 Z427 65),Z4255,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5410,Z1235,Z1235⟩,⟨Z2083,(R Z6782 u80 80),Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7310,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,(R (R Z4502 u100 100) u120 120),Z632,Z632⟩,⟨(R u20 Z1412 20),Z5553,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2265 u12 12) u48 48),Z6862,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3390,Z7506,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,Z7716,(R u65 Z25 65)⟩,⟨Z928,Z5012,Z928,Z928⟩,⟨(R u65 Z1698 65),(R Z5700 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7009,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z295,Z3875,Z295,Z295⟩,⟨Z1105,(R Z5307 u120 120),Z1105,Z1105⟩,⟨Z1893,Z6724,Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),Z7179,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z467 76),Z4318,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5443 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6799,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3089 64),Z7349,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4583,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5590 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6890,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3451,Z7548,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,Z7764,(R u1 Z42 1)⟩,⟨(R u20 Z977 20),(R Z5054 u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1743,Z5759,Z1743,Z1743⟩,⟨Z2646,Z7058,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z324 71),Z4088,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5340 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1923,Z6745,Z1923,Z1923⟩,⟨(R Z2850 u63 63),Z7224,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z519,Z4383,Z519,Z519⟩,⟨Z1359,Z5497,Z1359,Z1359⟩,⟨(R (R Z2188 u110 110) u122 122),Z6819,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7409 u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4687,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5614 u120 120),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6918,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3515,Z7591,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,Z7815,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z996 20),Z5233,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1771,Z5805,Z1771,Z1771⟩,⟨Z2665,(R Z7080 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z342 7),Z4204,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1186,Z5367,Z1186,Z1186⟩,⟨(R u7 Z1995 7),(R Z6764 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z7275,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4434,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1388,(R Z5524 u100 100),Z1388,Z1388⟩,⟨Z2232,Z6841,Z2232,Z2232⟩,⟨Z3351,(R Z7461 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z821 1),(R Z4934 u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u127 Z1586 127),Z5645,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2509 57),(R Z6938 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,Z7628,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,Z7691,(R u1 Z12 1)⟩,⟨Z899,Z4985,Z899,Z899⟩,⟨(R u94 Z1634 94),(R (R Z5677 u100 100) u120 120),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6982,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3840,Z247,Z247⟩,⟨Z1076,Z5275,Z1076,Z1076⟩,⟨Z1834,(R Z5869 u120 120),Z1834,Z1834⟩,⟨(R u20 Z2686 20),Z7149,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z436,Z4275,Z436,Z436⟩,⟨(R u57 Z1248 57),(R Z5428 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),(R Z6786 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7320,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z644,Z4514,Z644,Z644⟩,⟨Z1427,(R Z5563 u120 120),Z1427,Z1427⟩,⟨(R u76 Z2272 76),Z6868,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3422,Z7513,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,Z7729,(R u65 Z29 65)⟩,⟨Z961,Z5021,Z961,Z961⟩,⟨(R u65 Z1704 65),(R Z5714 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z7020,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z304 7),Z3966,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u94 Z1113 94),(R Z5315 u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1900,Z6729,Z1900,Z1900⟩,⟨Z2761,(R Z7191 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R u76 Z477 76),Z4334,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1322,(R Z5452 u100 100),Z1322,Z1322⟩,⟨(R (R Z2157 u46 46) u58 58),Z6805,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3117,Z7358,Z3117,Z3117⟩⟩,⟨⟨(R u94 Z686 94),Z4603,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u94 Z1475 94),(R (R Z5595 u100 100) u120 120),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2332,Z6894,Z2332,Z2332⟩,⟨Z3458,Z7567,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3750,Z7772,(R u65 Z63 65)⟩,⟨(R u20 Z981 20),(R Z5196 u100 100),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1756,Z5766,Z1756,Z1756⟩,⟨Z2651,Z7064,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z328 71),Z4105,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5344,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6750,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2864,Z7240,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z526 76),Z4392,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1370,Z5504,Z1370,Z1370⟩,⟨Z2198,Z6823,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7416 u80 80),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4704,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5620,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6923,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3522,Z7596,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,Z7830,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,Z5239,Z1041,Z1041⟩,⟨Z1789,Z5812,Z1789,Z1789⟩,⟨Z2669,Z7092,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z366 71),Z4220,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u20 Z1195 20),(R Z5379 u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6768,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2947 57),(R Z7294 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4447,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1392,(R (R Z5529 u100 100) u120 120),Z1392,Z1392⟩,⟨Z2236,Z6846,Z2236,Z2236⟩,⟨Z3359,(R Z7488 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),Z4948,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1591,(R Z5653 u100 100),Z1591,Z1591⟩,⟨(R u57 Z2518 57),Z6948,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,Z7633,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3653,Z7696,(R u1 Z16 1)⟩,⟨(R Z912 u84 84),(R Z4992 u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1659,(R Z5683 u100 100),Z1659,Z1659⟩,⟨(R (R Z2586 u54 54) u58 58),Z6989,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z266,Z3859,Z266,Z266⟩,⟨Z1088,Z5283,Z1088,Z1088⟩,⟨(R Z1843 u40 40),(R Z6716 u80 80),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7156,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z450,Z4295,Z450,Z450⟩,⟨(R u121 Z1277 121),Z5433,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),(R Z6791 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7325,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z650,Z4548,Z650,Z650⟩,⟨(R u76 Z1436 76),Z5575,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u112 Z2280 112),Z6880,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3428,Z7518,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3715,Z7745,(R u65 Z33 65)⟩,⟨(R Z968 u84 84),Z5032,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1717,Z5730,Z1717,Z1717⟩,⟨Z2632,Z7040,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z315 7),Z4062,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5322,Z1129,Z1129⟩,⟨Z1908,(R Z6733 u80 80),Z1908,Z1908⟩,⟨(R (R Z2769 u118 118) u125 125),Z7203,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4360 u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u94 Z1331 94),(R Z5470 u120 120),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2164,Z6809,Z2164,Z2164⟩,⟨(R Z3121 u122 122),Z7368,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z707 7),Z4614,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,Z5603,Z1485,Z1485⟩,⟨(R (R Z2342 u110 110) u125 125),Z6899,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3472,Z7578,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,Z7780,(R u65 Z67 65)⟩,⟨(R u20 Z985 20),(R Z5205 u120 120),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1760 u100 100),(R Z5783 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2657,(R Z7069 u80 80),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z332 71),Z4113,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z5349 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z1954 104),Z6755,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 Z2869 127),Z7246,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z545,(R Z4411 u120 120),Z545,Z545⟩,⟨Z1376,Z5512,Z1376,Z1376⟩,⟨Z2210,Z6830,Z2210,Z2210⟩,⟨Z3319,(R Z7436 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z779 u12 12),(R Z4721 u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1555,Z5626,Z1555,Z1555⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6928,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3528,Z7605,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3809,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1049,Z5245,Z1049,Z1049⟩,⟨(R Z1814 u100 100),(R Z5829 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u20 Z2673 20),Z7100,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u1 Z389 1),Z4236,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1206,(R Z5387 u120 120),Z1206,Z1206⟩,⟨(R u71 Z2018 71),Z6772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z7299 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,(R Z4460 u120 120),Z599,Z599⟩,⟨(R u20 Z1396 20),(R Z5539 u120 120),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2240,Z6852,Z2240,Z2240⟩,⟨Z3376,Z7492,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z853 65),(R Z4963 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1597 127),(R (R Z5660 u100 100) u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2538 121),Z6960,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3593,Z7639,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,Z7708,(R u65 Z21 65)⟩,⟨(R Z916 u84 84),(R (R Z4999 u100 100) u120 120),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u65 Z1689 65),(R Z5694 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6998,Z2602,Z2602⟩⟩,⟨⟨Z270,Z3863,Z270,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5300 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1874,Z6720,Z1874,Z1874⟩,⟨Z2719,Z7168,Z2719,Z2719⟩⟩,⟨⟨Z460,Z4305,Z460,Z460⟩,⟨Z1288,Z5438,Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6795,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),Z7333,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,Z4566,Z654,Z654⟩,⟨Z1459,(R Z5584 u120 120),Z1459,Z1459⟩,⟨Z2295,(R Z6886 u80 80),Z2295,Z2295⟩,⟨Z3445,Z7529,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3727,Z7751,(R u1 Z37 1)⟩,⟨(R u20 Z973 20),(R Z5044 u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1729,(R Z5747 u120 120),Z1729,Z1729⟩,⟨Z2642,Z7050,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z319 71),Z4071,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5329,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1919,Z6739,Z1919,Z1919⟩,⟨Z2826,Z7216,Z2826,Z2826⟩⟩,⟨⟨Z493,Z4372,Z493,Z493⟩,⟨Z1347,Z5479,Z1347,Z1347⟩,⟨(R (R Z2183 u110 110) u122 122),Z6814,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u127 Z3256 127),Z7393,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4639 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5609,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2347 u125 125),Z6904,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,Z7586,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,Z7806,(R u65 Z71 65)⟩,⟨(R u20 Z989 20),(R Z5219 u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1764 u100 100),(R Z5793 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2661,(R Z7074 u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z336 7),Z4194,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z5354 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,Z6760,Z1977,Z1977⟩,⟨(R u64 Z2887 64),Z7254,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4422 u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1381,Z5519,Z1381,Z1381⟩,⟨Z2223,Z6835,Z2223,Z2223⟩,⟨Z3326,(R Z7449 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z811,Z4921,Z811,Z811⟩,⟨(R Z1579 u63 63),Z5630,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2444 127),(R Z6934 u80 80),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3534,Z7614,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R Z5250 u100 100),Z1058,Z1058⟩,⟨Z1820,(R Z5835 u120 120),Z1820,Z1820⟩,⟨Z2678,Z7111,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z418 65),Z4245,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5403,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z6778,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7305 u80 80),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z620,Z4464,Z620,Z620⟩,⟨(R u20 Z1403 20),Z5545,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2245,Z6857,Z2245,Z2245⟩,⟨Z3384,Z7499,Z3384,Z3384⟩⟩,⟨⟨Z864,Z4973,Z864,Z864⟩,⟨Z1612,(R Z5666 u100 100),Z1612,Z1612⟩,⟨(R u121 Z2547 121),Z6964,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,Z7650,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,Z7683,(R u1 Z6 1)⟩,⟨Z882,Z4981,Z882,Z882⟩,⟨(R u64 Z1624 64),(R Z5674 u100 100),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2563,Z6976,Z2563,Z2563⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3835,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1073,Z5266,Z1073,Z1073⟩,⟨Z1828,(R Z5860 u120 120),Z1828,Z1828⟩,⟨Z2683,Z7135,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z428 65),Z4262,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5412 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R Z6783 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z7313,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z635,(R (R Z4504 u100 100) u120 120),Z635,Z635⟩,⟨(R u76 Z1423 76),Z5555,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6863,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3412,Z7508,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,Z7719,(R u65 Z26 65)⟩,⟨Z943,Z5013,Z943,Z943⟩,⟨(R u65 Z1700 65),(R (R Z5702 u100 100) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7012,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨Z296,Z3881,Z296,Z296⟩,⟨(R u94 Z1107 94),Z5308,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1894,Z6725,Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),Z7181,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z469 76),Z4319,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u94 Z1315 94),(R Z5444 u100 100),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2131,Z6800,Z2131,Z2131⟩,⟨(R u64 Z3090 64),Z7351,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4584,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5592 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6891,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3454,Z7550,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,Z7766,(R u1 Z44 1)⟩,⟨(R u20 Z978 20),Z5193,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1744,Z5762,Z1744,Z1744⟩,⟨Z2647,Z7059,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z325 71),Z4091,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z5341,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1924,Z6746,Z1924,Z1924⟩,⟨(R Z2851 u63 63),Z7225,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z522 76),Z4387,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1363,(R Z5500 u120 120),Z1363,Z1363⟩,⟨Z2189,Z6820,Z2189,Z2189⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7412 u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4688,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5615,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6919,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3517,Z7593,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,Z7817,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z5235 u100 100),Z1023,Z1023⟩,⟨Z1773,(R Z5808 u120 120),Z1773,Z1773⟩,⟨Z2666,Z7082,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z361 71),(R Z4208 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u20 Z1187 20),(R Z5370 u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u7 Z1996 7),Z6765,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z7276,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4435,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1389,(R Z5526 u100 100),Z1389,Z1389⟩,⟨Z2233,Z6842,Z2233,Z2233⟩,⟨Z3352,(R Z7466 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),Z4935,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1588 127),(R Z5647 u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2512 57),(R Z6939 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,Z7629,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,Z7693,(R u1 Z13 1)⟩,⟨Z909,(R Z4988 u120 120),Z909,Z909⟩,⟨Z1637,(R Z5678 u100 100),Z1637,Z1637⟩,⟨(R (R Z2582 u54 54) u58 58),Z6984,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z262,Z3841,Z262,Z262⟩,⟨Z1077,Z5279,Z1077,Z1077⟩,⟨Z1838,Z6713,Z1838,Z1838⟩,⟨Z2694,Z7150,Z2694,Z2694⟩⟩,⟨⟨Z440,Z4283,Z440,Z440⟩,⟨(R u121 Z1265 121),Z5429,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2099 57),(R Z6787 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),Z7322,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z646,Z4530,Z646,Z646⟩,⟨(R u76 Z1430 76),Z5564,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 Z2274 112),Z6870,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3424,Z7514,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,Z7730,(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z5023,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1712,Z5715,Z1712,Z1712⟩,⟨Z2623,Z7023,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z305 7),Z4055,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 Z1116 94),Z5318,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1902,Z6730,Z1902,Z1902⟩,⟨Z2764,(R Z7195 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z478 76),Z4339,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u94 Z1325 94),(R Z5461 u120 120),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6806,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7359,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u94 Z695 94),(R Z4609 u120 120),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u94 Z1476 94),(R Z5596 u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2334,Z6895,Z2334,Z2334⟩,⟨Z3469,Z7568,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,Z7773,(R u65 Z64 65)⟩,⟨(R u20 Z982 20),Z5197,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1757,(R Z5776 u120 120),Z1757,Z1757⟩,⟨Z2652,Z7065,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z329 71),(R Z4110 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),Z5346,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6751,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2865 127),Z7241,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 Z529 76),Z4399,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1372,(R Z5506 u120 120),Z1372,Z1372⟩,⟨Z2204,Z6825,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7421 u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4712 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u94 Z1547 94),Z5621,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u112 Z2431 112),Z6924,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3524,Z7598,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,Z7831,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5241,Z1044,Z1044⟩,⟨Z1790,(R Z5814 u120 120),Z1790,Z1790⟩,⟨(R u20 Z2670 20),Z7093,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4223,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1197,Z5380,Z1197,Z1197⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6769,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7295 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4451,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1393,(R Z5530 u100 100),Z1393,Z1393⟩,⟨Z2237,Z6848,Z2237,Z2237⟩,⟨Z3372,Z7489,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z847 65),(R Z4949 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1592 127),(R Z5655 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2525 57),Z6953,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3574,Z7634,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,Z7703,(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z4994 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u1 Z1663 1),(R (R Z5684 u100 100) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2589,Z6990,Z2589,Z2589⟩⟩,⟨⟨Z267,Z3860,Z267,Z267⟩,⟨(R Z1097 u30 30),(R Z5289 u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1844 u40 40),Z6717,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7160,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z457,(R Z4301 u120 120),Z457,Z457⟩,⟨(R u121 Z1279 121),Z5434,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R Z6792 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7328,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z651,Z4554,Z651,Z651⟩,⟨(R u76 Z1439 76),Z5579,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6881,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3430,Z7520,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,Z7746,(R u65 Z34 65)⟩,⟨Z969,(R Z5033 u120 120),Z969,Z969⟩,⟨Z1723,(R Z5740 u120 120),Z1723,Z1723⟩,⟨Z2634,Z7042,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z316 7),Z4063,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5324 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1909,Z6735,Z1909,Z1909⟩,⟨(R (R Z2770 u118 118) u125 125),Z7204,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z482 76),Z4362,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1338 u122 122),Z5471,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2166,Z6810,Z2166,Z2166⟩,⟨(R (R Z3123 u122 122) u128 128),Z7375,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4616,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,(R Z5605 u120 120),Z1487,Z1487⟩,⟨(R (R Z2344 u110 110) u125 125),Z6900,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3473,Z7581,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z7799,(R u65 Z68 65)⟩,⟨(R u20 Z986 20),Z5206,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1761 u100 100),Z5784,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2658,(R Z7070 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z333 71),Z4115,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z5350,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1957,Z6756,Z1957,Z1957⟩,⟨(R Z2874 u120 120),Z7248,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4412 u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1377,Z5515,Z1377,Z1377⟩,⟨Z2216,Z6831,Z2216,Z2216⟩,⟨Z3321,(R Z7437 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z4722 u120 120),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1556,Z5627,Z1556,Z1556⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6930,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3530,Z7608,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3822,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1053,(R Z5247 u100 100),Z1053,Z1053⟩,⟨(R Z1815 u100 100),Z5830,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2675 20),Z7104,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4242 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,Z5388,Z1210,Z1210⟩,⟨(R u71 Z2019 71),Z6773,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R Z7300 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z602,Z4461,Z602,Z602⟩,⟨Z1398,Z5540,Z1398,Z1398⟩,⟨Z2241,Z6853,Z2241,Z2241⟩,⟨Z3378,Z7494,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z854 65),Z4964,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1598 127),(R Z5661 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2541 121),Z6961,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z7641,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,Z7709,(R u65 Z22 65)⟩,⟨Z917,(R Z5000 u100 100),Z917,Z917⟩,⟨(R u65 Z1692 65),(R (R Z5695 u100 100) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6999,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z271,Z3864,Z271,Z271⟩,⟨(R (R Z1102 u30 30) u54 54),Z5301,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1876,Z6721,Z1876,Z1876⟩,⟨Z2735,Z7170,Z2735,Z2735⟩⟩,⟨⟨(R Z461 u12 12),Z4306,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5439,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6796,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z7343,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z657,Z4571,Z657,Z657⟩,⟨Z1461,(R Z5587 u100 100),Z1461,Z1461⟩,⟨Z2306,Z6887,Z2306,Z2306⟩,⟨Z3446,Z7539,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,Z7752,(R u1 Z39 1)⟩,⟨(R u20 Z974 20),Z5045,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1732,Z5748,Z1732,Z1732⟩,⟨Z2643,Z7054,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z320 71),(R Z4076 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5332,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1920,Z6740,Z1920,Z1920⟩,⟨Z2831,Z7217,Z2831,Z2831⟩⟩,⟨⟨(R Z514 u12 12),(R Z4375 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1349,(R Z5485 u120 120),Z1349,Z1349⟩,⟨(R (R Z2185 u110 110) u122 122),Z6815,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u127 Z3257 127),(R Z7398 u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4640 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5611,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2401,Z6905,Z2401,Z2401⟩,⟨Z3505,Z7588,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3778,Z7807,Z87⟩,⟨(R u20 Z990 20),Z5220,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1765,Z5794,Z1765,Z1765⟩,⟨Z2662,(R Z7075 u80 80),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z337 7),Z4199,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,(R Z5357 u100 100),Z1177,Z1177⟩,⟨(R u7 Z1990 7),Z6761,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2896 64),Z7255,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4423 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1384,(R Z5521 u100 100),Z1384,Z1384⟩,⟨Z2224,Z6837,Z2224,Z2224⟩,⟨Z3335,(R Z7450 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z814 1),Z4929,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1583 127),(R Z5640 u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z6935 u80 80),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3550,Z7615,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1062,(R Z5252 u100 100),Z1062,Z1062⟩,⟨Z1821,(R Z5854 u120 120),Z1821,Z1821⟩,⟨(R u20 Z2679 20),Z7121,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u65 Z421 65),Z4246,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u120 120),(R Z5405 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z6779 u80 80),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨Z3018,Z7307,Z3018,Z3018⟩⟩,⟨⟨Z621,(R Z4470 u100 100),Z621,Z621⟩,⟨(R u20 Z1405 20),(R Z5548 u120 120),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2250,Z6859,Z2250,Z2250⟩,⟨Z3385,Z7501,Z3385,Z3385⟩⟩,⟨⟨Z871,(R Z4976 u120 120),Z871,Z871⟩,⟨Z1614,(R Z5667 u100 100),Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z6965,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z7660,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,Z7689,(R u1 Z7 1)⟩,⟨Z883,Z4982,Z883,Z883⟩,⟨(R u64 Z1626 64),(R Z5675 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2570,Z6978,Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3837,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1074,Z5268,Z1074,Z1074⟩,⟨Z1832,Z5864,Z1832,Z1832⟩,⟨(R u20 Z2684 20),Z7138,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u65 Z430 65),Z4263,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5413,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z6784 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z7316,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z638,(R Z4506 u100 100),Z638,Z638⟩,⟨Z1424,(R Z5556 u120 120),Z1424,Z1424⟩,⟨(R (R Z2268 u12 12) u48 48),Z6865,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3413,Z7510,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3679,Z7721,(R u65 Z27 65)⟩,⟨Z956,(R Z5018 u120 120),Z956,Z956⟩,⟨(R u65 Z1701 65),(R Z5703 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z7014,Z2613,Z2613⟩⟩,⟨⟨Z297,Z3898,Z297,Z297⟩,⟨Z1108,(R Z5310 u120 120),Z1108,Z1108⟩,⟨Z1897,Z6727,Z1897,Z1897⟩,⟨Z2757,Z7184,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z470 76),Z4326,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1316,(R Z5445 u100 100),Z1316,Z1316⟩,⟨Z2136,Z6802,Z2136,Z2136⟩,⟨Z3091,Z7353,Z3091,Z3091⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4590,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5593 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6892,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3455,Z7562,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7768,(R u1 Z45 1)⟩,⟨(R u20 Z979 20),Z5194,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1746,Z5763,Z1746,Z1746⟩,⟨Z2648,Z7060,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z326 71),Z4103,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z5342,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1931,Z6748,Z1931,Z1931⟩,⟨(R u127 Z2862 127),Z7227,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u76 Z523 76),Z4388,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1368,Z5501,Z1368,Z1368⟩,⟨Z2194,Z6821,Z2194,Z2194⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7413 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4699 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5617,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u112 Z2428 112),Z6920,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3519,Z7594,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,Z7828,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5237,Z1032,Z1032⟩,⟨Z1787,Z5809,Z1787,Z1787⟩,⟨Z2667,Z7083,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z363 71),Z4215,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 Z1193 20),Z5371,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1997 7),Z6766,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7288,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4436,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1390,(R Z5527 u100 100),Z1390,Z1390⟩,⟨Z2234,Z6844,Z2234,Z2234⟩,⟨Z3353,(R Z7472 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),Z4937,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 Z1589 127),Z5648,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2515 57),(R Z6942 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3569,Z7630,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,Z7694,(R u1 Z14 1)⟩,⟨Z910,Z4989,Z910,Z910⟩,⟨(R u94 Z1643 94),(R Z5681 u100 100),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2584 u58 58),Z6985,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z264,Z3854,Z264,Z264⟩,⟨Z1079,Z5281,Z1079,Z1079⟩,⟨(R Z1839 u40 40),Z6714,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7152,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z446,Z4284,Z446,Z446⟩,⟨(R u121 Z1274 121),(R Z5431 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),(R Z6789 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3047 121),Z7323,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z647,(R Z4544 u120 120),Z647,Z647⟩,⟨(R u76 Z1432 76),Z5572,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6872,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3425,Z7515,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,Z7734,(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R Z5026 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1713,(R Z5722 u120 120),Z1713,Z1713⟩,⟨Z2626,Z7032,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z306 7),Z4059,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u94 Z1119 94),Z5319,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1903,Z6731,Z1903,Z1903⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7200 u80 80),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z479 76),Z4340,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u94 Z1326 94),Z5462,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6807,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7360,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4610 u120 120),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u94 Z1481 94),Z5599,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2336,Z6897,Z2336,Z2336⟩,⟨Z3470,Z7569,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,Z7774,(R u65 Z65 65)⟩,⟨(R u20 Z983 20),Z5199,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨Z2655,Z7066,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z330 71),(R Z4111 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5347,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6753,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u127 Z2866 127),Z7244,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z531,Z4403,Z531,Z531⟩,⟨Z1373,(R Z5509 u100 100),Z1373,Z1373⟩,⟨Z2206,Z6827,Z2206,Z2206⟩,⟨Z3317,(R Z7427 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z751 71),Z4715,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,(R Z5622 u120 120),Z1553,Z1553⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6925,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3525,Z7599,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,Z7832,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z5243,Z1046,Z1046⟩,⟨Z1791,(R Z5825 u120 120),Z1791,Z1791⟩,⟨Z2671,Z7096,Z2671,Z2671⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4232,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u20 Z1200 20),Z5384,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6770,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2955 121),(R Z7297 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4458 u120 120),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1394,Z5533,Z1394,Z1394⟩,⟨Z2238,Z6849,Z2238,Z2238⟩,⟨Z3373,Z7490,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),Z4950,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1594 127),(R Z5657 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2530,Z6955,Z2530,Z2530⟩,⟨Z3589,Z7636,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,Z7705,(R u65 Z19 65)⟩,⟨(R Z914 u84 84),(R Z4996 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u1 Z1666 1),(R Z5685 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2590,Z6994,Z2590,Z2590⟩⟩,⟨⟨Z268,Z3861,Z268,Z268⟩,⟨(R (R Z1098 u30 30) u54 54),Z5290,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1871,Z6718,Z1871,Z1871⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7161,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z458,(R Z4303 u120 120),Z458,Z458⟩,⟨(R u121 Z1280 121),Z5435,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z6793,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7330,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z652,Z4555,Z652,Z652⟩,⟨(R Z1442 u84 84),(R Z5581 u120 120),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u76 Z2284 76),Z6884,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3441,Z7521,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z7748,Z35⟩,⟨(R u20 Z971 20),Z5034,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1724,Z5741,Z1724,Z1724⟩,⟨Z2635,Z7045,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z317 7),Z4064,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5325,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,Z6737,Z1911,Z1911⟩,⟨(R Z2771 u125 125),Z7205,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z486,Z4364,Z486,Z486⟩,⟨Z1341,Z5476,Z1341,Z1341⟩,⟨Z2171,Z6811,Z2171,Z2171⟩,⟨(R u127 Z3254 127),Z7379,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4631,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1499 u125 125),Z5606,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6901,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3475,Z7584,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,Z7801,(R u65 Z69 65)⟩,⟨(R u20 Z987 20),(R Z5210 u100 100),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R Z1762 u100 100),(R Z5786 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2659,(R Z7072 u80 80),Z2659,Z2659⟩⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,⟨(R u71 Z1172 71),(R Z5352 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z1963 104),Z6757,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u64 Z2883 64),Z7249,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4415,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1378,Z5517,Z1378,Z1378⟩,⟨Z2217,Z6832,Z2217,Z2217⟩,⟨Z3323,(R Z7442 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z4723 u120 120),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1574,Z5628,Z1574,Z1574⟩,⟨(R u127 Z2439 127),(R Z6932 u80 80),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3531,Z7609,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3823,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1054,(R Z5248 u100 100),Z1054,Z1054⟩,⟨(R Z1816 u100 100),(R Z5832 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u20 Z2676 20),Z7105,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4243 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),(R Z5394 u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2021 71),Z6775,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),(R Z7301 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z605,Z4462,Z605,Z605⟩,⟨(R u20 Z1399 20),Z5542,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2242,Z6854,Z2242,Z2242⟩,⟨Z3380,Z7497,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z856 65),Z4970,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1600,(R Z5663 u100 100),Z1600,Z1600⟩,⟨(R u121 Z2542 121),Z6962,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,Z7643,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,Z7710,(R u65 Z23 65)⟩,⟨(R u20 Z922 20),(R Z5009 u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u65 Z1694 65),(R Z5696 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7002,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,⟨Z1103,(R Z5304 u120 120),Z1103,Z1103⟩,⟨Z1877,Z6722,Z1877,Z1877⟩,⟨(R (R Z2740 u54 54) u61 61),Z7174,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z462 u12 12),Z4307,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5440 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6797,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z7345,Z3071,Z3071⟩⟩,⟨⟨Z663,(R Z4579 u120 120),Z663,Z663⟩,⟨Z1464,(R Z5588 u100 100),Z1464,Z1464⟩,⟨Z2310,Z6888,Z2310,Z2310⟩,⟨Z3447,Z7542,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7756,(R u1 Z40 1)⟩,⟨(R u20 Z975 20),Z5049,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1734,(R Z5750 u120 120),Z1734,Z1734⟩,⟨Z2644,Z7055,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z321 71),Z4078,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R Z5337 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1921,Z6741,Z1921,Z1921⟩,⟨Z2832,Z7218,Z2832,Z2832⟩⟩,⟨⟨(R Z515 u12 12),(R Z4376 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1352,Z5486,Z1352,Z1352⟩,⟨(R Z2186 u122 122),Z6816,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7400 u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4644,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5612,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R Z2423 u48 48),Z6906,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3509,Z7589,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z88,Z3780,Z7813,Z88⟩,⟨(R u20 Z992 20),Z5226,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1767,Z5803,Z1767,Z1767⟩,⟨Z2663,(R Z7078 u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z339 7),Z4202,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R (R Z5360 u100 100) u120 120),Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z6762,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2901 u40 40) u54 54),Z7263,(R (R Z2901 u40 40) u54 54),(R (R Z2901 u40 40) u54 54)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4424 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1385,(R Z5522 u100 100),Z1385,Z1385⟩,⟨Z2226,Z6839,Z2226,Z2226⟩,⟨Z3337,(R Z7451 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z817 1),Z4931,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1584,Z5641,Z1584,Z1584⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R Z6936 u80 80),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,⟨Z3563,Z7616,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R (R Z5255 u100 100) u120 120),Z1067,Z1067⟩,⟨Z1822,Z5855,Z1822,Z1822⟩,⟨Z2680,Z7126,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z422 65),Z4247,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5406,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6780 u80 80),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u57 Z3020 57),Z7308,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,(R Z4473 u100 100),Z625,Z625⟩,⟨Z1407,Z5549,Z1407,Z1407⟩,⟨Z2256,Z6860,Z2256,Z2256⟩,⟨Z3386,Z7503,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z875 20),Z4977,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u64 Z1615 64),(R (R Z5669 u100 100) u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2550 121),Z6968,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3611,Z7663,Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35680 ok35680)
