import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s16138 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053968763756265500) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 7674755336560062316552) (lf 16040452267) (lf 16040452267)) (lf 1859683) (lf 9328721948)) (node (node (lf 1695889) (lf 1144031961552699444) (lf 1695889) (lf 1695889)) (node (lf 14161584323) (lf 675621314274443284) (lf 14161584323) (lf 14161584323)) (lf 131407411765419) (lf 136348770959418)) (node (node (lf 1677910037) (lf 1117004865827602504) (lf 1677910037) (lf 1677910037)) (node (lf 114912724082885) (lf 6272640667264605274138) (lf 114912724082885) (lf 114912724082885)) (lf 17114783927) (lf 954846689523630104)) (node (node (lf 11476983971) (lf 9372063005305799114848) (lf 11476983971) (lf 11476983971)) (node (lf 1108004270018969750) (lf 1071967769371410506) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3359063) (lf 9150620972045170425880))) (node (node (node (lf 872488965) (lf 136347495497772) (lf 872488965) (lf 872488965)) (node (lf 1387137825643986964) (lf 7305577262904345001996) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1603338648727093284) (lf 9328558124)) (node (node (lf 10805715085) (lf 100060390441014) (lf 10805715085) (lf 10805715085)) (node (lf 117111747289221) (lf 7305631310497920057364) (lf 117111747289221) (lf 117111747289221)) (lf 132507192058063) (lf 981896878281670732)) (node (node (lf 720660063086346376) (lf 1117015860944044104) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 62128917192777) (lf 6272640672762163413028) (lf 62128917192777) (lf 62128917192777)) (lf 140204310388927) (lf 918817891967991832)) (node (node (lf 127005875364007) (lf 7453115184498247565320) (lf 127005875364007) (lf 127005875364007)) (lf 66526963769417) (lf 3391851) (lf 125351036878876))) (node (node (node (lf 1122439) (lf 1080963973643681844) (lf 1122439) (lf 1122439)) (node (lf 3691421721) (lf 7231817308207136849932) (lf 3691421721) (lf 3691421721)) (lf 135805189808295) (lf 123154362794036)) (node (node (lf 14161207443) (lf 8634031089679745056822) (lf 14161207443) (lf 14161207443)) (node (lf 40136939708425) (lf 5903651740395191353366) (lf 40136939708425) (lf 40136939708425)) (lf 13577312605488242360368) (lf 1008923973604081750)) (node (node (lf 15944730714125) (lf 9150621000632472748108) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295916739) (lf 765703203097755686) (lf 14295916739) (lf 14295916739)) (lf 3227927) (lf 8412535036313332006936)) (node (node (lf 7046832165) (lf 675614717204676616) (lf 7046832165) (lf 7046832165)) (lf 1117015867454570648) (lf 3424633) (lf 1144014369366392860))) (node (node (node (lf 1269899) (lf 954875276826345524) (lf 1269899) (lf 1269899)) (node (lf 69823216705567) (lf 7453232280287582666764) (lf 69823216705567) (lf 69823216705567)) (lf 62129454227529) (lf 1053942377691824182)) (node (node (lf 116558434312324) (lf 9150620988537844842550) (lf 116558434312324) (lf 116558434312324)) (node (lf 99739700883462732043010058) (lf 8781505945485701529622) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023543) (lf 1144037459715145824)) (node (node (lf 87046200935750735069642768) (lf 9371999948313946046548) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117112082825364) (lf 891806191687614506) (lf 117112082825364) (lf 117112082825364)) (lf 3522861) (lf 7822338305145354944536)) (node (node (lf 26941055131685) (lf 7453232278088559411208) (lf 26941055131685) (lf 26941055131685)) (lf 696397) (lf 819738704393715736) (lf 981901273039798300)))) (node (node (node (node (lf 1204357) (lf 1080992560946429980) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 8781559980984648679432) (lf 1450033) (lf 1450033)) (lf 15504023779) (lf 117657073008668)) (node (node (lf 1302663) (lf 1144034160575987764) (lf 1302663) (lf 1302663)) (node (lf 15235342531) (lf 6272586620770541846548) (lf 15235342531) (lf 15235342531)) (lf 129207784521898) (lf 116557292929096)) (node (node (lf 5972893719) (lf 1026937269984591944) (lf 5972893719) (lf 5972893719)) (node (lf 114362968211596) (lf 765696605356900378) (lf 114362968211596) (lf 114362968211596)) (lf 9372063017957162926262) (lf 1026904284635299864)) (node (node (lf 3557138469) (lf 9150639029324633423974) (lf 3557138469) (lf 3557138469)) (lf 48934106603593) (lf 3318163) (lf 3490021404))) (node (node (node (lf 10000343173) (lf 1117015860944044076) (lf 10000343173) (lf 10000343173)) (node (lf 4228309015) (lf 5682272791614206427148) (lf 4228309015) (lf 4228309015)) (lf 125909249589412) (lf 119856096297004)) (node (node (lf 11879456905) (lf 1008906378532159542) (lf 11879456905) (lf 11879456905)) (node (lf 954875284410613892) (lf 7453223277486374420500) (lf 954875284410613892) (lf 954875284410613892)) (lf 140203773485287) (lf 963886877550231636)) (node (node (lf 972865490711117960) (lf 1080990361923141704) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 132506252353741) (lf 747687705076613156) (lf 132506252353741) (lf 132506252353741)) (lf 17114710206) (lf 1008889885857579032)) (node (node (lf 3288653861) (lf 7010429355525432049672) (lf 3288653861) (lf 3288653861)) (lf 136903762043093) (lf 3285391) (lf 136347495333916))) (node (node (node (lf 1677860873) (lf 116553870164020) (lf 1677860873) (lf 1677860873)) (node (lf 8120623129) (lf 6051252709085342334988) (lf 8120623129) (lf 8120623129)) (lf 9076870067985174806694) (lf 136348770959412)) (node (node (lf 1220629) (lf 8486466144289054965814) (lf 1220629) (lf 1220629)) (node (lf 57730333745223) (lf 7674539171474529533974) (lf 57730333745223) (lf 57730333745223)) (lf 16175186096) (lf 1144031962425442390)) (node (node (lf 2080595991) (lf 9150548947436481200212) (lf 2080595991) (lf 2080595991)) (node (lf 14430134419) (lf 7453340380972290916390) (lf 14430134419) (lf 14430134419)) (lf 3244315) (lf 954846689523875864)) (node (node (lf 401417) (lf 7453178234893030866952) (lf 401417) (lf 401417)) (lf 14698561738) (lf 3187075) (lf 116553870278684))) (node (node (node (lf 42334217805837) (lf 963886874261880884) (lf 42334217805837) (lf 42334217805837)) (node (lf 17114325175) (lf 7453340366678639755276) (lf 17114325175) (lf 17114325175)) (lf 7047258185) (lf 1144014370239397942)) (node (node (lf 118207768879251) (lf 112155286896698) (lf 118207768879251) (lf 118207768879251)) (node (lf 129207314784459) (lf 891795196571336726) (lf 129207314784459) (lf 129207314784459)) (lf 8121147447) (lf 1117019160485757030)) (node (node (lf 123705863954585) (lf 9150566962934502342742) (lf 123705863954585) (lf 123705863954585)) (node (lf 47834326425623) (lf 1071953475720249392) (lf 47834326425623) (lf 47834326425623)) (lf 3522869) (lf 8412670144302153367576)) (node (node (lf 1351106279510458404) (lf 8781397851398063046664) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 53332690034775) (lf 918817896196046872) (lf 981902372551442460)))) (node (node (node (node (lf 1335431) (lf 1144050653250650140) (lf 1335431) (lf 1335431)) (node (lf 16174686383) (lf 972852293282758664) (lf 16174686383) (lf 16174686383)) (lf 15772475619) (lf 128652189450268)) (node (node (lf 1695903) (lf 1117015860944044084) (lf 1695903) (lf 1695903)) (node (lf 46734412161093) (lf 7453178241490100633620) (lf 46734412161093) (lf 46734412161093)) (lf 69826572574823) (lf 123154631229512)) (node (node (lf 2214797321) (lf 981902372551442504) (lf 2214797321) (lf 2214797321)) (node (lf 14027448523) (lf 909811794104107034) (lf 14027448523) (lf 14027448523)) (lf 2040054) (lf 1143997876691763224)) (node (node (lf 11074289796) (lf 9372063010803357253738) (lf 11074289796) (lf 11074289796)) (lf 53332287348761) (lf 3424613) (lf 100059182432284))) (node (node (node (lf 11074117765) (lf 918834384642424884) (lf 11074117765) (lf 11074117765)) (node (lf 100617327796375) (lf 6493929530858903093260) (lf 100617327796375) (lf 100617327796375)) (lf 61029808136231) (lf 136348770959404)) (node (node (lf 14027202705) (lf 1116992771199664182) (lf 14027202705) (lf 14027202705)) (node (lf 56630687899719) (lf 7453340371076686266388) (lf 56630687899719) (lf 56630687899719)) (lf 9372026984762366017742) (lf 1053958870366240852)) (node (node (lf 85232590831888008332066826) (lf 1117021358502264904) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1008921229322190992) (lf 792723701350400036) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3195149) (lf 1080947480969248792)) (node (node (lf 401447) (lf 666607517949919240) (lf 401447) (lf 401447)) (lf 136903762043033) (lf 3457393) (lf 954863182198259740))) (node (node (node (lf 79174032212100) (lf 116553870278708) (lf 79174032212100) (lf 79174032212100)) (node (lf 991257) (lf 7231844329804901122060) (lf 991257) (lf 991257)) (lf 7047274597) (lf 954863185621057590)) (node (node (lf 46732801187861) (lf 9150566945342316298294) (lf 46732801187861) (lf 46732801187861)) (node (lf 57730333810761) (lf 6272631657866327261206) (lf 57730333810761) (lf 57730333810761)) (lf 1666396739890462770) (lf 1080983766665396314)) (node (node (lf 10805829783) (lf 9150593983432754987092) (lf 10805829783) (lf 10805829783)) (node (lf 5704933445) (lf 7969885243834116915238) (lf 5704933445) (lf 5704933445)) (lf 3244321) (lf 963853888912949272)) (node (node (lf 1400875) (lf 6272631650169745866760) (lf 1400875) (lf 1400875)) (lf 120410617757850) (lf 3383707) (lf 125351037042716))) (node (node (node (lf 112159850864778) (lf 1035944469373550644) (lf 112159850864778) (lf 112159850864778)) (node (lf 1564849) (lf 6124994653782087483412) (lf 1564849) (lf 1564849)) (lf 8121032777) (lf 117657073008698)) (node (node (lf 118209782145171) (lf 1080980466318344250) (lf 118209782145171) (lf 118209782145171)) (node (lf 8634058124478226456714) (lf 6125039693076896153626) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7986798679) (lf 1117021359777448042)) (node (node (lf 1008894837821472912) (lf 9371981935014948159574) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 103367511432038939215151126) (lf 909835983359918150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522875) (lf 9371900836136794882072)) (node (node (lf 4228243499) (lf 7969786148149640167432) (lf 4228243499) (lf 4228243499)) (lf 105784551419033653416149022) (lf 1116976279800709144) (lf 1008926169741606940)))) (node (node (node (node (lf 1335443) (lf 139646432870444) (lf 1335443) (lf 1335443)) (node (lf 3959857203) (lf 6124985642184786214924) (lf 3959857203) (lf 3959857203)) (lf 1876069) (lf 136347495137291)) (node (node (lf 1140957193) (lf 1144039658134208564) (lf 1140957193) (lf 1140957193)) (node (lf 117111747289283) (lf 6125039689778361270292) (lf 117111747289283) (lf 117111747289283)) (lf 140203907735787) (lf 136348770959432)) (node (node (lf 84122774184073) (lf 1117010363385823304) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040714443) (lf 7453232291282698944544) (lf 16040714443) (lf 16040714443)) (lf 69826438225983) (lf 1116976278525018136)) (node (node (lf 15302172804) (lf 5903588682303826657288) (lf 15302172804) (lf 15302172804)) (lf 53332287332425) (lf 3408231) (lf 116553870114844))) (node (node (node (lf 13221798021) (lf 1008906378532012084) (lf 13221798021) (lf 13221798021)) (node (lf 1107986125593821334) (lf 6051225687487578062860) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 131407143526567) (lf 9060286516)) (node (node (lf 10134659219) (lf 8633995060882726027318) (lf 10134659219) (lf 10134659219)) (node (lf 1035941177349128326) (lf 891794096388620308) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9372022478413690945710) (lf 1144030862645379156)) (node (node (lf 119857170497674) (lf 9150566957436944203852) (lf 119857170497674) (lf 119857170497674)) (node (lf 5839167571) (lf 7674755351953225105444) (lf 5839167571) (lf 5839167571)) (lf 3211535) (lf 7822239225953552613400)) (node (node (lf 860199) (lf 6272568599774962565128) (lf 860199) (lf 860199)) (lf 136904298930329) (lf 3424627) (lf 1026920777309929500))) (node (node (node (lf 221195) (lf 126450682888244) (lf 221195) (lf 221195)) (node (lf 1414162721943142426) (lf 6272631652368769122316) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 66527500755017) (lf 981884783653765174)) (node (node (lf 83572884127876) (lf 8855446061760190873654) (lf 83572884127876) (lf 83572884127876)) (node (lf 99135754527527676485877828) (lf 8781397859094644441110) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1859795) (lf 1144034161448697946)) (node (node (lf 12819095703) (lf 9150621005030519259220) (lf 12819095703) (lf 12819095703)) (node (lf 117112149942421) (lf 91266445197350) (lf 117112149942421) (lf 117112149942421)) (lf 3195179) (lf 1035911484024619032)) (node (node (lf 95668988559498) (lf 738665111987978248) (lf 95668988559498) (lf 95668988559498)) (lf 745501) (lf 3506559) (lf 954875276826345500))) (node (node (node (lf 1187979) (lf 1144030862041055284) (lf 1187979) (lf 1187979)) (node (lf 12752126112) (lf 7231799298206673846292) (lf 12752126112) (lf 12752126112)) (lf 1630363545429098538) (lf 126453166161978)) (node (node (lf 7896026202252887867526) (lf 1117024657037197370) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 44535388921925) (lf 7305631313796454940698) (lf 44535388921925) (lf 44535388921925)) (lf 16712130775) (lf 83566373601304)) (node (node (lf 11208532131) (lf 9372063002007264231514) (lf 11208532131) (lf 11208532131)) (node (lf 1108004270019068102) (lf 972886378143219782) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3457353) (lf 8265123213309972791320)) (node (node (lf 12819243183) (lf 7674737322161552801800) (lf 12819243183) (lf 12819243183)) (lf 15101264080) (lf 9328558108) (lf 1026943867054456860))))) (node (node (node (node (node (lf 286739) (lf 1080990361923141660) (lf 286739) (lf 286739)) (node (lf 12819226791) (lf 7969903241739952013320) (lf 12819226791) (lf 12819226791)) (lf 6913040483) (lf 112159514787868)) (node (node (lf 1302667) (lf 1008926169741606964) (lf 1302667) (lf 1302667)) (node (lf 15235326147) (lf 675621314945531924) (lf 15235326147) (lf 15235326147)) (lf 130857656139978) (lf 139647037456442)) (node (node (lf 18143619768329) (lf 963886874261880904) (lf 18143619768329) (lf 18143619768329)) (node (lf 114362968260804) (lf 7453232287984164061210) (lf 114362968260804) (lf 114362968260804)) (lf 16577781975) (lf 963853888912588824)) (node (node (lf 12013854883) (lf 8855473108646722584676) (lf 12013854883) (lf 12013854883)) (node (lf 1108003719927611542) (lf 972891875701358672) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490135) (lf 9150638986443679940632))) (node (node (node (lf 1409392645) (lf 1080980466318344236) (lf 1409392645) (lf 1409392645)) (node (lf 1499191) (lf 7453151215494289850380) (lf 1499191) (lf 1499191)) (lf 125909316706469) (lf 100064886702124)) (node (node (lf 11879456909) (lf 1008906378532044854) (lf 11879456909) (lf 11879456909)) (node (lf 125907840311429) (lf 7453205263087864905748) (lf 125907840311429) (lf 125907840311429)) (lf 132507192058031) (lf 1053954472319729740)) (node (node (lf 972865490711134356) (lf 1035953265466703944) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 123709085573325) (lf 6494001601647080685604) (lf 123709085573325) (lf 123709085573325)) (lf 17114775790) (lf 954846689523826712)) (node (node (lf 1035923583015338118) (lf 5534689829625983565832) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 66526963769369) (lf 3441003) (lf 126450682724380))) (node (node (node (lf 1237127) (lf 1116992771199516724) (lf 1237127) (lf 1237127)) (node (lf 8120623157) (lf 7305604284502109274124) (lf 8120623157) (lf 8120623157)) (lf 1108016365720846534) (lf 125353654517812)) (node (node (lf 12013756563) (lf 9150539923744552026166) (lf 12013756563) (lf 12013756563)) (node (lf 48933703852103) (lf 6272586621870053474326) (lf 48933703852103) (lf 48933703852103)) (lf 1657386792259289136) (lf 1053959969877868630)) (node (node (lf 18143888187405) (lf 8265105231896812109908) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295916691) (lf 7453277330577507614758) (lf 14295916691) (lf 14295916691)) (lf 3293463) (lf 8633895965198249279512)) (node (node (lf 303113) (lf 675614717875765256) (lf 303113) (lf 303113)) (lf 1117015867454554264) (lf 3449251) (lf 136347495383068))) (node (node (node (lf 1400971) (lf 981896874993221684) (lf 1400971) (lf 1400971)) (node (lf 11732412989545260630046) (lf 7453250294686092181516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7584161893) (lf 1116992772206690358)) (node (node (lf 47832447000599) (lf 8855491097756464660534) (lf 47832447000599) (lf 47832447000599)) (node (lf 120410416455883) (lf 7674728322658879438870) (lf 120410416455883) (lf 120410416455883)) (lf 8523817079) (lf 1144037459983581280)) (node (node (lf 10625756950164884652048) (lf 9150666041026793046100) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 118761551593620) (lf 972870984309342250) (lf 118761551593620) (lf 118761551593620)) (lf 3375413) (lf 7896161310237346398232)) (node (node (lf 26941055131661) (lf 7969741112153366380552) (lf 26941055131661) (lf 26941055131661)) (lf 696349) (lf 83571943882776) (lf 1008922871206674460)))) (node (node (node (node (lf 1335429) (lf 1117021358502264860) (lf 1335429) (lf 1335429)) (node (lf 3288719405) (lf 7969930263337716285448) (lf 3288719405) (lf 3288719405)) (lf 15772459235) (lf 119856096296988)) (node (node (lf 1433735) (lf 1026943867054456884) (lf 1433735) (lf 1433735)) (node (lf 15235375299) (lf 7010456383720266088468) (lf 15235375299) (lf 15235375299)) (lf 1957999) (lf 116557561364552)) (node (node (lf 2214797333) (lf 1053958868151468104) (lf 2214797333) (lf 2214797333)) (node (lf 6376005711) (lf 891797394923503642) (lf 6376005711) (lf 6376005711)) (lf 2039929) (lf 1035911484024258584)) (node (node (lf 6778363941) (lf 9150666050922397696102) (lf 6778363941) (lf 6778363941)) (lf 66526426882133) (lf 3514795) (lf 100059182366748))) (node (node (node (lf 11074084997) (lf 1117024657037197356) (lf 11074084997) (lf 11074084997)) (node (lf 3691307031) (lf 5903633720499123699724) (lf 3691307031) (lf 3691307031)) (lf 15369535652) (lf 126453166161964)) (node (node (lf 14026940553) (lf 1035927976699035702) (lf 14026940553) (lf 14026940553)) (node (lf 1026937276495052932) (lf 7453232284685629177876) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 131407411994831) (lf 981901276328181844)) (node (node (lf 1269787) (lf 1117019159478976584) (lf 1269787) (lf 1269787)) (node (lf 123709085556881) (lf 7453250307880231714852) (lf 123709085556881) (lf 123709085556881)) (lf 3318163) (lf 1026904284635496472)) (node (node (lf 319525) (lf 7305577260705321746440) (lf 319525) (lf 319525)) (lf 119311441764505) (lf 3375473) (lf 139646432870428))) (node (node (node (lf 4899151881) (lf 119852807700532) (lf 4899151881) (lf 4899151881)) (node (lf 434201) (lf 6125039685380314759180) (lf 434201) (lf 434201)) (lf 62129454243941) (lf 139647037456436)) (node (node (lf 29139004497941) (lf 8634040096878999814198) (lf 29139004497941) (lf 29139004497941)) (node (lf 48933166964745) (lf 693636812295585814) (lf 48933166964745) (lf 48933166964745)) (lf 132507124760752) (lf 1008926172627337306)) (node (node (lf 4228112411) (lf 8265123246295321624660) (lf 4228112411) (lf 4228112411)) (node (lf 14698569923) (lf 855775194974240806) (lf 14698569923) (lf 14698569923)) (lf 3277083) (lf 1116976278525132824)) (node (node (lf 860209) (lf 7453205256490795139080) (lf 860209) (lf 860209)) (lf 14698561690) (lf 3219847) (lf 117653516124188))) (node (node (node (lf 80999653353768227677749252) (lf 981901273039798324) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 17114325167) (lf 1071933684510949388) (lf 17114325167) (lf 17114325167)) (lf 66528037642313) (lf 9060286522)) (node (node (lf 100615985504407) (lf 116553870278714) (lf 100615985504407) (lf 100615985504407)) (node (lf 129207314768067) (lf 972859989193064470) (lf 129207314768067) (lf 129207314768067)) (lf 8523800679) (lf 1117019160754192486)) (node (node (lf 15100813471) (lf 8486511197877514797142) (lf 15100813471) (lf 15100813471)) (node (lf 52232641372183) (lf 891817186803892286) (lf 52232641372183) (lf 52232641372183)) (lf 3359035) (lf 8486457120597125791768)) (node (node (lf 1351106279510458380) (lf 6494019600652427411464) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 69825498701915) (lf 963853892201398296) (lf 1080981565829988380)))) (node (node (node (node (lf 1204363) (lf 116553870114860) (lf 1204363) (lf 1204363)) (node (lf 16174686353) (lf 1071931485487693832) (lf 16174686353) (lf 16174686353)) (lf 15504007363) (lf 131950724382748)) (node (node (lf 1695919) (lf 1144037459110920244) (lf 1695919) (lf 1695919)) (node (lf 55530505183301) (lf 7969687075554907602964) (lf 55530505183301) (lf 55530505183301)) (lf 69826438324327) (lf 125353654517832)) (node (node (lf 5972959257) (lf 1008923970718318664) (lf 5972959257) (lf 5972959257)) (node (lf 14027448519) (lf 972862188216320026) (lf 14027448519) (lf 14027448519)) (lf 16712122584) (lf 83566373732376)) (node (node (lf 15302172834) (lf 9372063014101892137072) (lf 15302172834) (lf 15302172834)) (lf 66526426882121) (lf 3457381) (lf 3892740124))) (node (node (node (lf 13221601413) (lf 954863182198259764) (lf 13221601413) (lf 13221601413)) (node (lf 855784546461073558) (lf 7231799293808627335180) (lf 855784546461073558) (lf 855784546461073558)) (lf 108203214782563847118798918) (lf 139647305891884)) (node (node (lf 1204243) (lf 1144014369366540342) (lf 1204243) (lf 1204243)) (node (lf 127008023044291) (lf 855765300040679444) (lf 127008023044291) (lf 127008023044291)) (lf 9372026984762366017710) (lf 1080980468130512980)) (node (node (lf 85232590957989897477251082) (lf 1117024657037197384) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1080978823360118928) (lf 7453340379872779288612) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3260685) (lf 1116976278525083672)) (node (node (lf 3288653833) (lf 666607518621007880) (lf 3288653833) (lf 3288653833)) (lf 136904298930389) (lf 3482023) (lf 963870381587218460))) (node (node (node (lf 83572078723204) (lf 117653516124212) (lf 83572078723204) (lf 83572078723204)) (node (lf 34638576050203) (lf 7305631306099873546252) (lf 34638576050203) (lf 34638576050203)) (lf 66528037642343) (lf 954863185889493046)) (node (node (lf 83418980840616371656237060) (lf 8412724203990356328502) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 48933703852041) (lf 6493992586751244533782) (lf 48933703852041) (lf 48933703852041)) (lf 2023651) (lf 1117012563415990362)) (node (node (lf 12819112095) (lf 9150611997831264501844) (lf 12819112095) (lf 12819112095)) (node (lf 5704933397) (lf 891803991993270310) (lf 5704933397) (lf 5704933397)) (lf 3277089) (lf 981868287690866712)) (node (node (lf 58827831877675) (lf 6493992579054663139336) (lf 58827831877675) (lf 58827831877675)) (lf 794715) (lf 3408255) (lf 126450682888220))) (node (node (node (lf 112159649513604) (lf 1053958868151468084) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564833) (lf 6272568606372032331796) (lf 1564833) (lf 1564833)) (lf 1925227) (lf 119856096297018)) (node (node (lf 118209782210711) (lf 1117009263874179130) (lf 118209782210711) (lf 118209782210711)) (node (lf 8634058123378647646346) (lf 6272613645666841002010) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7986667575) (lf 1144042957541720170)) (node (node (lf 1335331) (lf 9372062999808240975958) (lf 1335331) (lf 1335331)) (node (lf 103367511405016791359471638) (lf 7969930297422576746566) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211583) (lf 8043744270026546003992)) (node (node (lf 4228243495) (lf 792708308187611144) (lf 4228243495) (lf 4228243495)) (lf 1843297) (lf 1143997877296545816) (lf 1080983764853276700)))) (node (node (node (node (lf 1597587) (lf 954863182198259756) (lf 1597587) (lf 1597587)) (node (lf 3959873587) (lf 6272559594774731063308) (lf 3959873587) (lf 3959873587)) (lf 1603338648727339076) (lf 136348770959388)) (node (node (lf 2214731789) (lf 1117019159478976564) (lf 2214731789) (lf 2214731789)) (node (lf 125907840311491) (lf 6272613642368306118676) (lf 125907840311491) (lf 125907840311491)) (lf 132507192090831) (lf 139647037456456)) (node (node (lf 88520954929289) (lf 1008926169741606984) (lf 88520954929289) (lf 88520954929289)) (node (lf 16040714439) (lf 7453250305681208459296) (lf 16040714439) (lf 16040714439)) (lf 1720444884563640414) (lf 819738698689445912)) (node (node (lf 6912663591) (lf 6051162634893771505672) (lf 6912663591) (lf 6912663591)) (lf 66526963769429) (lf 3424615) (lf 117653515960348))) (node (node (node (lf 188423) (lf 1026920777309929524) (lf 188423) (lf 188423)) (node (lf 1107989974220062870) (lf 6125012663782550487052) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 127008828350631) (lf 117656804573236)) (node (node (lf 10403094675) (lf 7896161326730020814902) (lf 10403094675) (lf 10403094675)) (node (lf 1035945575395639430) (lf 891794097059708948) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1974385) (lf 981902375571374166)) (node (node (lf 981871590588432522) (lf 8412724216084984234060) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6107619411) (lf 936838889426518052) (lf 6107619411) (lf 6107619411)) (lf 3260687) (lf 7896026202248525037592)) (node (node (lf 7046750217) (lf 7231799291609604079624) (lf 7046750217) (lf 7046750217)) (lf 1117015867454570708) (lf 3252619) (lf 1035927976698888220))) (node (node (node (lf 352267) (lf 131948912115764) (lf 352267) (lf 352267)) (node (lf 1564735) (lf 7305649320498383061004) (lf 1564735) (lf 1564735)) (lf 8121032807) (lf 1008906381149601846)) (node (node (lf 954846693886673028) (lf 9150593966940080570422) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99135754527527676485877768) (lf 6494019608349008805910) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1859763) (lf 1026943869671735392)) (node (node (lf 1318945) (lf 9371981933915436531796) (lf 1318945) (lf 1318945)) (node (lf 119311307415701) (lf 1071947978162110502) (lf 119311307415701) (lf 119311307415701)) (lf 3244331) (lf 1080947480969412632)) (node (node (lf 1053937981793255562) (lf 738665112659066888) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 794709) (lf 83572212072472) (lf 981896874993221660))) (node (node (node (lf 1187975) (lf 981902372551442484) (lf 1187975) (lf 1187975)) (node (lf 5033746499) (lf 7305586274501646270484) (lf 5033746499) (lf 5033746499)) (lf 1630363545428901930) (lf 128652189450298)) (node (node (lf 7896026205551422750854) (lf 954875276826345544) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 44535388921869) (lf 7453205266386399789082) (lf 44535388921869) (lf 44535388921869)) (lf 16712130743) (lf 819738698689249304)) (node (node (lf 11476967587) (lf 9150612004428334268512) (lf 11476967587) (lf 11476967587)) (node (lf 972895731106496662) (lf 108858631241798) (lf 972895731106496662) (lf 972895731106496662)) (lf 3490121) (lf 9150566928849641881624)) (node (node (lf 16040468655) (lf 7969885227341442498568) (lf 16040468655) (lf 16040468655)) (lf 15101264032) (lf 100064618266652) (lf 1117015860944044060))))) (node (node (node (node (node (lf 1106053) (lf 1117019159478976540) (lf 1106053) (lf 1106053)) (node (lf 16040452263) (lf 909801897828368392) (lf 16040452263) (lf 16040452263)) (lf 7181475939) (lf 116557561364508)) (node (node (lf 1433739) (lf 1053962166686400564) (lf 1433739) (lf 1433739)) (node (lf 13624729795) (lf 6051225691885624573972) (lf 13624729795) (lf 13624729795)) (lf 130857656139946) (lf 139647305891898)) (node (node (lf 2214797335) (lf 981901273039798344) (lf 2214797335) (lf 2214797335)) (node (lf 114362968260748) (lf 747682206847385626) (lf 114362968260748) (lf 114362968260748)) (lf 16577781943) (lf 981868287690506264)) (node (node (lf 15235080355) (lf 9150621013826612281444) (lf 15235080355) (lf 15235080355)) (node (lf 1777753) (lf 1071975465952804952) (lf 1777753) (lf 1777753)) (lf 3178845) (lf 9150666008041444212760))) (node (node (node (lf 2483134469) (lf 1117009263874179116) (lf 2483134469) (lf 2483134469)) (node (lf 3691405335) (lf 7969660049559096819724) (lf 3691405335) (lf 3691405335)) (lf 15369781444) (lf 9328607276)) (node (node (lf 14026940557) (lf 954863182198407222) (lf 14026940557) (lf 14026940557)) (node (lf 125908377182341) (lf 7674566191972782178324) (lf 125908377182341) (lf 125908377182341)) (lf 140203907735759) (lf 1080976070084001868)) (node (node (lf 972861642219094152) (lf 1080989262411497544) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 132505178595533) (lf 7453232293481722200100) (lf 132505178595533) (lf 132505178595533)) (lf 140204243271870) (lf 963853888912785432)) (node (node (lf 1035927981531652230) (lf 5682263782215928414216) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 66526426767385) (lf 3457387) (lf 128649974415388))) (node (node (node (lf 1368199) (lf 1144014369366392884) (lf 1368199) (lf 1368199)) (node (lf 450585) (lf 7969687071156861091852) (lf 450585) (lf 450585)) (lf 1108016365720846502) (lf 126452897726516)) (node (node (lf 14161240211) (lf 9371900852629469298742) (lf 14161240211) (lf 14161240211)) (node (lf 57729796874311) (lf 7231817313704694988822) (lf 57729796874311) (lf 57729796874311)) (lf 132507191877809) (lf 1117010364392734806)) (node (node (lf 2214830093) (lf 8412679184486756958292) (lf 2214830093) (lf 2214830093)) (node (lf 14698602707) (lf 7969786164642314584102) (lf 14698602707) (lf 14698602707)) (lf 3162395) (lf 9150404799263056248856)) (node (node (lf 860197) (lf 5903651732698609958920) (lf 860197) (lf 860197)) (lf 1794139) (lf 3473785) (lf 139646432919580))) (node (node (node (lf 1663115) (lf 1008918473160097844) (lf 1663115) (lf 1663115)) (node (lf 12819292335) (lf 765688909446594572) (lf 12819292335) (lf 12819292335)) (lf 66527500738633) (lf 1116992772475125814)) (node (node (lf 84022336846697872777953286) (lf 9150639002936354357302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 120410282221763) (lf 7969885235038023893014) (lf 120410282221763) (lf 120410282221763)) (lf 8121147495) (lf 1080989264223535204)) (node (node (lf 10625756950164750401552) (lf 9372026969911710318676) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1761367) (lf 909823888732012592) (lf 1761367) (lf 1761367)) (lf 3391797) (lf 8043735262827291246616)) (node (node (lf 24741897609229) (lf 747672311242735624) (lf 24741897609229) (lf 24741897609229)) (lf 630813) (lf 83572212318232) (lf 1080980466318344220)))) (node (node (node (node (lf 1597573) (lf 1144042956669141020) (lf 1597573) (lf 1597573)) (node (lf 3288702993) (lf 936823496263729160) (lf 3288702993) (lf 3288702993)) (lf 15369789635) (lf 123154631229468)) (node (node (lf 1695879) (lf 1035951066443415604) (lf 1695879) (lf 1695879)) (node (lf 1613893) (lf 7231817312605183361044) (lf 1613893) (lf 1613893)) (lf 62129856929895) (lf 117656804573256)) (node (node (lf 1677893641) (lf 1080980466318344264) (lf 1677893641) (lf 1677893641)) (node (lf 7449731147) (lf 891797395594592282) (lf 7449731147) (lf 7449731147)) (lf 1693419988264484952) (lf 1080947480969052184)) (node (node (lf 6778429477) (lf 9372063008604333998182) (lf 6778429477) (lf 6778429477)) (lf 53332287348809) (lf 3375461) (lf 136347495268380))) (node (node (node (lf 13221568645) (lf 100059450884148) (lf 13221568645) (lf 13221568645)) (node (lf 34638307581975) (lf 6051207673089068548108) (lf 34638307581975) (lf 34638307581975)) (lf 61029942616103) (lf 128652189450284)) (node (node (lf 11879587985) (lf 1053942375476953142) (lf 11879587985) (lf 11879587985)) (node (lf 1026937276964839556) (lf 7453250299084138692628) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131407411994799) (lf 1008922874092453972)) (node (node (lf 50031738724379) (lf 1144040757645852744) (lf 50031738724379) (lf 50031738724379)) (node (lf 132505178579089) (lf 765702103586127908) (lf 132505178579089) (lf 132505178579089)) (lf 3482023) (lf 1035911484024455192)) (node (node (lf 2617548809) (lf 7453151213295266594824) (lf 2617548809) (lf 2617548809)) (lf 136904298930391) (lf 3408241) (lf 100060390408220))) (node (node (node (lf 684626317392527492) (lf 123151745237044) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 991285) (lf 6272613637970259607564) (lf 991285) (lf 991285)) (lf 66527500755045) (lf 100064886734902)) (node (node (lf 46731190542357) (lf 8265123229802647207990) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729259986953) (lf 7453205264187376533526) (lf 57729259986953) (lf 57729259986953)) (lf 16174940336) (lf 1026940571136852058)) (node (node (lf 6375596059) (lf 8855419056655101018196) (lf 6375596059) (lf 6375596059)) (node (lf 14698569875) (lf 855775195645329446) (lf 14698569875) (lf 14698569875)) (lf 3178785) (lf 918817891968155672)) (node (node (lf 7046832137) (lf 720650713478463496) (lf 7046832137) (lf 7046832137)) (lf 14698496154) (lf 3416479) (lf 119852807815196))) (node (node (node (lf 81000833945388945089052676) (lf 1008922871206674484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 17114325151) (lf 5682272796012252938260) (lf 17114325151) (lf 17114325151)) (lf 8121098345) (lf 9328721978)) (node (node (lf 118209782161559) (lf 123151745351738) (lf 118209782161559) (lf 118209782161559)) (node (lf 8043708269824413548682) (lf 1071939182069006358) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523800663) (lf 1144040758250029158)) (node (node (lf 15100813465) (lf 9150593984532266614870) (lf 15100813465) (lf 15100813465)) (node (lf 65427317907479) (lf 909834883848290372) (lf 65427317907479) (lf 65427317907479)) (lf 3391803) (lf 8855392002071987912728)) (node (node (lf 1351104630041640972) (lf 7453250292487068925960) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 69825498701911) (lf 981868290979348504) (lf 1117010363385823260)))) (node (node (node (node (lf 1335435) (lf 123151745187884) (lf 1335435) (lf 1335435)) (node (lf 131953275027600) (lf 5534689831825006821388) (lf 131953275027600) (lf 131953275027600)) (lf 15504007331) (lf 136347495137287)) (node (node (lf 7600842271574581133446) (lf 1080989262411497524) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 55531042054213) (lf 693635713455046676) (lf 55531042054213) (lf 55531042054213)) (lf 69826438324303) (lf 131950724382792)) (node (node (lf 5972893705) (lf 1026938369496236104) (lf 5972893705) (lf 5972893705)) (node (lf 16040730831) (lf 7453223284083444187168) (lf 16040730831) (lf 16040730831)) (lf 2040024) (lf 83567715909656)) (node (node (lf 125355399856260) (lf 5460866824533992112136) (lf 125355399856260) (lf 125355399856260)) (lf 48934106505241) (lf 3539301) (lf 4832264220))) (node (node (node (lf 11074183301) (lf 963870381587218484) (lf 11074183301) (lf 11074183301)) (node (lf 1107989974220161190) (lf 7453160222693544607756) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 108203214782563847118798886) (lf 100064618266676)) (node (node (lf 1812111379) (lf 7822338321638029361206) (lf 1812111379) (lf 1812111379)) (node (lf 127008023109831) (lf 882786897804951572) (lf 127008023109831) (lf 127008023109831)) (lf 8855513644349823500462) (lf 1117009264881107028)) (node (node (lf 86871821664394) (lf 8043735291414593568844) (lf 86871821664394) (lf 86871821664394)) (node (lf 1080987069898670224) (lf 882795693897973796) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3293453) (lf 1143997876691959832)) (node (node (lf 7046832167) (lf 5682272789415183171592) (lf 7046832167) (lf 7046832167)) (lf 123709622493337) (lf 3359091) (lf 981884780365135900))) (node (node (node (lf 83572548509830) (lf 123151745351732) (lf 83572548509830) (lf 83572548509830)) (node (lf 1414164371814629418) (lf 7453205258689818394636) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 62129454243913) (lf 963870384875814966)) (node (node (lf 117108257235091) (lf 8486511180285328752694) (lf 117108257235091) (lf 117108257235091)) (node (lf 57729796874249) (lf 7453232285785140805654) (lf 57729796874249) (lf 57729796874249)) (lf 2023635) (lf 1117012563684425818)) (node (node (lf 10671579287) (lf 8634112170965712289876) (lf 10671579287) (lf 10671579287)) (node (lf 5704818709) (lf 909818391173873702) (lf 5704818709) (lf 5704818709)) (lf 3309863) (lf 1008889885857742872)) (node (node (lf 90068884478223274941366282) (lf 7010501413119470108680) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 745557) (lf 3441023) (lf 131948912115740))) (node (node (node (lf 385041) (lf 1080980466318344244) (lf 385041) (lf 385041)) (node (lf 12819243169) (lf 6493929535256949604372) (lf 12819243169) (lf 12819243169)) (lf 61030076604459) (lf 123154631229498)) (node (node (lf 6715326495144419672198) (lf 1144030862041055290) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8634058124478159274122) (lf 7010483408616565243930) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17114800375) (lf 1117024658312331376)) (node (node (lf 2885984291) (lf 9150593986731289870426) (lf 2885984291) (lf 2885984291)) (node (lf 119311441649815) (lf 936857581124190278) (lf 119311441649815) (lf 119311441649815)) (lf 3277119) (lf 8265105198911463276568)) (node (node (lf 11879702699) (lf 7453340364479616499720) (lf 11879702699) (lf 11879702699)) (lf 53332689952801) (lf 9328492572) (lf 1117012562409111580)))) (node (node (node (node (lf 1597603) (lf 1008906378532012076) (lf 1597603) (lf 1597603)) (node (lf 12282388643) (lf 6493920523659648335884) (lf 12282388643) (lf 12282388643)) (lf 1603338648727339044) (lf 139647037456412)) (node (node (lf 2214731785) (lf 1117021358502264884) (lf 2214731785) (lf 2214731785)) (node (lf 125908377182403) (lf 7010483405318030360596) (lf 125908377182403) (lf 125908377182403)) (lf 132507192090799) (lf 954875280517398604)) (node (node (lf 119307817394327) (lf 1144034160575987784) (lf 119307817394327) (lf 119307817394327)) (node (lf 1712209) (lf 7453340377673756033056) (lf 1712209) (lf 1712209)) (lf 1720444884563640382) (lf 83566776451096)) (node (node (lf 88859811120685952352403462) (lf 6272523563778688778248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 66526426865737) (lf 3457383) (lf 119852807651356))) (node (node (node (lf 319495) (lf 1035927976698888244) (lf 319495) (lf 319495)) (node (lf 9076653868811560468630) (lf 6272586616372495335436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 135805726941351) (lf 119855827861556)) (node (node (lf 14161191059) (lf 8043735279319965663286) (lf 14161191059) (lf 14161191059)) (node (lf 1035945575865442438) (lf 909808495569223700) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1657386792662138960) (lf 981902375839809622)) (node (node (lf 18143888236565) (lf 9150593979034708475980) (lf 18143888236565) (lf 18143888236565)) (node (lf 14430150867) (lf 7010528451209908797478) (lf 14430150867) (lf 14430150867)) (lf 3293455) (lf 8043600154838469885976)) (node (node (lf 401445) (lf 7453160220494521352200) (lf 401445) (lf 401445)) (lf 1008925627905638552) (lf 3375481) (lf 1053942375476805660))) (node (node (node (lf 614411) (lf 136347495497780) (lf 614411) (lf 614411)) (node (lf 69823216705591) (lf 7453223273088327909388) (lf 69823216705591) (lf 69823216705591)) (lf 7047274569) (lf 1008906381418037302)) (node (node (lf 116558434312338) (lf 9371954895824997842998) (lf 116558434312338) (lf 116558434312338)) (node (lf 1663051) (lf 7010528442413815775254) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 1117015861950873696)) (node (node (lf 53328528777241) (lf 8855491114249139077204) (lf 53328528777241) (lf 53328528777241)) (node (lf 118761551708356) (lf 792726999885283370) (lf 118761551708356) (lf 118761551708356)) (lf 3260715) (lf 1116976278525247512)) (node (node (lf 128654538793098) (lf 6272640657369000624136) (lf 128654538793098) (lf 128654538793098)) (lf 794701) (lf 83571943833624) (lf 1026932871938015260))) (node (node (node (lf 1302673) (lf 1008923970718318644) (lf 1302673) (lf 1302673)) (node (lf 13356277955) (lf 7453160227091591118868) (lf 13356277955) (lf 13356277955)) (lf 1630361895557480490) (lf 131950724382778)) (node (node (lf 1253401) (lf 1008918473160097864) (lf 1253401) (lf 1253401)) (node (lf 42336231399437) (lf 7969714100451206758426) (lf 42336231399437) (lf 42336231399437)) (lf 17114783975) (lf 83567715778584)) (node (node (lf 12013838499) (lf 9150621011627589025888) (lf 12013838499) (lf 12013838499)) (node (lf 1108004270019068054) (lf 1071965570348073030) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3162443) (lf 9150593950447406153752)) (node (node (lf 11745452199) (lf 891787499318853640) (lf 11745452199) (lf 11745452199)) (lf 15101198496) (lf 100064886702108) (lf 1035953265466703900))))) (node (node (node (node (node (lf 1138821) (lf 1144040757645852700) (lf 1138821) (lf 1138821)) (node (lf 16040583343) (lf 909801898499457032) (lf 16040583343) (lf 16040583343)) (lf 7181492323) (lf 117656804573212)) (node (node (lf 1695883) (lf 1117012562409111604) (lf 1695883) (lf 1695883)) (node (lf 14161600707) (lf 6125012668180596998164) (lf 14161600707) (lf 14161600707)) (lf 130857655943338) (lf 112159514787912)) (node (node (lf 1677910025) (lf 1008922871206674504) (lf 1677910025) (lf 1677910025)) (node (lf 112713499443340) (lf 7010528444612839030810) (lf 112713499443340) (lf 112713499443340)) (lf 16577650871) (lf 1008889885857382424)) (node (node (lf 15235113123) (lf 9150666049822886068324) (lf 15235113123) (lf 15235113123)) (node (lf 53332287348821) (lf 130849266532446) (lf 53332287348821) (lf 53332287348821)) (lf 3277151) (lf 9372062965723380514840))) (node (node (node (lf 9463472261) (lf 1144030862041055276) (lf 9463472261) (lf 9463472261)) (node (lf 4228309031) (lf 666609717644263436) (lf 4228309031) (lf 4228309031)) (lf 15369781412) (lf 116557561364524)) (node (node (lf 10805715081) (lf 963870381587365942) (lf 10805715081) (lf 10805715081)) (node (lf 1026937276964839618) (lf 7969714097152671875092) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 140203907735727) (lf 1117004867103031372)) (node (node (lf 972865490711134344) (lf 1117018059967332424) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 132506252353743) (lf 747687704405524516) (lf 132506252353743) (lf 132506252353743)) (lf 17114775742) (lf 981868287690702872)) (node (node (lf 8486322024707295297670) (lf 5903624711100845686792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 123709622509781) (lf 3539307) (lf 131948911951900))) (node (node (node (lf 1630343) (lf 4832313396) (lf 1630343) (lf 1630343)) (node (lf 991287) (lf 693631314737446924) (lf 991287) (lf 991287)) (lf 1108012517094375590) (lf 136348502523956)) (node (node (lf 7748434236364146507923) (lf 8265105215404137693238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 44535120453641) (lf 7453178242589612261398) (lf 44535120453641) (lf 44535120453641)) (lf 16175186128) (lf 1144031962157006934)) (node (node (lf 2214846491) (lf 8634040113371674230868) (lf 2214846491) (lf 2214846491)) (node (lf 14430134467) (lf 792724800862027814) (lf 14430134467) (lf 14430134467)) (lf 3195163) (lf 9371765728147973521432)) (node (node (lf 7046733833) (lf 6051225685288554807304) (lf 7046733833) (lf 7046733833)) (lf 52232909840411) (lf 3506553) (lf 112155286896668))) (node (node (node (lf 1155085) (lf 1117004865827602484) (lf 1155085) (lf 1155085)) (node (lf 12819292319) (lf 792710507210866700) (lf 12819292319) (lf 12819292319)) (lf 8121032805) (lf 1144014369970962486)) (node (node (lf 100615582834835) (lf 9371999931821271629878) (lf 100615582834835) (lf 100615582834835)) (node (lf 129206375243971) (lf 891795195900248086) (lf 129206375243971) (lf 129206375243971)) (lf 8121147479) (lf 1117018061242564708)) (node (node (lf 10805829785) (lf 9372062998708729348180) (lf 10805829785) (lf 10805829785)) (node (lf 48934106488855) (lf 972874282844225584) (lf 48934106488855) (lf 48934106488855)) (lf 3473717) (lf 8265096191712208519192)) (node (node (lf 26941055082509) (lf 747672311913824264) (lf 26941055082509) (lf 26941055082509)) (lf 12839366270349736509468) (lf 83571943997464) (lf 1117009263874179100)))) (node (node (node (node (lf 1204359) (lf 1144046255204073500) (lf 1204359) (lf 1204359)) (node (lf 7583703085) (lf 972852292611670024) (lf 7583703085) (lf 7583703085)) (lf 15369789603) (lf 125353654517788)) (node (node (lf 1433759) (lf 1053965465221333044) (lf 1433759) (lf 1433759)) (node (lf 55530236715075) (lf 7305604288900155785236) (lf 55530236715075) (lf 55530236715075)) (lf 69826572574827) (lf 119856096297032)) (node (node (lf 5972893717) (lf 1117009263874179144) (lf 5972893717) (lf 5972893717)) (node (lf 6375989319) (lf 7969903251635556663322) (lf 6375989319) (lf 6375989319)) (lf 16712122584) (lf 1116976278524887064)) (node (node (lf 55528894341157) (lf 9150666053121420951658) (lf 55528894341157) (lf 55528894341157)) (lf 66526963769431) (lf 3391845) (lf 139646432804892))) (node (node (node (lf 10000375941) (lf 100060390408244) (lf 10000375941) (lf 10000375941)) (node (lf 105015642841239) (lf 6272568601973985820684) (lf 105015642841239) (lf 105015642841239)) (lf 57731273252903) (lf 131950724382764)) (node (node (lf 14027071633) (lf 1080963973643829302) (lf 14027071633) (lf 14027071633)) (node (lf 47834058006599) (lf 7305766418486741418004) (lf 47834058006599) (lf 47834058006599)) (lf 140203773452495) (lf 1026937272601968724)) (node (node (lf 85231410240267290920763402) (lf 1080992560946430024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 132506252353681) (lf 792723700679311396) (lf 132506252353681) (lf 132506252353681)) (lf 3178765) (lf 1053925882802372632)) (node (node (lf 7046750245) (lf 7969660047360073564168) (lf 7046750245) (lf 7046750245)) (lf 123709622509721) (lf 3441009) (lf 918834384642424860))) (node (node (node (lf 684626317392527492) (lf 136347495383092) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8120606745) (lf 7010483400919983849484) (lf 8120606745) (lf 8120606745)) (lf 57731273498697) (lf 918834388870463542)) (node (node (lf 46732801155093) (lf 8634058111277509328950) (lf 46732801155093) (lf 46732801155093)) (node (lf 44535120437257) (lf 720658410059857942) (lf 44535120437257) (lf 44535120437257)) (lf 811059) (lf 1053962168901124186)) (node (node (lf 10805829787) (lf 9150566961834990714964) (lf 10805829787) (lf 10805829787)) (node (lf 1744981) (lf 8781505954281794551846) (lf 1744981) (lf 1744981)) (lf 3211553) (lf 954846689523990552)) (node (node (lf 860169) (lf 6125057697579801018376) (lf 860169) (lf 860169)) (lf 120410617757850) (lf 3359103) (lf 123151745351708))) (node (node (node (lf 79174300680324) (lf 1026937269984591924) (lf 79174300680324) (lf 79174300680324)) (node (lf 1144019320927797406) (lf 5903633724897170210836) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 7584161865) (lf 116557561364538)) (node (node (lf 100615985488019) (lf 136347495497786) (lf 100615985488019) (lf 100615985488019)) (node (lf 8634004080183119200394) (lf 6051252716781923729434) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523800631) (lf 1080992562758418538)) (node (node (lf 15100813457) (lf 9371954913417183887446) (lf 15100813457) (lf 15100813457)) (node (lf 103367511432038939215151174) (lf 1071964470836527172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3473723) (lf 9150539907251877609496)) (node (node (lf 3154468903) (lf 765686710423339016) (lf 3154468903) (lf 3154468903)) (lf 69825364451415) (lf 1116976279532273688) (lf 1144031961552699420)))) (node (node (node (node (lf 1597579) (lf 136347495333932) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 6051198665889813790732) (lf 3691421747) (lf 3691421747)) (lf 15772442819) (lf 136348502523932)) (node (node (lf 1187857) (lf 1117018059967332404) (lf 1187857) (lf 1187857)) (node (lf 55531042086981) (lf 6051252713483388846100) (lf 55531042086981) (lf 55531042086981)) (lf 132507192090855) (lf 136348502523976)) (node (node (lf 88520954929301) (lf 1053959967663112264) (lf 88520954929301) (lf 88520954929301)) (node (lf 13893198023) (lf 738678306798600224) (lf 13893198023) (lf 13893198023)) (lf 2089087) (lf 954846689523761176)) (node (node (lf 125355399856260) (lf 5682227753418909384712) (lf 125355399856260) (lf 125355399856260)) (lf 66526426882073) (lf 3359079) (lf 112155286732828))) (node (node (node (lf 13221666949) (lf 981884780365135924) (lf 13221666949) (lf 13221666949)) (node (lf 1107989974220161174) (lf 7674521151578461880332) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 131407143526599) (lf 9328607284)) (node (node (lf 1812127763) (lf 8265060179407863906358) (lf 1812127763) (lf 1812127763)) (node (lf 963883583311200390) (lf 7453376399873705295892) (lf 963883583311200390) (lf 963883583311200390)) (lf 9372026984762097385646) (lf 1117009265149542484)) (node (node (lf 119857371897994) (lf 9150539935839179931724) (lf 119857371897994) (lf 119857371897994)) (node (lf 1728595) (lf 891802893152731172) (lf 1728595) (lf 1728595)) (lf 3162383) (lf 819738699897421848)) (node (node (lf 319497) (lf 5903633718300100444168) (lf 319497) (lf 319497)) (lf 136903762026649) (lf 3391859) (lf 1008906378532012060))) (node (node (node (lf 106507) (lf 125351037042740) (lf 106507) (lf 106507)) (node (lf 1414164371814629402) (lf 7969714092754625363980) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 7584161895) (lf 963870385144250422)) (node (node (lf 117108257235077) (lf 8634085132875273601078) (lf 117108257235077) (lf 117108257235077)) (node (lf 57730333745161) (lf 747680007824130070) (lf 57730333745161) (lf 57730333745161)) (lf 2023603) (lf 1144034161180262490)) (node (node (lf 12819095707) (lf 8855473099850629562452) (lf 12819095707) (lf 12819095707)) (node (lf 119311307530437) (lf 972868785286086694) (lf 119311307530437) (lf 119311307530437)) (lf 3162411) (lf 1026904284635660312)) (node (node (lf 90068884532267569981440010) (lf 7453223270889304653832) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 745549) (lf 3473791) (lf 136347495497756))) (node (node (node (lf 81605370723245044590002182) (lf 1117009263874179124) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450145) (lf 7010438369321756573716) (lf 1450145) (lf 1450145)) (lf 1630363545429098570) (lf 126452897726522)) (node (node (lf 7895918115861830975622) (lf 1117015860944044090) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1679437) (lf 7231844337501482516506) (lf 1679437) (lf 1679437)) (lf 16712130791) (lf 1144050653854679160)) (node (node (lf 2886000675) (lf 9150621008329054142554) (lf 2886000675) (lf 2886000675)) (node (lf 118211661586583) (lf 972886377472131142) (lf 118211661586583) (lf 118211661586583)) (lf 3547567) (lf 9150548914451132366872)) (node (node (lf 11879702695) (lf 7453376393276635529224) (lf 11879702695) (lf 11879702695)) (lf 123709622460577) (lf 9060122652) (lf 1144034160575987740)))) (node (node (node (node (lf 7158066364012550996100) (lf 131948912115756) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388627) (lf 7010429357724455305228) (lf 12282388627) (lf 12282388627)) (lf 1603336999258325028) (lf 139647305891868)) (node (node (lf 9731940489) (lf 1117024657037197364) (lf 9731940489) (lf 9731940489)) (node (lf 125908377247941) (lf 7231844334202947633172) (lf 125908377247941) (lf 125908377247941)) (lf 140203907735783) (lf 963882479772155980)) (node (node (lf 88520954912905) (lf 1080987063388209224) (lf 88520954912905) (lf 88520954912905)) (node (lf 53331750412365) (lf 891800694129475616) (lf 53331750412365) (lf 53331750412365)) (lf 1720444884563509310) (lf 83567715975192)) (node (node (lf 127005875298467) (lf 6493884492663606050824) (lf 127005875298467) (lf 127005875298467)) (lf 66526426865689) (lf 3359083) (lf 123151745187868))) (node (node (node (lf 581639) (lf 1053942375476805684) (lf 581639) (lf 581639)) (node (lf 450613) (lf 7010456379322219577356) (lf 450613) (lf 450613)) (lf 131407143297191) (lf 119856096297012)) (node (node (lf 10403111059) (lf 8265096208204882935862) (lf 10403111059) (lf 10403111059)) (node (lf 8486466157489704943750) (lf 81370840547348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1657386792662138928) (lf 1008923973335646294)) (node (node (lf 18143888236557) (lf 9150611993433217990732) (lf 18143888236557) (lf 18143888236557)) (node (lf 14698586323) (lf 7453250308979743342630) (lf 14698586323) (lf 14698586323)) (lf 3227925) (lf 8264961083723387158552)) (node (node (lf 3288637449) (lf 7969669054559328321544) (lf 3288637449) (lf 3288637449)) (lf 1117012018962530456) (lf 3408249) (lf 1116992771199516700))) (node (node (node (lf 1155211) (lf 139646433034292) (lf 1155211) (lf 1155211)) (node (lf 69823216705583) (lf 738667311682322444) (lf 69823216705583) (lf 69823216705583)) (lf 66528037642341) (lf 1053942377423388726)) (node (node (lf 116558232961156) (lf 8634112154473037873206) (lf 116558232961156) (lf 116558232961156)) (node (lf 58829979623499) (lf 855766398881218582) (lf 58829979623499) (lf 58829979623499)) (lf 135255098540210) (lf 1117015862219309152)) (node (node (lf 10625473221738958618640) (lf 9150639019429028773972) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 118761551708308) (lf 882798992432857130) (lf 118761551708308) (lf 118761551708308)) (lf 3309867) (lf 1143997876692123672)) (node (node (lf 128654337392778) (lf 6494001586253917896712) (lf 128654337392778) (lf 128654337392778)) (lf 794653) (lf 819738704125280280) (lf 1117004865827602460))) (node (node (node (lf 1433745) (lf 1117010363385823284) (lf 1433745) (lf 1433745)) (node (lf 13624713411) (lf 7969669061156398088212) (lf 13624713411) (lf 13624713411)) (lf 131407411962059) (lf 136348502523962)) (node (node (lf 18143619768341) (lf 1035940071326974024) (lf 18143619768341) (lf 18143619768341)) (node (lf 5167996941) (lf 7453223280784909303834) (lf 5167996941) (lf 5167996941)) (lf 17114783959) (lf 918817891967795224)) (node (node (lf 15235063971) (lf 9150639026026098540640) (lf 15235063971) (lf 15235063971)) (node (lf 9076770979996205891734) (lf 1071965570348154950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195211) (lf 9150611964845915668504)) (node (node (lf 12819226795) (lf 891787499989942280) (lf 12819226795) (lf 12819226795)) (lf 123709555343520) (lf 9328607260) (lf 1117018059967332380))))))
set_option maxRecDepth 524288 in
private def p16138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4fc5f989cb163a00a412981d70ab615040728acd17ea046406c411b83de05dc0a8811b13ea094c2dd855703ad046e0f781d502362f74599411b82ee16ec0a48aa302360b4408f8aa882a3019c0f78177028207cc4fa815100b3094c0eb80590ab907ce0f9811f15612a8e08f8a7c93af14cc55145758a662b322abc55d135a01662a480588aa7154c012414b8296051c58e45538a6a07bc0bb855314d208ee129814b044e08ea2a9cbdb013e057e0d589d6804b00940af89e08a8b01b41ee816082bf073c5aa406b84ee14d202ccbb10446045c56a400384a607c42a2855700b2000c0eb405984a6052c02c40258a6a2cfc0358a611606057c0128b188a6707c4129857482bf298459f811f1556057c0b9c2751691057e2dd817302ea2c94015819080d714d40548bd6804b2d9404d813f028e00940f2806b0a66154c0af4bf995aa2ec22bac1470ae92fde24d809496cb2e9c59240278152009a5a1c039055114d629a8b4303722d925eec02b00a12f460a081d4976b027c5314b9f84fa0ada2e8c40b091107560f281d48a6b06c429a454b80b2152c0eb45cd86362e7a2e4c0fd004f009c5e7453583962d520eac02502ea01ac29a81d485070a0c14084de8b8713fc29145bb828202d22dcc3d7026116d605783308b6700ac5e745a9814a01ba2d2cb2b0ae700c42b9426381ee141c11a423b84c6075a05ac0b505c108ce11984d70475098e2ae854904c5166e0148bce86f70dec1be42e183e21732161c03f17b904be16982c280b3016409741d580b60752098c059026101ae02b806a82670164099419d807a067202ec05d05c101b602b806c83af016c0eb404d808601322c8c5c30b71162e2e1859a8afb170c2c8453f8b7614fa29bc5c90a6d15de2e4857c8ae315dc2b845698aee15a22b0c5770ac115ee2c5857a8b3f16cc2d2459d8b6616722bcc5b30af1164e2d9859289a3174426845978ba2167a2c3c5d10b2d16162d485868aa716a42a944d18b6a13421f3c58507cd2ec6129814b03e2098a01dc0b700762f420c2c4f903092e5e0318bb493f3018c4fc4b95808e2e5a176c06505d901ce02f807285df019417742f380ca0bca0d3c045034d068e02281a2834b01140d241d980c607620edc06303b5077603181dc9713018c5ca41df80c6077a15cc047057103d602180f481f7010c07d405580820152038c05f00e103e602180f881ef010c07b413580c204d209cc06102710aee02382ba857b011c15e42b7808e0ada2e5c285176116860228b88809f0284021804e82a326b40a089a0822f054402181170b4115d62a3815e8ae70284037c05f00dd07ce0f9855980b205dc12981d70ab2172c2b9814b044e15d25fac0b3017217345f9cbf3027e04f45114bf394aa050455145cd80b6052c1298bf3025d151e02d85530a9e16a42e5855d0a8e1732072c14b007a08b407242bf808e0afa5f9c54b03ad2fc61a283ce8abf1264294454b8abe152a56ac22704522b52168c02b05a10136014804c8a8b17242a24051808201425f7c0bb003d2e9e0158ba697972f2c0eb4b9b805a2e6a29dc4550b5501de29d8076829300f40a4404d823201322bfc5cb0afd0bc603282f097db028c5f542f580ca0bd25f5c04503ee02522e6c1d7000604ba29bc53700ed16de2e685b709a115d612982628a9316a42ba4149816e052402d8253045a04bc07285410a9114e629c807697d307ec2634be7806a16260bc819081cb02dc072456d8b9a15b22afc5a90ab914d62af85890a692f6e02f80a317b52f960b683fe8bb315042ad45c18b86170229ec53d00ed160e2c1858b0bb1147e27683ed0a3d2f8e3a1883f849e20fa12bc21b04ba095a2e7c5d10b9e2efa5f0c11b00a52f7e18a8094813f027c5eb45b180fa020c2d84bcb80ee2f2c2ac45578b92155a5eec177086206722b5c5d10ad514c62e585308aab13442aa858c97b700c40374bd98b9615625ebc05f004e01ba08fc029023d2f560328311012915062dd854097a7017c2d84bd1829203925e7c04100992f362e585469797172c29c413780c204da2d0c0b901e915562e885b4809f009c08d804e8a5714ac2aa41998b9a16820c9c1930016066209dc061017e04ea2d8c02f00dd014e02080528a5b14b42d84bc989c614745c8cb910a192f1e006801d03212f160168b9c8753018409d41858752144a0c1c183030a137a5e1c0ed04712f0627284590a192efe271851e8acb17342b2436f89e20ac41b74bbd89f6144a2dcc5b909a12eee19684ca977313dc28845818ba216025dbc213042202525dac1ff03b12e9614f830294170ba418145ab8a3612f42e785d10b5527ee004801b055127e60bd81d885a30104054804c85930a145d242c58592282c16289fa85930b0c50682c913f10b0e16882c313fd047e02080a7023e013a046c087011a007a5d9c17d02fe137a1bdc50306f6011c18b82b89763011c18b82b6975f134c26c837c975b029c0a8811b02e12eae27a8512975313dc2894ba7808202a40284ba580ca0c5c1764381870213541bd4ba386fa0dec2818ba09733019413f8b9897430c4c5cfc04704fa0ae25cec041015601425cdc0410156013a5ccc30106220bb25cbc313056d2e560c081d8972716fc2c7c5cd0b1d2e462de8b8f8ba2173a5c6c3b90a252e2e1a08343003d2e260c081fd034d) (ReplayFast.packedGroup 6 0x122250dc2ab060d27261f283d90d4108b650d89c904a608b2527c5930acd28ae527813d028228aa544c3a703ad29a654b813f142d08b602f8061045a2722530c14315812976032805f14af0ca41824a55880a1072526c60b0d9e074c50d4a1f80ca01841e64a1b80c6287c50d813f02822a6a50dca1f00be018c50d813d149928d603280611469293e5368a15027e29ba51ac33f079d08b64fa822d14da2b040a18a2894470f6436a49f9867a0eac1af49f580be01845788a87028628ea2cfc083002603ec07a89f913ea288c1ec8a348adf074c12c84790b3e15ba51fc4610d3128d64d0861a93eb004c04189f501f5288e4d086d4943f017c0318061147a2bcc0a18a8894131b6412e8658940b0ebc1fd49cb80ca018c08c49c980be01844e489ca940705b41fd49c993922a740a08a4e9397272c57a49f98026020c07d89f513f21964500c2430c7d27e64fc83d90bf927e61ec89f7848617e24fac06500c22fc24f6c06500be0c124ebc2430c6d272e5458143147d272609e813f143d26f60a08a56934313e41d88512830307f40c081a28bb307dc0bc81a28b9f03b419e837c82a7054c04a45c987962e622ddc31b057916960fa89f88b0f161c4f981b7168d161e0e581b10392279a2c2c46508be24a22bac45308b21134492455d8b9e16f21c0c0430701156e202841e8ab312fc2abc52d0b890e0602383808aa700e400f454b8a0a137a1bac31706e915261dc85148a8f100c20e4545886a15062c3858c8a7b13ec28840e1868a0f2a06ec0e10012037229ac25b0a3d129e26c842487eb0cfc1ae43f1840227e21bac28505710ab620d857d0b450a9e153800d05590c4e13f82a8861713e428942e1867e0d7a168c2e9005d0b0e19f836085130cfc14f8360850303b411dc507070507ce283823683e31364213842500720a0415441d7867a0d7a0eac2e9079d05d614f842882e702ec09a415f86520ffa0a8c40b0905053617483c882931034212411f881e007a08dc40f081a007a089c33f0791039619783fc815b129c04a409f85d20f341e484d50a4e055c001409d8816109a04cc5c10b45025e202847c80ef017c050809480d700240c8405b85e20bd413f830880b3000c565404f8822120a024c1fb098a0c5425a403d82aa02fc09a402f868a0f22012c0bb029e04d2001c135026e03141e440018a6a0004001802513da09dc0888b1a804b03f405482771636042c2cd8aac800700040128049007a00940018001009e00bc0128097000203f42cd404f8132025c07e8054807b000c00080fd0a6a00f40a489c8807b009404b8003000214d413a80fd00aa013a012c003036e000c0f7803d00b6000407e853500b201ac4e489cb028e026401280b1009e044c08281f9140626f405c815901ea03dc502822306ea27dc187853d0a560b0c50484c5042900960a381ef02ee00f402d80fd140200944fa8105137a02e40ac80f7140a0d9418583f50a7214dc03b8bd90a9a16140eb83f1025a058a012c14702ee00f4012830b140902664e5810b135901ae29a80a90006000407e859b00d62bec0858a9080d703f416880a903de17245f9806b03aa2aa40858b1480d7288c0858a5480b3000c0f78177000214d403580590132272413a804e813302645488101021e2b1c58783f7175901ae29a800303de05dc0358059823e01644e4404f83de05dc027405984ea01644fa406b8a6a000c0bb803d000201ac04e89c9140a09d40a6830b004a27d204ec5350002000c07e82d1023614d40008003013303f4168809904ea07bc04f809d14d22f44599409d82ee06ac0f94099815a1722035c0fd14020b440d58b388007000400189e100d6044458c402785120a1c26f40038a6a000407e80a90b36000a012c05b03e2094c5e5400380022aac001810b1631000e29a800101fa0b445928aab160605d40018a610b7605ca001c0fd004d00060128001000603944f6809d01322c6c53181ad0b490396001800100d62c6c04d8bb480070b8400140b585060aa203ac3130571000e0128535000627245d3811a800714d41388002809b0cf41ae402f8372281a001c001004a000c05a802f01ca01344d0809b139500be001802502ee000403a804f005e025c028404d82ee01d404b825303ae15742a4804d17f102d6001802502ee000403a811f009f08ec4fa4003804a05dc00080750a6a000c0278559174e02d2072ca6901362c7205ac1ab1665013e4fa80b51359000e0278bf317b6027c09e8002813f06ac554404f82ee054404f804f134229a45f081ab005607ca027cbdb009e057a04fc1770a82027c53480e5146915060bb89f5137a039612980e50bb2075a000c2e1000114ce26985108a5f0c6c15c40018a6a00044f6802503562e9c595431f89fe149a000c00105c306dc01241f394ba16ec55440018a6a09c40004161800e01420a5c40b0849046624c8486800706ac58a4001804a07bc0bb805b007a14d408c80a9014602b405889c913ea272c4d0814b1402094c09f85470a96075c001816100022f642978539063e01b208cc025023206e4588414985a2046e0d58afe823300940f781770a6a154c08d814b03e604644fa89cb04a60b840018547000214bc2a2411983de075408c8ba7166504660f781d502ee16ec0a4857513ae04641688533162907ce03381ef02ee)) (q (ReplayFast.packedGroup 6 0x191233cc143027a291233bc089001e04d22e7c4250af713641b042d9801e001406f83b501b10b5e2048424859715ec16c42c785960b1c1668b8285ab141c2e742d385ae0b4c16a8b7885af2dcc16b8b748cd3102421345c78cd2279a2bdc57b0b8d19d633a8af90282294a33ac143027a290a339c2e9090519c633889a7132a04fc4d246718ce226640a089c48ce3050c09e89968c6f063c210407b80f6010c02086368cd7011c021833d06fd194602380430082283c4e0836713f905c60b885148c6f0ec431b810b020b04144d1463780860ec402085e3936e04044d343b1822204340838a6e82e30ec407e804300f6178c0838111159d01ee044807b02e1178e0218041138204144e6442d8bc62dec2168b7c8bc710bc2188b868763178c1db853d0ca219641d8866f0a7a0edc02280430a2213dc33886570c6e19ac15886ed04ba19da335c659008a010c32b869b04ba19aa338c089011609ba337c047008a010c573822b16a5178e32c808b011217cc29e85df04de0114021865704ba178a334c1a913e5197632e8245047e177232ec5df049618d232cc4f50a21194632d83db0ca1194e20484468c9b011432681c903862c8a326c0450082277c0de89ce8c6f1afc1ed86a88c6701140218269046518b60168052811b023415c462b8822110a313c27f05d907be2808524833b07bc0ce4625854a00d4214461182de184223fc31908fe0a2c177431f807a0df2117c5c3063e0e9c54483fb153a0fe408b822f067a0de41ae8ba1086e137a311c62307aa0f643f24623929a0f8c3f9461f82560b741e6461186560ff2307c2dd08ed182602281a3002a02522ffc49f0bfb13f429145f589ca14322f4c50709bd179614a85e1880a106a2cfc50104d2149a239c34507920dd41c143f189c614321e8c40b075b17441f88482866b0ba41834313884e109401c831285f3141c1bc415d891e1014156847681c700cc03940db8afa16ba02cc3b70a25000600080590d02275c32640598002197406d80590a2219342cf8085010613e427a83ad0ce209bc32982290cad016632e80010c9a167c04380850106038c28984f709ea1adc33c826f0d0a19ec25c849300b1038e00080e30ce213e428840e38002036c33a864d0b3e020c03c800701c628d41db86730bca05c45e783e90c45038e00085ff0c9a1974312859f0026001c33780df00be018c071815d14e22854539822703c629dc13a8a7482bb034431b40e380be0184515866881b717fc28a83b307c619ba02ccae1044e2b62000c05902ba0cd432e800101c6144c35b80db0c59038e2fa83b307c6189a06dc4730b3e021c042808309ee13d431584b904de18cc249825d15c208ac5a740018cba0c2c2cf80850106018c000860905f218440e980db0a2613d4137861f04ba0f4206dc0790026001c03183b30772036c2ed8bcf01c629cc08689b885f30c2c304807900ca005c009800700c6174435b860f0a260ecc1dc860501b6176c3008bcf0556038c14a8a79021a26ea000c65d0616167c042808300c217f41e2812d0002144c27a86b704de178417c81d30d860fbc37942f980c601845808227160d0006030805f145201a4009800700c60ecc1dc80db0cd20fdc2f0800113da1a8c34f85e903a6038c561400180f2001c5e78065002e018c03084730ba2286c00082ab0d3e17a407182f88bfb0c2c32c85fd03a61ac435b85130766286c35046b780ca018c54546a18b3e017c00980070772036c50f86bd0d561a842f68069019a038c50a46b18d9e28d41f186b08cb3287c12d8a090c5313d429345fd8cba167c042808300c60f4413784f5143e144c1d983e30d550f4659e822b15b90cd64fb833507b2186a19aca1f0da905764fb815d0dbe0cd451a83d30da90cd64fb815d0dbe0bee1ed86b6845b062c210415d85f6196432e80590b3e057451a81850bfa18220aec15d0c1a0f6c302415d85f6196432e80590b3e021c042808300f2004c00383d10bfa26840b880db0cd208b4096826f0d9618a435585ed0d1e272c0ae80cd0da20cd41908aa48bfb01842fe86bc85f7019403083cd0cb20bec288466980c2017c51489f5045629845364629810601e400980070c521af40c289a102e2036c52642fb89f213d435e86c107d61b2217cc05f00c20be43508687078e26d456482cf15890be617d8a3705f228ca17dc2fb05fa2b8a32ec085002a2ee40d3465980b2167c0428083002a01841e8851109ee13d40d3826f0ca6178432b825d141204b430f465795be08ac5a546538ca61b2c1f686d88ca70fa41f786e28c9f0edc28a462381c62b3c08889c08bfb04b42f0cacb04562c121e8c511075b019403084d507a1016602c865d075a196451a83db0ca50eb61e9865c80b327dc332859f010e020c032801700c217f4500812d0616195c1d683b30a2613dc27a82bf0cd20fbc02c8b1306ce2c2a1d6c653061617f4096862300f2004c00380610c9e13d428983b90bc2036c5e780cd134a041c536430b875a0c2a327c669025a017c03180610cae0fbc5848a4703a601a43308a1b0c9d28060328061079a19624fbc9f70bfa28041f18652940328d41ec865893ef2a6c51a89f707b2280254ec33d09fe0df254dc9f707c60f6450f86aa9437019403185d100be005c0038a1a9523122c2944a29945208ac51d4a8b89a6) (ReplayFast.packedGroup 6 0x14a25c7c4a507f52e2627e8526970f11642ff88de970700dc1544b7d89ea2e325bac4a507f92dce2868bc108d6237c2ff88e296cf02bc5ef44a5894a09cc29344a589ea23940b68be2815b12940564b6585c60f225a7c26d04d60252501c3b5140515762ae83f0969712140fe84489693017c032830680eb0dd403a8302967f03c41be42c593fe0b1259ec29f08492ce6206829d08492cce2158427081a0aa253fc4db09a608da21ec43d09bd1f963f283db07c223f24dac505088d25a653f896912e925c628389b488c311844b84b2b863a0ff20f4c1d303d12c9614e834106c12c7624b8484962b019458a4b1b93fe17a61a285e883eb07d40fd848482ab055407b43ad88160eb42134b19807210920bec4db02fa2b22351c245021b092c42141018d46043408089be81eb055405f80f480d700640354b1584fe007a4ccc27f13320bb24e2c24d13892c4611c823502b203da587c12107812c2e076859103e62c2610181a2960f283c5b381b316ad098e1318232955714144ff84de925b116c496477595561dd2582c2390182137a427c84f03a62272162c50705892c0e244849d03b127fe10e821f003d270e4e1836b13fd2c0610281a292d30fb44b446e18dc21b5c1f486c695ff141c1a4821f09bd0dbe19d83ef06dd2bf626e823495f70f0c14083ba95f31c9c1f7872495eb03cc11d45878b0e073c0e581b913bd2bce123884492e313944b84ae786960bba571c48f0b552b8614a8932928f1c8c1d28850922f0e741d287629217245c4858393128d2b7613e82ba94df101423b4901889e262a2acc48f0ab20fc214bc297120120ae415818f113d29b61df83fa927324e41ea8a6e9273253c1f0893892030a54480483b86560c8c04a474194da1d0441d4a6d848629b256cc2490e3d0cde146833695ab21f41c988548b070a641b043718b060dc22b1c18b0ac516462838bc28ac7119c2adc50d17262952279c405067213442c685630ab60d541104217842e13cc2c84acf880616da566c40508f12b2e0c781ed14aa15842ca4ac9884a00e40c84a47818203e24dac34709bd250e1f687da90db002c00e82a88a9710242a547e591f60f744834117822e2e8a1ccc7e510ba22441cc88768fcb21b43f28a4690db21541ce886c871301040218126870f0e241c389b515910e264a18acb0711250e4a189510726241a565c38b073a244a1c4c921071225b2564c949071a243a563c38f10a52b1618c8a289587101c2468478958313a4273883495632ac444483e911012ac61f683eb10f52ab6104827895570e8c1c783a10ea11dd63ba8397074a244a3bac75507261dd24ebc9d7060d2aa60fa81da954b09fc17746b7849e1ada19bc33706b90c6e223844506360ada551c24311b92a765d9819095370a2c2124535971e14d2447c7a507be223a545c3df0f55133e2678220882b141420a84de94ff0fbc1f5896c94f328444ba83d90ff528461e983df0fe9113628183c0855b1014508844d05591e7e53c879f07b2220a53cc3d307be1e723a0c24f0e8129de5c9850c94eb0f7c30b4a73851a03241b0493b91220f7c3d447f98ff21f7c1ee87fa8ff30f941ef893c8fbb1fe41ee83df0fb91fe649d83e50ff12196539886507ca1e7a539c3dd07be1e5a538c33f007200d41b0494b87b221aa3f1c94b07a60f643f1494b92960f7c3f04a6f87ae24da04cca11089a02623f8c3e30fe129b6124872a8fe30f541ed87f0948b0c44522451b892613ac28d4a4586520bc225cca45097129861ed87b68d7f101c24986be94a70f7c4a8411f8856109c151811e949b0f7c4364a4787422142522cbe90999290e1ed879e946f0ca41fe4a3386520fe2515c329098d179623285e4945313d42914a1b87ca218250ac3e10f2d2846203849308ed283626a83ca94131f9c1f2893685f308ec17c80ed07852666188899894030c44177491787160e7448b44b9863212e24fbc30106220d741a0833f05e927d627f84de93e70c441fc49ed8e6a092442249d785ea0c4418449cd80ca0d741af827f17dd272e01283fa938b094439a49bd87f20c7425e4435835610d24ddc28b04fe10924dcc46b0a19114e2488453179104ee0aa813a936f06642d684bc8fb713ac248851a83531f6c25f81a9086925564ae849112a9255e247849312ad26d61c783a112050b161a484de825f0b1409749af848e20e24d3c34901e208ea4ccc3190995265e123882c929b12344ad46bf856210ca2fac48f179110be21786be813302642fa47f3848e1c6a1cdc20109910e1e1cc839b070e24623f2c399073621722a2c44b0a890b561d582d48b0b11342c2422f89fe08ba3edc44b0a8d07f60fe8b888e8f063c0f646f38766144a0f7c26903dd1b8e0fb81a48db3137411c4589805616220cec0a500e105de0bb819c8d9f00d406f467987aa0f8c1f087da88db19e44de8afc88c313c427384ed1319115e3b283d90e01043e08789a285a7118422a846b13090b1e236845712550b1616382c4825f0b1c506812f14210b1e16382d28d9311bc23689268d87112c230845f125515d6493857512451b0619f83ca8d7f138c5c8851a8d7b09f45ca46b78e8e1cd412187868967105c1738482896312c404984b28a8b100c2a384910a891ac6019806e8d4726bc0838a7e8d4300b45e7469f801a0ada342c63b0562))) (q (q (ReplayFast.packedGroup 6 0x26c1c881450042008c1a783f3007e056c21781650e1e154429f824d01a500fe0ad83b307f50086010815b07f900861c8814502b610bc010803f02221bf201fc15b15120fec4d883570d7a1f2c4d5836b134605544d286c10b92150c3e6402182b60e442178a89028a0084095815507f60e141d9803f00ae268c4d8836b020a1c0a02bc03f059a055402b870302062a0a02bc2cd02aa1af42808a82807f055435e831d051a26ac53d8ab902061c0c387847106da05c2010ca890d7a056c1c8842f028a143c01089ab0d822ae45cc8513156d008604d814507e60e44544850f028e058c2a7857f00421b044d88b99061e26b413d83c705fe0172010c03f013605141f983911512056c217850f028e058c2a78531179a008403686c11732015c05b81590a5603dc0598130816f2a042898a7c80af051c05b85b8807f026c0a283f307222a24287814702c6153c5e6803f00ae02dc09883c5173214aa02bc4a5134500fe01f809b028a0fcc1c88a8902b610bc287814702c6153c5e6854d0d7a015c3608b99088e14ac3f4813102660abc059853701f2097c2cf87f68a5714ac16689b10a870f1c4d6452b957e0f1c55e4343868603da289c3c702221c12287c6bd134a2a3c1668a948a032afc1b58aba894b0b34541444793522abc1668ab2885f0ed409440c1818203ea209c31115490416088810502aa26921d4c10b020b056c1d881048723056c1c880ab07f90e460ad86a1062f0ed41fd42bf8e521c941f6873482ab02fc0aa4285862e0a1415f438d840a06921b8c9f307910da617589ff0b210d9e0cf819085d7104c1598446859713641e540db897a036c20d422982ce061e133827882ef16742eb417185961432045c2eb079102264db847680f700e458a403b83ba07640c38482804b102c242400f872a009453a800f0a8a0e5412186330aad009632c800f807600940078227072a093432583ed0112192c1c2807b094a091c31a4089808a010c114407b808e011428f85d50b82111c3228bc10c7100ee1ca83df0c0d009601286c5044e1442012c03b004a03f403d403b804a03f42cd4025804a0e5453a800f072a05c41db83ed0a0100960458394801f089c1ca80430082003c092802500760224045c5ef0bf605c2044c391020100ee28986c4804b010c0208125004a17ac1d18100804b010c0208125008a0e3c08085fb0ca206dc5ab400f8076003c3638227072a00941c783910dee01642f940258076003c3638227072a011402180890ca22d5c575808b045617cc33382390cee187426e80250d062c4c09686d68113143c32b403b8aba003e007800501be143c01d86bb07b2181a01dc50f0cae05c40448395001e00ec36986170752196c0bb8367162604b433f417780860e34575408b8722041c575403b89da0e541c7804516ae010c575804716ee0da41b8842f011602240078005002203641d480fd162600ec2a1852b02ee07645b1438d871a1a5a2cdc00f000a0362287c33f0bed089e113824d0a1d120624082ee8af3011402182328abb0e54280c3db0d7100960218041024a049c01283ca844f15e431d8395044e0fa432f863c844f15740238045044e2d4c2bc855d09fa1a1431c42278a0218d427e86450086166c218822b15da14841138ade8b37140433786348abb0e542bc863b0c960fb432083950af218ec32583ed0a1e0e3c02280430082166c4f286610aba08a612d8229046618d22cdc4e10086010421786450a0a18d41b883691382166c330c2cd0c71166e31a82290ab910be218842e86e308a45df822b06e1143e2bc83950a1e191c31d817109ea0fb4325450f872a166c287857902e213d432b865f89aa17da32bc3950dc20fb41f586ba8bf717cc1f685ea8b3715e42fd83950b361bdc362869707da196c15886e90a0a022c04480450086198c114826f0cad196e1f68641808e011402089fd036e2d4a2fdc39509ea13f428086c50d2e1ba433182b10cde13d426a83e90da617de33b83ca8b370e540238045008605c427d84f70b3609042fb86ed0d3617cc36382b1071a0edc5a8822b15c917de26a808907da0fac2f586bb076e0b840b983ca8b3719541f68666845301140218229044e2b5a2bcc4f90a0e15e4323823f0cc515e62838545072a090c2abc3df0bf515161ca83df0bed143e1ed86b4894b011402184db09a608e21cac395094a14f436e44a5849a19021cac65b047e19020d4c4030ba617542eb858f0b1614b40d44373948a016a178c4eb0a890b6e3f887e281ff13ec5c6404996ea0dcc02488b906560c8c330865f169e18a2024c049045e1d0a024c2db05ee232c287832f115a15e424f88df057a0ac432c8049119622b41ca80fd094a23945c38b7916f62c7c1df82f101ea2ba408180ff1386166c55d42f196f62c3436088cf05e20f1c5b8450f8af2122c47188cb05b60bdc18e8049115a0ccc2ab807f11ca12d428783b30e870f84460450f8092238c24588ad0aae239427e850e8aaf11ac25e855709ce0e5c286457994520dce472883f00910b6e18e8049062a0c9c18885c30a4628a42fe88ad11c6232c26a84e111ca237c1ca846b05622dcc2e285bd0af2160416d83c9119e0cec083837280931d0c5ba8b8f076a230402486610cbe2e445c44049894a198432f8049172309b4135883b07c222e2024c2790092) (ReplayFast.packedGroup 6 0xb9617283908a07017c5f6415b8756056a175c50305d510562858414828b0cf40a24461843e2c1220ac4e308c1087610e84148ba3244448e83ed123517262e586bd0609171e06c80dd006e0fd22dcc16704f116de26a86d88b470ecc1fc445989a6136c22c459b8346176420784268b0b161444741a9892206a43ed4175881205d22c2c59b113a1614128872e8b37166c3d283e307b20fe444285a310e5161650185848b470fd4209811282a70c540a94117822e0d722cdc3b30b0b21cc1f187a48b0709dc265457f8682078c2c140d381a60ccc1fc42ab855600cc182457b883a293c11045758aea262c249898e8aeb123c2488988891b26344c9848d1321159600183cc8abb12a402745018912120c10084b681b7124406d439f873e0e4c48b439f8a020e5c1cf89028a031d3c1c5875083cf079c2808a2e86f700f41bd455780d61b3a08bc3f9022e0fea2aac3b307e9088610c8220830708dc11c8203030514e610d85b6899f063c2c78565099e10720eac1e509b20752298c38f0ab512ce084844484c314c4130853883830704259417b867e053208ac40b03ca144c19a817b00620452257c4fd095e148a0f3c0670a022b440f38ada804f009c15b40a180320074436811f055501c605080708aa7123c566455183a62b0a295c425029610344eb4459804e0aea179c969130107060dc81c085a714ac16982f308ca11644c142f385a60bcc4c344b3838206dc0d589da85e710641698900840f081c2328a7683bf00740ec81df040212ca08cc2e90231014e015805285170a2c17945258932149224ec49d17ed0a8615083608a9f00d401581248a9b0f8c3e641e38036003406c40cf819e1f84065886a819f0334067879c83c3078c5338a5f03c229922a2c24d0e61150e26a84dd046d036e225840301b50a0e02282828a7f0cfc27182e106c20e1429bc28d0719050610c818f04be074c3a3814104410db619e8170840f119421041e585d2122208ac06f00fe029450581da821f0db41f18a528213136c2698234820304040848115021d054e103815283c7078c5ae81e51661078e0f381e3165914ae2ba85850d8624ca141c1790505060e0c181a28a27102c21444418162144a21ec3cb05e910ee21d844109bd10e621c843c8a2707ec5ef450f801a2f3a0e5c09100fa1a7c02841c58a1e289c0e281ca8a1f289c0e7899481f7056407d41c581520144513802b038a285a0e5c1cb14390a0e141855288270c0420945018a0207940f08a308a0328b40f18ad283e727fc0f9449f81e6141c1be446d806e037a0e3c02d00a107060e08b29039e273a0e0c1c3038a279a0ddc17d032506d641c881d031e234a0d7c0c30269058e0b181af037606d40b181af0376274a0d7c1630382071c0d789de836b06d44e741f583ea127426443b1876223f41f287ce87630f7c1ee87c687530ec41d485e286270c4c153446b876614521e2c32902c3133413b83fc825b058409683c5094a144a1e2c12d08da0f1428083d70c05111e0b6827882c305842238465025a143c23644478c8609340b0412d893e111c09686b307aa11b2223c12d08da05842358446825b04b423684a5078a14aa096c4a506d611b40b0846b025a184a295c9c90c0111b650f846c893f127c0b0846508d61b9224fc1610d2a117c349446d88da127c52e86cb0a560f6c355452b82c2129436684650d1d127e4e4860a88db0584368846b0d1d04b6317849f0d4a019402f806300c201a45318a3d05be04b433d40b388da02ca289c51307c60f941ef869d14ba1ab2289c60507c20f6c3018a5d0c19143e1eb83d30d0e2974348450187be0f644e48a5d0d95129614f8b48888f0f54345442f94d22a120e6ca4915de050454b41bb837607340e38b2282c3073c000853d02c109be0a08a4a82c309bc0b0836b0de2005404281a30d0218c40e98631000e018c00a81910c9206240dc8b2084df0584129c669000e00540c8409b8cea026a0f7c44703de266c0f0899e83df078c0f289d282c307bc03c816083df00040f7825304de14f4373426f8002113c29e869884a714f4375422393ba11d44f441ef810a020c0f782530446141413742238a22088c373437f867a0e9c1bf425397721924373800700c600540308681032e06344ea89c704a62742111c4690d3107be32c86e70446199421781ee8447088c000449f8c5e1bbc0e9867c888f26744e881e713d510be24f8a3f0de9085e19d82df042e168c23b40e981aa03a41d58124878f0a7c2bd817487230d2c1e4438d94ee17820a3c465028d0db63f383db0ff50dae03180650ba10d6e1238832861f09344d742ff873a0e7c38f42cd8aaa106a162c16907f50abe3f380cf0f5109ee25184c884bf086412cc1d304b109561c686e3099106fe0c58a5483671de41ec870682e30a7c1ae4165858a007a0b1c1630b8e276a0b1c163036606b45984163965206fc5a3415b867a141c076837e828f17941ce8a76828b2a241d38133806e0d72098c25d04360952088c411163902f605d80bd0795042e24b804e820b050c09e8a3a8207135457e40f9969e149a069c3f9015e0fea05bc0b7028204f452840b79482050c57b409b8136288202bc057143102ce5128a93027e2a9a04dcaa1027e2a3a02bca87027e2a6201fc469130d00860ad802106b60fea010c0210216)) (q (ReplayFast.packedGroup 6 0x157412182490b5a280c38f45ad848621441f187948abb15bc3d685ad0ab9171e3d6855d87c6229208bc33d022d01361d3804c822f2a241d3811682bf05b40af43eb8ba20fac1f789128aa7074c2a944ab895612b404a40478cb2011a0abc1570d81011e2e380470aba24822ebc2131775011e2e380470b3e22c42eac85d0482280c3ae45c78b3e171c31c83df0ba9171e2cf80470b5a090c5018ad88b5b280c2d645c184d209e22aec3df0fad0eae1d5831e89fb1e541ef88548953116c491435d895210442ae84fd06b916b6417824f0e6d16662c68597159902be0578522817b0b8405e85c68af30f7c490456f8f5a0f7c45442a18542007a292c24b048a20ba134c2690002126225ac4b50a510d2e1d98baa804f136426e8026800b00141a540af800a02ba0b2c00502c904e6002813882a700140a940a1800a02821b4c00506d11276002849c89eb00145ea407b800a01ea220c005088107ce00281f2897b0014555411b800a046a07cc00501f112660028b4e88bf00145b340ad800a02b21fcc00516350f36002883a871f00144ff411f800a047a1c4c005139901de0028076870300145db4095800a025200fc005003d0dfe0028b8a85b306642cc40478cb2011a0ffc3cb15ce0f32023c04705b20e540ff87c906fe0f7c48341ff85b2011c1ca837f0979046624c82e9023219cc01d84d303fe1492115c4ff0bc9011e16c804704560e241c0845e87130b641158047097a0e0650f838086ab0f8c37e432386aa133a115c7e5008e13d45c6859f071e1d3c452824110a1011e02382d907120e541fc890f0af200142cf88b104361a643088365125608ac2018323169e03e429484d51042122c1e5814d025615bc498457987b624821fcc3f9121a0e541c4804705b21534002859f115e086c34a861106ca24a41158403064603e45a784d50a52207c1e5814d091604ac2b7892e8a9b0f6c48f43f987f214d625e845e8a27093442844bd87c60f6c3e744af849a215222fc90707be1f221fcc0050712117c16c8395143e18441b2822b064612bc07c8b4f0b5a16bc26a84e109fe14a40cc85c1029a0f24245850d05ba29bc485422b8b3e0ff411583f8895f0014308831d064612f45a78a90872b0e3c2eb88fa871f0f8c1f087c6871324241f187d086cb001427e84af01f1011e02388eb0cda0b641f088e906ca0e0600284f50c52184413680f9158a15921bfc5ff0b3e28cc51b822b82da08aa023c8ef008e167c450436587b623b21aec5cb169507a60f48a5485b30b6448283d90f910b661ea854c83d307a42ca40e3854a18941b0407380e6038c0188512852f243c14b8926855713d41d98005143e02bc291422b877e13fc07080f508e5089e25485fc808f090c42340458556282a021c29906b901060588bea801f02e407b4005801e001402084fb0cb901062888004801f001432f89a1001d00462908278800b00443238005047e19141c48662802309441ca801102da010c020865705b20482008c365044e004402280430082011c1dd864b048e049c1158655039206dc2bc82751689011e1138247008e093431a4047808e011402185b70501089e008838f0bd60f0c1c0401180220e5400783ab044d004632d8535008e010c2f5837f002114d61b2865b072b09342ee436586ca003a1c7c395071e139c02280430bce11c4008850d0c6608cc2de85350be5177e0e181b7164d0e2613885788457010402289e3008626fc1c481b1045627c432a82750af1004612385de800b001400881908bbf198c12885de8c8b19140db864c8cbf0ee432b465b876a195e021804102da049a328c1f104750dfe283837e8c97192c1ce83930d51192e346838b0d111916020864d035606c44e946418ce613640a6456b8b1a16542b585610ad2050231ec63d130a11a4495463d88ba1144493463b968206dc4f74639848e1eb22e7c29f0b9d10be2078179084d07363c483df102904f609e842e8287090c457413d839a050c09e8a388c5f2ac4317888283d315840f4403f807e119c3648471124900fe31c803f126518e623186c882cb25c40b2453189ce14c21a5c4df069a0d2c00f40af8a4e0fec05783f888531b3c236842880b313ec02c448186321202317c89307de21f230ecb6f16be11d45b646178316063440c45d787ca0f843e4437d868a0df22bac3e50ec1123650483e307c21f7a216c42d16b111262ba848c81470ca4266830501460c0e18286b1060508f61ea87f4809f0ba40274027804e11220adc3d30e4d04e619e89f90756056c0a9827d06b9029e0538bdc818b04e4062801b0a0e175c09b813b01222bd40ab823d0571184e41b860d87b21e42305c72307c61be2303c76f07c61c3a302c6f907b21c9a301c01b001a037a063c0f1018d0b16256804e8407150c10185b681a30ebc16240cf819e1d9406887268c030f6444442af8c020abc06680cb10ed18063b7870f01a21cca2f0c3a70bc22a222fdca8b1125168647b83df0f8510ee1f18a42847b10ec11e437b86521332102c2e5005f0814017431f868a038427f831e844f089c3354205868a0dec07041a78b42069c102802488ff11fc1e445f7868a038427f852713ea17be0ab81ae8bcb11cc2f1c03d01c117864e580e08baf030c09c45d590aa090c454439192d225e20a9c0d501ae007a057c0af02a5) (ReplayFast.packedGroup 6 0x136423f852282031024329827d063503de141823481df10ec5268798806f136c0c140058b3e001200fc1d304be187c23d4005800a007c01b40b9884a02842e740b3811e01f410a40a189a6136c26c8183017203dc047815901dd00de238850b058e116c494401f814200dc2048505003e2f1c059831a8143007c01b84090a0a028432980b3833e2b22050c01f178e01ac01b84090a0a04b4050803902fa12f414183770b6d028616b8036803f19a401b4005803e00140b0405b82d60ff2002c01f065200dc002805b08e202841f2845b11fd028622d87d280b70c9c1978b39025a141416b8669081200e40598095050200ae19e83a7093d001600284710729001601b801f0a1600ac002812d145628cc1bd81cb077e07ec04e849b0b362e9c08e8557046609d409040058cd22f1c16b866900721024282812d063602841c7819f14560dec0518005092e12845ed8372805700dc00f810101da016c128802a80b7141c204805b05d60d1c11884de820300dc00f8101023e131c09185cd024a0274283817d047104960e58650823f0ca419381f104760ae45d08148820319a45e3805b8cd204042668bdb0c8a0b5c01c850708120ad409680a107f2016c0514101881202cc28382b5025a0ca419781f1014202541598af481e30604580848481df103c0d1810881d3099c2ff40b38a0a128c0d08444814f141c59f40a1884a2d0c213407589b603c200fc01f08e20ec2029c0530c5a10aa015c45b08e21d6200fc037003e00ac0538075024a02cc09480a108461dd4316812d05360a8c1c781550202118426a8301079603a2050c12d006e04a414d82a3071e18b456e8125084e047c05084d301de07cc132832d025e14d20f9c23502ff068c5808211099104a62158425081e0dfc084826700d603da092c29f094e05c2059c01f0056029c3ba8075016600da080c42f032102ce09680dd02460a6c1518add0c5a0e3c080823909a6109c0358191085e08cc1328267065a04d4266812f17b609d405986fc824710ac212817d01e3134c11c40a780ea007c01b836d014e03cc078812302fa049421185e905b50496091812d084a103c08d837f00620424132843e824704b4073c42b0536047a053c507175e08e40be842680eb00ac00f850b006e04b41e183c116720a7c2e7842b084a01d401a89a7023500ae096803700560a6c151838f003e029c0968427023e136426980e6814f00ac0538bc5174e1332053c50b006e00ac151812d053605fc1bc83bb0aae029c01e80eb032210bc00f81f3071e2b741c3812902461354092812f06020e0c1f54301839e283a092c1f30a160e1c1dd812d06020c941e78381160e11c41f5412384e608d2053c125014e048a11cc23906c208da21fc32d061100ae00f8037084a134c26d84d9025a00ac08d80e781ce060a015c01f02fe00dc2858379077600aa1c1c03d079500ae215802b006a1094207812d0a9e04a4075837f0212099413a832d09990dfe58085d909910de60968b39053e173c212840f02a505fe01b801f02fd0da62178590865b0cb4192809483e711c4496417f82fe0a8c14d80ed025a0e3c0f9859106c310bc584417f885610940bf84db161503a6126862e803f142c01b82d70cd200e42048505025a007c0748b3905030c6c0cf837e81d303a433481f102fa152a074c2d70cd200e4204850505360d9c18d401f85ae19a401c8409025a0d8400f80e916720cf425e40e98a0a0aa40f883c305660de200fc2d70cd200e4282812d06d2067c2c48281167203a400f42818cd20b5c01c82a903e20acc1404361825a0b5c334803905360e3c20485050a962bfc14185dd0471059e515816701450d6619784cc84f70f8c3fe41cb94560ca425c80a282cf122c3074139867a0e0a093c24d111500de01b80d188ce11c4254403b8076121a01bc5d1025a141431a803702720cbc193816d03f2025413380eb045229fc01484c501a2110c1da81cb172a180c09040298246049c0148b9c827304e423885348273174401b813904ce059c18a827b065a17ca0b3c13904ce174409683590c8d04e601b86350ba204b41ac8139098a128c13c822908bd04e6282812d0966067c09c843f065a09ec0b380eb14fe150c2218361173e172c2d88306887f0cc42da80b104f10d662e88037064a17ca01bc5d1006e099c1ac40378c6a00dc14cc16d07f900de28286350ba200dc2668213042204b414c809502ce03ac26382370a8608cc21f821f0c9616c423683090be5192e075850b15f6048a01bc635006e10e61da8be485330a642e840378ba218d421c807d04ce059c075854306c200dc2f943618242071c1b044398ba20d6609684cd07020a6625084c6806f131c25084cd042609ec133812d006e16c418440378a0a00dc1ac8299071e10e411a42b589420ad4221427b825a0e0413d80948c8f0e042644645892e131a31ac4670c670944126872a8c530cfc26f437f86fe12f2259c5050965189612688988bff03ac11945f38fba11941d8438982660e2208ec0eb023a039404a45eb922a0e2c48445e787ca0f5c3f0416982d2049a099c13306bd177626c83771369175616e81128ba3142c01f41f984ca068413c850503f207ec25945ad81ce007a230c461162115e61c784de8abb13f445887d70af217543eb83e3121d13f62ae824309fa)))) (q (q (q (ReplayFast.packedGroup 6 0xfd427e845f05ba0a341d0815d11ad0dfe14c83f10b7e0dfc175433b86760f0a01dc2d1076209741c5803a87631e4c1f1884886ff06642c783b1108216142a9882c856b0fc42df84e3056a0acc2ad82ad031e20ca1bbc385040a0dfc191811309fa27dc1c984390e750c8e1bb84fc855b163c1f18791064618da14cc3c306c605f4123830f07be09343c8417d86520a6204cc099070a116c1fa828d0559026604c817d0f4500ee01d8bc886770ba4089812c861b2dac2188b4c833b067440a43038f26074c3c442c38bae12642944173867e0b0c1e5861106ca05ca02ec199080a1e4c3c4879b03a614e419d8479012e0c3402e40ad865202b418142898f261e443ce87a30f36086c14440498092239a056c0ad07f901161748044866f0ed419b43038652016c52e85d709960c0c171838087770eec1ef83d30f6911860b5846088db15ac52a4395867e04741ca4467849a1c7a21ac4030afa162c21a8546838f09340e34465849a2bca1e1c3c302650f96126888c8763133c1d8863687870f0c5018104805305b407683af00522f921e1c24d04a20e9212fc25f0aea1c0217fc2ff128d0e9639083e50df10dfe124824f072e20d21b1c24d04a21fca1a0c2430785022e19f808a80870d0402140b9853e02e200dc01b14010b2e5068522833b074c4264071833a01c41fe42c98216108c16485e10b95075e1ef87a0806f136401b4183849a1612053c0a70ee9035e0b58186801b19a406b800d03ae060a12cc42703ee0422082c24d0209075e19f83cb007a01d20c1c24d030504ce1268864814f0cf40eb8133014d08ee5448145067a0e9c053c0a701b101d603a8426801b10ac11d809d13f62ccc21381f1001a0b2a0fdc37f074a0e5c3e5412b825609620f6c24d1065035e06b81fa83d707ac0f6417d87be223206bc0d702f9071e123883081af091c128824d14061c6a054c0a900aa071c02883b501ae0d8a056c16b015911860b7849c88bf23641d088ae88b721641d0888c88af1afc404437383c60dca226c2730a511116551889287ff142c35b89ec87232b541d08ac6862b0ba4339850107220c5418141eb837a07aa182c5cb08450b2621182c9021501de1e6830500ee0ffa165c2cb079204d404882ee8887166452a425984360962144c33b159d01be144806e82e705cc047c08f012209b425a443f90160f7c4bf443b89e20a5a182c3cd060910ce3c683df10510fa640283e512810a5e15883e885230a4414b423b8cf208ea217c49d09090dd6255848483ab141c2f241d183a204ac0ea42f392b20f8c402403b8916190200ec3750076007417944178b662e9c1ac43eb81ea1b021f4c4030866150420e429392be0fac47941df8526255c4aa41c5882e077c0e2439180fe020425b42f3882e0bca149c965129a2582148c2930522254a11ec23d129e0f643f34379875e00ba0ecc48903b2120a148c291052a24fa149c293052a24da15cc70f07be1df20f3c3db0e01041e0f7810703cd024e27b844c80770ae42978375012600ea179cb0309050b9e1bc89528583115c1f183d50e0907161738488836f25a4179839107d225ca0d6c6390fad015e33881b700ad04fe0498081042902de0d686708137026c33882c1016e0714217813f151910be54f82c11541028620480a08847125c31541ad827a06b402b43ef8b9616ec0a842018eee1dec1f78786835706ac4f241d984020762056c16f0159106e40583e312bd088e211861d0582106a0e7c4b1170906e60e784230372088a0e7c1cf036e18ec5ad847516a9088e11189e086ab0d543a74423940e27bc23a8a1288372dfc5b8847516c10fae0e98824847b0f8c11e437987c61ffa19cc29506720b32052c507075e03b41be406f878e0a7c59289d7006201bc04080a505ea2e9211dc5e704761f620c1c18307ca0de200dc01b02690f9e30087aa87af0f5c3ce83d50f310f5e1f1894a879f1eac1f1887880bb0f9c2bb805c808f011c42f43c3918a0f8c3e043bb8f6e0f6446643b181920ec21c5c38b073a0e4c434438b90a60e2c4284129825217aa1d8c28d05850e560d084de866f101420d833709a10e1e12e85f487070f7c1f1876686ff1c0c1c986fc84bf0f8c12f40af89fe02ba068c0d10c7906a627581a88343135c0d0402b8056045a0d4c463035107de0fb859a86f30f64431402789aa009a1bbc39d072622ea1b9c11305de02441a3c1730d81068626e81a107950cb61e683fc864b176c1ec85ec86030c041f183d50f690c0645e83d90f610bae3c583df10390b6e46b83df0f790b1e4b083e310190ad63de83e311810ace40d83e30f1509be123826e85031cfc13ec24f107109d63b483e30e1109be126884084bf0f8437f423b87b224d2082c105142a1e62082c3e31435015e02b810504de2bc20f9c4e503e505f60be81588463201c1f1895a82b308c41ef815884731ce41f186fa825b04b445f83df0f6108c63d783dd0f6d07ee0fd82310472090c3cc423987ca090c430423187c60f84121879683f707ec45a83e50f6107ee1f183e10f5d07ce27384e911910476269811c834711c400284fc834317bc29341838f2e0f5c3ce417d848621920afc33d079105661f288b682931ee41ef88d2825f0ed40af412d87c62982094c393073a2512092c3e30f41048e28584650ab9047e1268856823b) (ReplayFast.packedGroup 6 0x14f400581cd0a7a002c12581c10c0e079c010818d049614f4005804d01922a24005853d0eee10640c981f3025e048e2828122825f1e0400ec01d025d07060e08718809b1c640c6874b044215ec2b384030b261e0411685050216108c146804d0b95073612584690eb907060e6874a804314f400581fb08c600840e0873310ee07cc14a804b01ba0abc55a862d13650706010800b0a7a092c3034021801614f40fd81ed03e60084399804b08c610640c988170316083c4ed80a916610086005853d03da07cc0fd84630832092c0c681930e32083c59880a9016604fc4ed81c10a062fac0208a5f02de2cec58b82cf00422cd20fdc89f04961e120f9c85d04961d720f6c00b0a7a24ec0f3c53d0016092c15c41bd9122092c3be41b188c613ac24884350b5e12fc0de81b081e7099c079823283c3177c4ec41d98316063438941cd8f0603ac38741c587c61ea20dac16b14d906ce1718564832b0ecc5de418784f2061c0b9418f82f61fe20b4c18f089e0a5a09cc6df07a61b5451a82fa81ab1064169896712b2258c487849101a901161f184190f861e343d48811047a1fb410c818f05ca13b4279841b008a0ba416283cc81d7063c23640d592b221dc41280d5129102f620c82d3017a264c4c5882b11f2100c27582190af60d4c16640d5831e10ea05ecae112c502962e585c9060d012620881c50635011e0758168808704d4360403b810601942b28325049e17e41ec863e8017002c042807900be001c0318015000a10640ca804300760f0c52e821503c1010e04b800b146a044a01dc24d0c41002e02180470076010c0058047070a0e7c28380e1007a0df2021c04300160e14023823b017a0124127839702710126023804300160e1405e823b03f60f643b983930ea5002e1288047000a02940c5859f138a138c1f8855b0b7e060c2c7841d0842100414683c30016093430240438092011c021404980921e7c023824f03660f4c1ef8704814f094439440498b3e0122052c24d04a21c4a024c049070a011c0534049808e271427183c302f6060c2b180d4808f011c0248a030559011e02483c3014a03e4023819d849a0e2a023c04908320f0c07c82e50b3e02940028047032e05f4104824d07e21714296815d0986156418e80450b0903e60bd80f8832f05b4223822902e70994196400b85d2282c19a81d9001616a2024c09700920b5404cc24d072101260898099049a012204cc099022709343cf40998132035612681cc81330cfc16a80050b3e05cc2df81470bf50126002886502f6161429f80d50226012416e809882e7143427387ef07be25ba0a9c0b1012a0c9c10a40478832093443c8881008e0a542738617040d051e2c784cf14e618da09cc87b07b21e6a097c2b1166d048e182810a818f0d24063411984a2093439640af8a0a0e3c11a8237033e16b2056c2510a89025e12680ee80bb0054003819680930cfc172821d02a60a82021c0ef049e0e0c0f3870680770b0412783d6805f048c02e8049048600ec04b802f00860e141c8831f0f3d010e1248243045e280c392839309f900be1e18385008613f41c98881005e0f9a04bc05d0092090c01d850b012e0e640008385015e0e2a04bc29910f10176024824309d20f0c056805d0a1a16fc0cc879f067e05ec2c283c905ba025c18183df0339017605683c3025e000408c80490492090c09c84fd0b0a08bc1f9834f09d20bdc286838d0b7e16f4146828f0b1e05cc02e83d910961c9c10d83368273012412183c3025e02b412484e90a1a16fc04f822f06ba0a241ec8a030e4d04be0568049048600ec1ff87ab07be280c2224119878602b4024824309d20004097814702321614202850d0b7e1e7c0cc833f07920b74171847709160b0a08cc3c3025e051c024824302321e7a097c0ad0092090c01d83c307fe1eac09783df088902b6024824301de02b40248243027216140da83c300021014274850d071a16fc0ae83b1033214e4308836506a2204c2a88870836b012412183c301de051e0be836282730f0c05680490486027c1eb40ad8092090c01d83ce809301241dd80490272051c05681ed036a0b6c17581f307be063c29883ab0f6506d620c88d71072228c3db81b508da20720f9c79107be20e20f6c17b0785051e024803b11ba0f7c3e04139809204b2056c04905020ad402483bb078604b4140803b07fe05ec5f180ad0ab60f7c175818f0f2102b627081470456170c2fb83eb086e04e2024c049056602b20a3c4e71582093c39d40ad8602012601d83c304de01240a380f9017a0e1405640f9876a10e44fb8112815b0f0c19f8b65146a00ec1ff861101f202b4270853702e5051e01d826f00920f0c0f6836308ca05b450f8a0509fa18441b281f3028d0c8e3c882f187c620ca137c3c305d2027c4228113068100ee1788243007609bc3cf42f184de00ec1dd42b587420e8c39b426f856a0924121826f0076280c30242b584de00ec159c6131406093c37d83d90e790ab612683d685330e7427e426f80760c0412183d6836306c417841ed83da090c1ad415d8f4e0f8c43a403b848e057414c83c300760ab412182e504de0d8c4cb858506f2280c1c58386855b00ec1e1836306ee280c15a403b87860ba41688113055a090c01d42ad86460fc42df82b3055a07b20aec299067604b41bf83850226)) (q (ReplayFast.packedGroup 6 0xab2037c0370016003c31982ad00a7014c05c404385d20eb2007c59f006e003c014806e807f0a6c1518271015d003e037800f008600dc038808b0cd20b5c5e38039055200fc1bd408b806e010c007806f00e214f4045848d027e02cc204803f08562f1c0358bdb0b4a04d4184830701c20cac1ba82f4807f1024151829b007e12f40b28271033e040a045c043001e1024037803700e214f457f80d7026a038411e407188122a240a2833d03c612f2037c00f0116010a029c50502ea0a7c2bf80d100a602cc09f8bdb056e0c244eb84410c55014e28280d7030e15cc18480a513ae0f34256862a801f014c01b800f00e201540378211008e14f4246404788720ed4054804702a501560b680d7088e099402a407180a600dc109835880df014c01b817d001d014e01b800f140614f42468037008614f4007861100da014c0d9809504ca111c12c8beb00d6040c09a83ca80a7280c11e400f806e003c11d853d008601bc246823b01ba0754062805301ce06ec038852b084a00c408d40718a0e0a0c0798173046901be29e8037001e08ec021848d02d608ec06e850703aa04dc139805301ce15cc0dd80f70a55014e10f80c6801f14f40078607003b092c010400f806e010c007805300de084c050807104e2010c29e8037003a03543608155019103560548213014202441fe84c5167207dc12c82ed021208cc081806b0b4a05440aa80e301b206e402b880a819307dc119401d803a010a050c329053e0c245ed8bd3078d01be06b827904ca039402ac095064e0ff2029c00f00860154138805306c2161a02ac2790166007613c825903ee01ac0dd8262801f09dc13980430a7a00dc0b5801d02de0154026807101d601bc050800f046606045f3842f03de041c1b981c303920804597406f806e05bc0b584cd064e0fdc04a835f0686080a026c16f06520a7c18480d517a601ba00ec037008614f40b780eb03f6083c02a81f308de09dc00e85870816013404e4043806e002c06480df0016010a064c037001603fc0ca80c904ea092c09240d5865211842c140c990de092c3b440a7874e0db204cc28505760a1c1e4404988160c52021ca0305cd00de01b80430092094423384af07b60b542894043801600dc024811f011614f40898043012d01ce3a8875b12861d62024c0370a7a0124490403780e600dc053809905aa025a04cc073006e026429e859f0016049c04583e5012e002c093808b01aa001428685bd0b020934449887d06de010c44140a7849a029a01bc07301d2032404b8073026601cc14f82d7006e044a064c00b01920f6c080c24d10dd03a603980970a7a040404580730216010e091800d00d629c409780e9008504be1e080d905c1048e19f8171029a048c1e0410b822601ca080c073001609340eb40f1849a2252039c59f0a7a002c024897b00e604040788037021d040629e800b12f60b5c3348039037606441b481bc80e7012429e800b12f61fec07881bd00e60f8c4a84073811625f422e896d05622604276882911ee01cc4bf849303a6101c35f82d908f101ce19f88911052062404587fb07de0534039893d01d201a41e58a5b00d604d2078c53d14f1012629e8049127500de1a2850702be178c4dd803701c60fe2045c50505ae19a4080803906cd01d62768074809314f4087853d0116092c07882b90092042c3fc812380de03a41a3410b8a0a034433440758a3605dc35f40498a7a092c04580f10572012428280e90d8204d401e806b00e903a613385b901d2176412c408b87be14f404540f18a7a2842075c81704961c62068c33f01a1037e44b824b0efd035627384e512d503465388a9c8193002c16a8632817b0fc42e2852d08a6124412d8aad0981022e00587fe80cf102c339406188b22b74212405d892214ea026c17901e1012619f840b0c52022c071838e808b07842ef81aa807f0a6c151838e804713ec1528357053a15e200ec4b108922da2005c53d0016106400e8061000e004c02f864900ba092c0c685f1004605b430d813d01be28d45114023801614f409c801d8b3e002c29e803f0f52008c00e8a0307c621da01fc01d004614f4005803f0052019c0c68419032605b450180d0807f14f420c803f00460074014801d00da002c29e818d004610640c9816d14060324026850503f201240ee8b2d008a0a4a036c0b30451012620c818d0192104402481fd03ca08f2026c0d5017a0f8c0264067831a10640368a030836101407581670522107c033859481d7019c2d340d1946e032614882a7166901b609180d080cf11a42b885690ac21f5c4108931028223ba011c00b0a7a008c03384691241019e005853d07be11a43eb40238a7a002c49d801d0a7a002c011810f10521fec47b80eb12fe0f640c789748047043c2cf82d500460f7c4084023831a29e43fc843307be16841ee833f029a051c30c86150fda10fc2e9840503d2074c56584430a3e15ec105820d004601b424a8260809b20440d88804803b14f4005804d025e013400e853d001600860e28876803b14f4005804d0f52032440b8021003a16144278405037e16342ca85970ac211f40f582dd00ce01a452b8866803b03240268021003a141408584230592172c1d38a32803b002c29e88170316106444d823b10fe064c00e81f2825f11a442e40c9809a002c29e893a809b) (ReplayFast.packedGroup 6 0x12645e487c104861eaa02cc3c51271015640587ed0f521fd43ef82170f7d0136025841700b210aa025c16d000d00a6014804c802b0dac00a832900aa012c13b8055946e0052029c24d0f45012e23084ca802b02741e8804b09920dac266832f093a102c21280150626055c4cc404b809609c400a404b881602742d284888087076c554839a805303f40294017800e001401480170096010c46d404b800a09f2021c005002e001c41c88a90a2213e446384e109aa2ee446a865911ba05641dd881d0086053446988d7092605a2017c005005e1d0200bc029000e009c02a83df07ba00143d78017009501561ee83df000e009c014800500aa19640c287b30f5e05241dd87c107da0cfc3d68bb90f76113c0a680750f7901561ef804a8053001c002873f07be1bea00bc5331679001e002800700aa005c3a2801d88d608e200bc017000e0154387851109ee1c2c00e870908061bf4227830b0e060ac4270846b0e0200141608339006e02641128ae8803b0074003801700aa1c3c37e851109ee1c2c18587030562135432c871108d6018416080290e1a0534248845509622dfa014c0a305d2072a00ec007002e0154387846b04bd005e003801d08d6097c00e846b000e005c1e283e30ed9005e00e800700b611ac06e851109c213dc1858029002e0f8c3b5402987c61d8a00bc4bb002e115432c82b107c61c5c3b8849102d21da4030874916fe2aec1ec84b10052033a02dc46b000e182a02ac50b003b0134003c0070616012c00e824f049200141788007000a045a00ec007000a045c003830b0039014e00283630d45001e1228007000a0d8c086404b8096090412487a8809700143df824f0f21001e0028245000e092c3c84007800a11ac12280551772014c06e824b107a20d422e82b100962aec00389b280b32e6c1fe4055819a032c4194053800a1492028c42d0a320c32026c00506c61ccc11f8744809326e400284e90e350116398803d800a1c6c1e280451772010c396872b03b2064c228819b0079011e0c98162808b00141b187328087144428a84d309f22cf41de4041800a0d8a01fc7ed05621f5a01ec255165100ee16f8b70806f03d452383ca8017002c448402b96de29ac17e8b80805313bc12e851d0ba615b409881d104ad009e0778005047e04b2011c4290241007e402801f07be25f200fc01f12ee0f64402401f9136001447083e905e603e41208780802f005c002855c802f00140118017004e007c2e9802b048200a400282410add00ae28884d309aa2ee43ac835508d61d541ee874d167a1d5c22581470e29007e01380170a2213e45dc86590046007c3af80730eaa11ac1aa401f8a2213e400f8bb90cb2001412088b31156250c454802988d6171a013c79507be0f8c42a846b10a1008e42d8023126600140a1402380461d6c3278515121a0ee42a6402390b6001412088ae803f214c00288a70486090448c8751002f145432783b90a6900560b080170622007c205814b013a189c13f8023065e0c4c0fa833f0d8213d40a7802700560fec01483b302220052014c4810b4a1322011c01f0296027401c827f0622189c2058065062616d4198833f0d8202ac013802902f201ec1c480bb017e008c0d381210125008e01183f9161d00a61888331016202ac2c3402789be2ecc061807a803f28042098a9a802f157c4dd82ef063214a200ac0050a11004e1f187be801f0f643df400b847e236a003c2bd057602042874005800a005c0058253002e00140438085010601e4304800701da268401485b705aa004a003c005002e002c1b5805f000e018c00a801f0a7a06440078a5d001a1a9c34086490de2186c318806903a6062452c400f80160014043808300f202143048007002a0644013853d001d009e29e800500f2001c2528a35001a167c02881b70089007e0028079000e014400f400b800a002c321824d0dce13ec5c680590db60f6c3574017800a14f401d85f104961922009c0170026001c00a808d05f1007e03c8087010a020c3048007002a08540c88162801f025c0874005807a00dc0148005003e003c01b803d020a10e419780550422011a00fc037000a05f401e40058b3e00dc01e800f14060674082801f006e00f45018005006e00f4036800f032e04fc01f82ad08560454172806b17b604d4184830708820104013843c803f003c01b803d000a280c00f80430559001601b803d001e00140be83c2800b002c00780f1007a01b401b816d0786280c094800503f20cb2002c00b020200142cf862504f62cac05e401f882a001428685bf0332007c163823100920f8c3e2880f0aa21e3a024c82711ea15444b2401f882a001428685c50a5a16742df81990ada065c104801f07c601243ea880308ae1faa024c4bf0ab21244400401f83be12fc311815d11e2257400f8822807b167c00783c3007a00dc194804900b606cc1c0837a8093002c0078633007a00dc285807100920efc5194049809a03940508186807b003c1e1800f015a002c31989c5000a00dc03780490a0e0b440708345040a060c01e83850ab211cc104854b01ae06ba024c06f0016003c3198037000a014c4e2839f07e21714296850b036a06cc05683bf0092019c0c1848f1379019e03382e9095a01da024c0ad138a04640248491039d01be01b800b001e18cc0378071814e))) (q (q (ReplayFast.packedGroup 5 0x119200cc3b907f50056002830e80231454006c3b7004d000e025800d0b3e0ff400885fd059614a4136826904d604d430880b1015600640018b97004a007a008c3fd001a006c03e86110022089c00181fe80230ff400d8611023a01f4055801503420fec2cf822b005a00441da84470a42137c1a680c10045004600d822b0c2200541fd802b077e00441ca402b8b3e0ff400d822b006e184405582ab005500b600d807f07fa02ac00a859f003d00ae06e83a904bd007e0d280468037005400685c0802b0ff40068a1f098a02c42208365011e027c199400d812200341fe83110ac90036048856506321132004c00d0c16002439986f906960f7c3944009874a0054395800d0c161c7402287130df21c7c00480490b7e15b41ec8727067e05ec2cf83cb0b0a04ac38d4015801a005400d8732801b00a4000c60b030a003418e860b00021cc438f83210b461ca2006c7350e4a13b430580010e620034395801f17721c7c15f805d0e59003630580010e621cd40158585001a1cb40d480db15f20afc14685548057000439884630e6a1c94276860b091e101457180890baa2be2006c3a500021cc423187350e4a13b40068729057e16ac245804f02b5003627b86f30c15000601e8001001a1c82000c03d0e420f7439480010e5600542358732803f0ecc185801f17521cb200fc72509da1c7c00f8171067e2be402e401f8e4a13b438f84bb00ba2be4069833f06e1006e00d872907be1be200dc6f90c160f641558726802b1064017400d87c21c8a004c71f070a0e4c17f836d0e49000e00d80028003002400083c5001a0f22004c9bb0011003619f81f080130f14025801514020ff2003c23f110d0006003802d076a0f1400084d3001100061e2802d076a0004004c427084a01345e382a8800300b41da83c500022ccc20781908003012c00084db081e0024006842b006a10240bf8031006600e411a8527081e0054021840902fe00b41d78459078a0a2c20083b90002012c1fe8279098a007c02b81ac803f026c015803f0076007a01fc1a300a6088c028880c805701540e381a3005500e601683af0002012c090800501f500ce09d8120801b00b41dc8409078a00e4006801f006610341da8b83075e116400a828b081e00040258121027605fc05b803b90161fd43ef87d7007e117401d404d9632109a016c04b07f500061e2804b009a0004213842b09b6134c01683170169000602683c500962e9c26484cd064e0cbc2a483fb070a0ed402c8939000a122c0d182790002096c24c8bc900b6090c300405b87c6231202cc00500960fec1c284cd065e0c9c264848b00b2068c13c800104b6) (ReplayFast.packedGroup 3 0xf7c011400d847e092c00280250e7e001411f824b0039002e002823f04961d14006800b11850036002823f0025002e11f80050f7e001450183df0015001e00680050a2a001c0078005049a1832006c00d005600b411f8031002900b6015824d047e001c002802c8057001c002879f076a00bc123802a805f001c017879e80630f4c003402f876a0f5443b402d876a0f544614015800a005446d402b87aa20ca003c02b048a08fc004802b048e0094003402b800a00ac468824d106d00ae0028515002e1cf4006c3b9001900963278549004d001e002800711a1005e07e8245002d008e11f86fa803f0f7c3c8401b800a)) (q (ReplayFast.packedGroup 2 0xc012800880070934007400180220fcc0018517002e001400685490001001600880050052002c50183228007001400188450036003a001c0110006004c00380408027005c002800f10862df40044011800a004400a801f0017093400540118a16003c00b80110011003e005800d07e60044002824b001a) (ReplayFast.packedGroup 1 0x41238003000a24ec0038001048a000c5018008800f000412280030012091c013816d00320082002c001048a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16138 : (runProg 6 (evenMask 217) (s16138,get4 s16138 0) p16138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h94 h96 h100 h111 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s16138 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5047 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1171 71),Z6869,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2507,(R (R Z4076 u78 78) u100 100)⟩,⟨⟨(R u71 Z322 71),(R Z5389 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1694 65),(R Z7050 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2761,(R Z4416 u93 93)⟩,⟨⟨(R u28 Z549 28),(R Z5661 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1951,Z7320,Z1951,Z1951⟩,(R u121 Z3057 121),(R Z4741 u78 78)⟩,⟨⟨(R u65 Z849 65),Z5852,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2240 u111 111),(R Z7842 u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3716,Z4896⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5256 u86 86) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6894,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4192 u86 86) u90 90)⟩,⟨⟨(R u71 Z362 71),(R (R Z5419 u93 93) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1756,Z7075,Z1756,Z1756⟩,Z2857,Z4524⟩,⟨⟨(R Z593 u92 92),(R Z5691 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z2047,Z7489,Z2047,Z2047⟩,Z3255,(R Z4788 u90 90)⟩,⟨⟨Z961,Z6725,Z961,Z961⟩,Z2259,Z3803,(R (R Z4946 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5324 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z1397 28),Z6924,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2659,(R Z4286 u90 90)⟩,⟨⟨(R u65 Z428 65),Z5469,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1822,Z7173,Z1822,Z1822⟩,(R Z2903 u64 64),Z4596⟩,⟨⟨Z657,Z5745,Z657,Z657⟩,⟨(R u121 Z2117 121),(R Z7576 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3425,Z4807⟩,⟨⟨(R u20 Z983 20),(R Z6761 u111 111),(R u20 Z983 20),(R u20 Z983 20)⟩,(R Z2293 u100 100),Z3860,(R Z4965 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5363 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1569,Z6965,Z1569,Z1569⟩,Z2678,Z4356⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5501,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1893,Z7264,Z1893,Z1893⟩,Z3018,Z4670⟩,⟨⟨Z780,Z5785,Z780,Z780⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7671 u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3534,Z4849⟩,⟨⟨Z1077,Z6812,Z1077,Z1077⟩,(R u62 (R u46 Z2365 46) 62),Z3992,(R Z5013 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5051 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,Z6873,Z1182,Z1182⟩,(R u121 Z2535 121),(R Z4088 u78 78)⟩,⟨⟨(R u71 Z327 71),(R Z5396 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1701 65),Z7056,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2770 u118 118) u125 125),(R Z4474 u100 100)⟩,⟨⟨(R u28 Z556 28),(R Z5666 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7340 u111 111),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3069,(R Z4745 u78 78)⟩,⟨⟨(R u20 Z875 20),Z5864,(R u20 Z875 20),(R u20 Z875 20)⟩,Z2244,Z3756,(R (R (R Z4921 u78 78) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5296 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z1347 28),Z6901,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2611 u118 118) u122 122),(R Z4224 u86 86)⟩,⟨⟨(R u71 Z366 71),(R Z5447 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1760 u100 100),Z7089,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2862,Z4554⟩,⟨⟨(R Z598 u92 92),(R Z5699 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z2070,(R Z7499 u116 116),Z2070,Z2070⟩,(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z4792 u90 90)⟩,⟨⟨(R u20 Z971 20),Z6739,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2271,Z3823,(R (R Z4950 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5330 u90 90) u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u28 Z1404 28),Z6932,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2665,(R Z4308 u90 90)⟩,⟨⟨Z440,Z5476,Z440,Z440⟩,⟨Z1826,Z7183,Z1826,Z1826⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),Z4620⟩,⟨⟨(R u7 Z716 7),Z5759,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z2125 121),Z7599,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3445,(R Z4816 u93 93)⟩,⟨⟨(R u28 (R u20 Z987 20) 28),Z6773,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3866,(R (R Z4992 u78 78) u100 100)⟩⟩,⟨⟨⟨Z267,(R Z5373 u90 90),Z267,Z267⟩,⟨(R u96 Z1586 96),Z7003,(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R u20 Z2682 20),Z4368⟩,⟨⟨Z523,(R (R Z5521 u93 93) u100 100),Z523,Z523⟩,⟨Z1905,(R Z7276 u116 116),Z1905,Z1905⟩,(R u57 Z3022 57),Z4702⟩,⟨⟨Z791,Z5794,Z791,Z791⟩,⟨Z2204,(R Z7732 u116 116),Z2204,Z2204⟩,Z3570,Z4862⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6817,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2402,Z4008,(R Z5021 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5056 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z1217 96),(R Z6879 u116 116),(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u121 Z2544 121),(R Z4108 u78 78)⟩,⟨⟨(R u71 Z331 71),(R Z5401 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1723,Z7062,Z1723,Z1723⟩,Z2830,(R Z4488 u100 100)⟩,⟨⟨(R u28 Z563 28),(R Z5672 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u71 Z2007 71),(R Z7386 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z4750 u78 78)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z5871,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,Z2249,Z3778,(R (R Z4937 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5316 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1381,Z6906,Z1381,Z1381⟩,Z2632,(R Z4248 u86 86)⟩,⟨⟨(R u71 Z370 71),(R Z5452 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1773,Z7139,Z1773,Z1773⟩,Z2872,Z4576⟩,⟨⟨Z621,(R Z5703 u100 100),Z621,Z621⟩,⟨(R Z2078 u100 100),(R Z7520 u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3373,(R Z4796 u90 90)⟩,⟨⟨(R u28 (R u20 Z975 20) 28),(R Z6745 u111 111),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,Z2278,Z3829,(R Z4956 u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5353 u90 90) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u28 (R u20 Z1414 20) 28),Z6938,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,(R u20 Z2670 20),Z4330⟩,⟨⟨Z459,Z5486,Z459,Z459⟩,⟨Z1835,Z7203,Z1835,Z1835⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4640⟩,⟨⟨(R u71 Z736 71),Z5772,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u46 Z2141 46),Z7614,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3471,(R Z4840 u100 100)⟩,⟨⟨Z1023,Z6794,Z1023,Z1023⟩,(R (R Z2347 u111 111) u125 125),Z3881,(R (R Z4996 u78 78) u100 100)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),(R Z5377 u90 90),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z7040,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R u20 Z2686 20),(R Z4388 u93 93)⟩,⟨⟨Z535,(R Z5548 u93 93),Z535,Z535⟩,⟨Z1921,Z7294,Z1921,Z1921⟩,(R u57 Z3032 57),Z4716⟩,⟨⟨(R Z806 u78 78),Z5810,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z2212,(R Z7821 u116 116),Z2212,Z2212⟩,Z3596,Z4867⟩,⟨⟨(R u7 Z1143 7),Z6835,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2423,Z4044,(R Z5029 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5207 u86 86) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1242 57),Z6888,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2560,(R Z4115 u78 78)⟩,⟨⟨(R u7 Z335 7),(R Z5407 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1743,Z7069,Z1743,Z1743⟩,Z2853,(R Z4508 u100 100)⟩,⟨⟨Z574,(R Z5678 u100 100),Z574,Z574⟩,⟨(R u71 Z2019 71),Z7417,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3231,(R Z4782 u86 86)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z6716,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,Z2253,Z3786,(R (R Z4942 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5320 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1391 u92 92),Z6918,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2652,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u65 Z415 65),Z5460,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1814 u100 100),(R Z7155 u111 111),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2877,Z4586⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5730,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u57 Z2086 57),Z7552,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3384,Z4803⟩,⟨⟨(R u28 (R u20 Z979 20) 28),Z6752,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,Z2287,Z3837,(R Z4960 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5358 u90 90) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6947,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2674,Z4340⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5491,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1839,Z7226,Z1839,Z1839⟩,(R u121 Z2961 121),Z4648⟩,⟨⟨(R u71 Z748 71),Z5781,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2171,(R (R Z7630 u111 111) u116 116),Z2171,Z2171⟩,Z3519,(R Z4844 u100 100)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z6803 u111 111),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R u62 (R u46 Z2358 46) 62),Z3885,(R Z5002 u78 78)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5381 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z7045,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,(R (R Z2741 u54 54) u61 61),(R Z4404 u93 93)⟩,⟨⟨Z543,(R Z5584 u93 93),Z543,Z543⟩,⟨Z1925,Z7300,Z1925,Z1925⟩,(R u121 Z3047 121),(R (R Z4735 u78 78) u90 90)⟩,⟨⟨(R u65 Z840 65),Z5837,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2236 u111 111),(R Z7828 u116 116),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3656,Z4876⟩,⟨⟨(R u71 Z1163 71),Z6864,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R Z4060 u78 78) u90 90),(R Z5036 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5048 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1172 71),Z6870,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2509 57),(R Z4080 u78 78)⟩,⟨⟨(R u71 Z324 71),(R Z5390 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1695 65),(R Z7051 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2766 u118 118) u125 125),(R Z4418 u93 93)⟩,⟨⟨Z551,(R Z5663 u100 100),Z551,Z551⟩,⟨(R (R Z1971 u110 110) u118 118),Z7326,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z3058 121),(R Z4742 u78 78)⟩,⟨⟨(R u65 Z851 65),Z5854,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2241 u111 111),(R Z7844 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3722,Z4899⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5274 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1341,Z6895,Z1341,Z1341⟩,Z2596,(R Z4196 u86 86)⟩,⟨⟨(R u71 Z363 71),(R Z5424 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1757,Z7076,Z1757,Z1757⟩,Z2858,Z4540⟩,⟨⟨(R Z595 u92 92),(R Z5693 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z2058,Z7490,Z2058,Z2058⟩,(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z4789 u90 90)⟩,⟨⟨(R Z966 u84 84),Z6731,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2261,Z3805,(R (R Z4947 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5325 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z1398 28),Z6925,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2660 u116 116),(R Z4292 u90 90)⟩,⟨⟨(R u65 Z430 65),Z5471,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1823,Z7176,Z1823,Z1823⟩,(R (R Z2904 u54 54) u64 64),Z4608⟩,⟨⟨Z663,Z5754,Z663,Z663⟩,⟨(R u121 Z2119 121),Z7582,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428,Z4809⟩,⟨⟨(R u28 (R u20 Z984 20) 28),(R Z6762 u116 116),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,(R Z2294 u100 100),Z3861,(R (R Z4977 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5365 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1574 u32 32),Z6976,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u20 Z2679 20),Z4362⟩,⟨⟨Z503,Z5503,Z503,Z503⟩,⟨Z1899,Z7267,Z1899,Z1899⟩,(R u57 Z3019 57),Z4672⟩,⟨⟨(R Z782 u32 32),Z5786,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7682 u111 111),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3563,Z4859⟩,⟨⟨Z1079,Z6814,Z1079,Z1079⟩,(R u62 (R u46 Z2367 46) 62),(R Z3994 u93 93),(R Z5014 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5052 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1183 20),Z6874,(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R u121 Z2538 121),(R Z4092 u78 78)⟩,⟨⟨(R u71 Z328 71),(R Z5397 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1704 65),Z7059,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2825,(R Z4476 u100 100)⟩,⟨⟨(R u28 Z558 28),(R Z5668 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u7 Z1986 7),(R Z7380 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3071,(R Z4746 u78 78)⟩,⟨⟨(R u20 Z877 20),Z5866,(R u20 Z877 20),(R u20 Z877 20)⟩,Z2245,Z3763,(R (R Z4922 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5310 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z1349 28),Z6902,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4236 u86 86)⟩,⟨⟨(R u71 Z367 71),(R Z5449 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1762 u100 100),Z7101,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2863,Z4560⟩,⟨⟨Z599,(R Z5700 u100 100),Z599,Z599⟩,⟨Z2071,Z7506,Z2071,Z2071⟩,Z3326,(R Z4793 u90 90)⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z6741,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,Z2272,Z3826,(R (R Z4951 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5332 u90 90) u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z6933,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,Z2667,(R Z4310 u90 90)⟩,⟨⟨Z452,Z5477,Z452,Z452⟩,⟨Z1827,(R Z7185 u111 111),Z1827,Z1827⟩,(R (R Z2928 u118 118) u128 128),Z4624⟩,⟨⟨(R u7 Z719 7),Z5761,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u121 Z2126 121),(R Z7602 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3446,(R Z4824 u93 93)⟩,⟨⟨(R u28 (R u20 Z988 20) 28),Z6787,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z3868,(R (R Z4993 u78 78) u100 100)⟩⟩,⟨⟨⟨Z268,(R Z5374 u90 90),Z268,Z268⟩,⟨(R u96 Z1588 96),(R Z7036 u116 116),(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2683,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z525,(R (R Z5522 u93 93) u100 100),Z525,Z525⟩,⟨Z1914,(R Z7287 u111 111),Z1914,Z1914⟩,(R u57 Z3029 57),Z4704⟩,⟨⟨(R u96 Z794 96),Z5797,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z2207,(R Z7780 u116 116),Z2207,Z2207⟩,Z3589,Z4863⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z6818,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2404,Z4014,(R Z5026 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5198 u86 86) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1228 96),(R Z6883 u116 116),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u121 Z2547 121),(R Z4112 u78 78)⟩,⟨⟨(R u71 Z332 71),(R Z5402 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1724,Z7064,Z1724,Z1724⟩,Z2836,(R Z4492 u100 100)⟩,⟨⟨(R u28 Z565 28),(R Z5673 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u71 Z2010 71),(R Z7392 u111 111),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z4768 u86 86) u90 90)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z5872,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,Z2250,Z3780,(R (R (R Z4938 u78 78) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5317 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1388 u92 92),Z6909,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2634,(R Z4252 u86 86)⟩,⟨⟨Z387,(R Z5453 u100 100),Z387,Z387⟩,⟨Z1805,(R Z7143 u116 116),Z1805,Z1805⟩,Z2873,Z4580⟩,⟨⟨Z623,(R Z5705 u100 100),Z623,Z623⟩,⟨(R Z2079 u100 100),Z7533,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3376,(R Z4797 u90 90)⟩,⟨⟨(R u20 Z976 20),(R Z6746 u116 116),(R u20 Z976 20),(R u20 Z976 20)⟩,Z2280,Z3830,(R Z4957 u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5354 u90 90) u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1461,Z6939,Z1461,Z1461⟩,Z2671,Z4332⟩,⟨⟨Z466,Z5488,Z466,Z466⟩,⟨Z1836,Z7204,Z1836,Z1836⟩,(R u121 Z2955 121),Z4642⟩,⟨⟨(R u71 Z739 71),Z5777,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u46 Z2143 46),(R Z7615 u111 111),(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3472,(R Z4841 u100 100)⟩,⟨⟨Z1032,Z6795,Z1032,Z1032⟩,(R u62 (R u46 Z2351 46) 62),Z3882,(R (R Z4997 u78 78) u100 100)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),(R Z5378 u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z7041,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,Z2719,(R Z4392 u93 93)⟩,⟨⟨Z538,(R Z5549 u93 93),Z538,Z538⟩,⟨Z1922,Z7295,Z1922,Z1922⟩,(R u57 Z3034 57),Z4720⟩,⟨⟨Z811,Z5816,Z811,Z811⟩,⟨Z2213,Z7823,Z2213,Z2213⟩,Z3608,Z4868⟩,⟨⟨(R u7 Z1146 7),(R Z6837 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2454,Z4046,(R Z5033 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5212 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1248 57),Z6889,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2581 u54 54) u58 58),(R Z4116 u78 78)⟩,⟨⟨(R u7 Z336 7),(R Z5410 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1744,Z7070,Z1744,Z1744⟩,Z2854,(R Z4510 u100 100)⟩,⟨⟨Z577,(R Z5680 u100 100),Z577,Z577⟩,⟨(R u71 Z2022 71),Z7428,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3232 u61 61) u64 64),(R Z4784 u90 90)⟩,⟨⟨(R u20 Z926 20),Z6717,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2254,Z3787,(R (R Z4943 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5321 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1392 u92 92),Z6919,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2655,(R Z4278 u90 90)⟩,⟨⟨(R u65 Z418 65),Z5464,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1815 u100 100),(R Z7156 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2878,Z4590⟩,⟨⟨(R Z651 u93 93),Z5732,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u57 Z2095 57),(R Z7559 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3386,Z4804⟩,⟨⟨(R u20 Z980 20),Z6756,(R u20 Z980 20),(R u20 Z980 20)⟩,(R Z2289 u100 100),Z3854,(R Z4961 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5360 u90 90) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1553,Z6952,Z1553,Z1553⟩,(R u20 Z2675 20),Z4342⟩,⟨⟨(R Z488 u78 78),Z5492,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1843,Z7227,Z1843,Z1843⟩,(R u121 Z2962 121),Z4652⟩,⟨⟨Z758,Z5782,Z758,Z758⟩,⟨Z2177,(R Z7632 u116 116),Z2177,Z2177⟩,Z3521,(R Z4846 u100 100)⟩,⟨⟨(R Z1072 u86 86),(R Z6804 u116 116),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u62 (R u46 Z2360 46) 62),(R Z3976 u78 78),(R Z5004 u78 78)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5382 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u1 Z1672 1),Z7046,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2743 u54 54) u61 61),(R Z4408 u93 93)⟩,⟨⟨Z545,(R Z5653 u100 100),Z545,Z545⟩,⟨Z1928,Z7301,Z1928,Z1928⟩,(R u121 Z3048 121),(R Z4736 u78 78)⟩,⟨⟨(R u65 Z843 65),Z5841,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2237 u111 111),(R (R Z7830 u111 111) u116 116),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3658,Z4881⟩,⟨⟨(R u71 Z1165 71),Z6865,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z4062 u78 78),(R Z5040 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5049 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1174 71),(R Z6871 u111 111),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2512 57),(R Z4084 u78 78)⟩,⟨⟨(R u71 Z325 71),(R Z5393 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1698 65),Z7054,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2767 u118 118) u125 125),(R Z4420 u93 93)⟩,⟨⟨(R u28 Z552 28),(R Z5664 u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7329 u111 111),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z3059 121),(R Z4743 u78 78)⟩,⟨⟨(R u65 Z853 65),Z5855,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2242,(R Z7851 u116 116),Z2242,Z2242⟩,Z3742,Z4901⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5275 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1344 28),Z6897,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4200 u86 86) u93 93)⟩,⟨⟨(R u71 Z364 71),(R Z5444 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1758,Z7077,Z1758,Z1758⟩,Z2859,Z4544⟩,⟨⟨(R Z596 u92 92),(R Z5695 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z2059,Z7495,Z2059,Z2059⟩,(R (R Z3259 u125 125) u128 128),(R Z4790 u90 90)⟩,⟨⟨(R Z968 u84 84),Z6732,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2262,Z3806,(R (R Z4948 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5326 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z6928,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,(R Z2661 u116 116),(R Z4294 u90 90)⟩,⟨⟨(R u65 Z431 65),Z5472,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1824,Z7180,Z1824,Z1824⟩,Z2914,Z4614⟩,⟨⟨(R u46 Z667 46),Z5755,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u121 Z2121 121),Z7584,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3441,Z4811⟩,⟨⟨(R u28 (R u20 Z985 20) 28),Z6764,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,Z2295,Z3862,(R (R Z4978 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5366 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1584 96),(R Z6980 u116 116),(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2680,Z4364⟩,⟨⟨Z514,Z5504,Z514,Z514⟩,⟨Z1902,Z7274,Z1902,Z1902⟩,(R u57 Z3020 57),Z4684⟩,⟨⟨(R Z784 u32 32),Z5787,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2189,(R Z7721 u116 116),Z2189,Z2189⟩,Z3564,Z4860⟩,⟨⟨Z1082,(R Z6815 u111 111),Z1082,Z1082⟩,(R u62 (R u46 Z2368 46) 62),(R Z3996 u93 93),(R Z5018 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5053 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1194 20),(R Z6876 u116 116),(R u20 Z1194 20),(R u20 Z1194 20)⟩,(R u121 Z2541 121),(R Z4096 u78 78)⟩,⟨⟨(R u71 Z329 71),(R Z5398 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1712,Z7060,Z1712,Z1712⟩,Z2826,(R Z4478 u100 100)⟩,⟨⟨(R u28 Z560 28),(R Z5669 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u7 Z1993 7),(R Z7381 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3092 u58 58) u64 64),(R Z4748 u78 78)⟩,⟨⟨(R u20 Z879 20),Z5868,(R u20 Z879 20),(R u20 Z879 20)⟩,Z2247,Z3775,(R (R Z4935 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5313 u90 90) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1358,Z6903,Z1358,Z1358⟩,Z2620,(R Z4240 u86 86)⟩,⟨⟨(R u71 Z368 71),(R Z5450 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1764 u100 100),Z7112,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2864,Z4564⟩,⟨⟨Z609,(R Z5701 u100 100),Z609,Z609⟩,⟨Z2072,(R Z7510 u116 116),Z2072,Z2072⟩,Z3335,(R Z4794 u90 90)⟩,⟨⟨(R u20 Z973 20),Z6742,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2274,Z3827,(R (R Z4954 u78 78) u100 100)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5333 u90 90) u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z6934,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,Z2668,(R Z4316 u93 93)⟩,⟨⟨Z453,Z5481,Z453,Z453⟩,⟨Z1828,Z7196,Z1828,Z1828⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),Z4628⟩,⟨⟨(R u7 Z720 7),Z5765,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 Z2128 121),(R Z7603 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3469,(R Z4838 u100 100)⟩,⟨⟨(R u20 Z989 20),(R Z6790 u111 111),(R u20 Z989 20),(R u20 Z989 20)⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),Z3875,(R (R Z4994 u78 78) u100 100)⟩⟩,⟨⟨⟨Z269,(R Z5375 u90 90),Z269,Z269⟩,⟨(R u96 Z1589 96),Z7037,(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R u20 Z2684 20),(R (R Z4376 u93 93) u100 100)⟩,⟨⟨Z529,(R (R Z5525 u93 93) u100 100),Z529,Z529⟩,⟨Z1919,(R Z7291 u111 111),Z1919,Z1919⟩,(R u57 Z3030 57),Z4706⟩,⟨⟨(R u96 Z803 96),Z5800,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2208,(R Z7806 u116 116),Z2208,Z2208⟩,Z3591,Z4865⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6823,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2407,Z4020,(R Z5027 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5201 u86 86) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1231 u84 84) u86 86),Z6884,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,(R u121 Z2548 121),(R Z4113 u78 78)⟩,⟨⟨(R u71 Z333 71),(R Z5405 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1726,(R Z7066 u116 116),Z1726,Z1726⟩,Z2839,(R Z4504 u100 100)⟩,⟨⟨(R u28 Z566 28),(R Z5674 u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u71 Z2013 71),Z7405,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R Z4772 u86 86) u100 100)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6713,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,Z2251,Z3783,(R (R (R Z4940 u78 78) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5318 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1389 u92 92),Z6911,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2635,(R Z4254 u90 90)⟩,⟨⟨(R u1 Z392 1),Z5454,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1808,(R Z7150 u116 116),Z1808,Z1808⟩,Z2874,Z4582⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z5709,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z2081 u100 100),(R Z7544 u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3378,(R Z4798 u90 90)⟩,⟨⟨(R u20 Z977 20),Z6748,(R u20 Z977 20),(R u20 Z977 20)⟩,Z2281,Z3833,(R Z4958 u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5356 u90 90) u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6940,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2672,Z4334⟩,⟨⟨Z470,Z5489,Z470,Z470⟩,⟨Z1837,Z7221,Z1837,Z1837⟩,(R u121 Z2956 121),Z4644⟩,⟨⟨(R u71 Z742 71),Z5779,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u46 Z2154 46),(R Z7621 u116 116),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3505,(R Z4842 u100 100)⟩,⟨⟨Z1046,Z6797,Z1046,Z1046⟩,(R u62 (R u46 Z2354 46) 62),Z3883,(R (R Z4999 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5379 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 Z1640 96),Z7042,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2735,(R Z4396 u93 93)⟩,⟨⟨Z540,(R Z5550 u93 93),Z540,Z540⟩,⟨Z1923,Z7298,Z1923,Z1923⟩,(R u121 Z3045 121),Z4724⟩,⟨⟨(R u1 Z817 1),Z5821,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2224,(R Z7825 u116 116),Z2224,Z2224⟩,Z3610,Z4869⟩,⟨⟨(R u71 Z1158 71),Z6850,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2463,(R (R Z4056 u78 78) u86 86),(R Z5034 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5215 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1276 121),Z6890,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2582 u54 54) u58 58),(R Z4118 u78 78)⟩,⟨⟨(R u7 Z339 7),(R Z5413 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1746,Z7073,Z1746,Z1746⟩,Z2855,Z4516⟩,⟨⟨Z579,(R Z5686 u100 100),Z579,Z579⟩,⟨Z2030,Z7455,Z2030,Z2030⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4785 u90 90) u93 93)⟩,⟨⟨Z943,Z6719,Z943,Z943⟩,Z2256,Z3789,(R (R Z4944 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5322 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1393,Z6920,Z1393,Z1393⟩,Z2657,(R Z4282 u90 90)⟩,⟨⟨(R u65 Z422 65),Z5465,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1816 u100 100),(R Z7161 u116 116),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2899 u54 54) u64 64),Z4592⟩,⟨⟨Z653,Z5736,Z653,Z653⟩,⟨(R u121 Z2112 121),Z7569,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3388,Z4805⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z6758,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,(R Z2290 u100 100),Z3858,(R Z4962 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5361 u90 90) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1566,Z6953,Z1566,Z1566⟩,(R u20 Z2676 20),Z4344⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5493,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1871,Z7229,Z1871,Z1871⟩,(R u121 Z2963 121),Z4666⟩,⟨⟨Z771,Z5783,Z771,Z771⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7641 u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3522,(R Z4847 u100 100)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),Z6806,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R u62 (R u46 Z2362 46) 62),(R Z3986 u90 90),(R Z5006 u78 78)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5383 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1689 65),Z7047,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2744 u54 54) u61 61),(R Z4412 u93 93)⟩,⟨⟨Z546,(R Z5656 u100 100),Z546,Z546⟩,⟨Z1931,Z7303,Z1931,Z1931⟩,(R u121 Z3055 121),(R (R Z4739 u78 78) u100 100)⟩,⟨⟨(R u65 Z845 65),Z5845,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2238 u111 111),(R Z7831 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3661,Z4887⟩,⟨⟨(R u71 Z1167 71),(R Z6866 u111 111),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z4064 u78 78),(R Z5042 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5050 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1175 71),(R Z6872 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2518 57),(R Z4086 u78 78)⟩,⟨⟨(R u71 Z326 71),(R Z5395 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1700 65),Z7055,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2769 u118 118) u125 125),(R Z4472 u100 100)⟩,⟨⟨(R u28 Z554 28),(R Z5665 u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7334,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z3060 121),(R Z4744 u78 78)⟩,⟨⟨(R u65 Z856 65),Z5860,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2243,(R (R Z7852 u111 111) u116 116),Z2243,Z2243⟩,Z3754,Z4903⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5276 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z1346 28),(R Z6899 u116 116),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4216 u86 86)⟩,⟨⟨(R u71 Z365 71),(R Z5445 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1759 u100 100),Z7078,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2860,Z4548⟩,⟨⟨(R Z597 u92 92),(R Z5696 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z2064,(R Z7498 u111 111),Z2064,Z2064⟩,(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z4791 u90 90)⟩,⟨⟨Z969,Z6733,Z969,Z969⟩,Z2269,Z3809,(R (R Z4949 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z6929 u111 111),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,(R Z2663 u116 116),(R Z4306 u90 90)⟩,⟨⟨Z436,Z5474,Z436,Z436⟩,⟨Z1825,Z7182,Z1825,Z1825⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),Z4618⟩,⟨⟨(R u7 Z707 7),Z5757,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u121 Z2123 121),(R Z7586 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3443,Z4812⟩,⟨⟨(R u20 Z986 20),Z6765,(R u20 Z986 20),(R u20 Z986 20)⟩,Z2310,Z3863,(R (R Z4991 u78 78) u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5371 u90 90),Z247,Z247⟩,⟨(R u96 Z1585 96),(R Z6990 u116 116),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u20 Z2681 20),Z4366⟩,⟨⟨Z522,Z5505,Z522,Z522⟩,⟨Z1903,(R Z7275 u111 111),Z1903,Z1903⟩,(R u57 Z3021 57),Z4688⟩,⟨⟨(R u96 Z790 96),Z5788,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z2198,(R Z7727 u111 111),Z2198,Z2198⟩,Z3568,Z4861⟩,⟨⟨Z1088,(R Z6816 u116 116),Z1088,Z1088⟩,(R u46 Z2370 46),(R Z4002 u100 100),(R Z5019 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5055 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1195 20),(R Z6878 u111 111),(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u121 Z2542 121),(R Z4100 u78 78)⟩,⟨⟨(R u71 Z330 71),(R Z5399 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1715,Z7061,Z1715,Z1715⟩,Z2827,(R Z4484 u100 100)⟩,⟨⟨(R u28 Z562 28),(R Z5670 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u7 Z1995 7),Z7384,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4749 u78 78)⟩,⟨⟨Z882,Z5869,Z882,Z882⟩,Z2248,Z3776,(R (R Z4936 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5315 u90 90) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1379,Z6905,Z1379,Z1379⟩,Z2623,(R Z4244 u86 86)⟩,⟨⟨(R u71 Z369 71),(R Z5451 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1770,Z7138,Z1770,Z1770⟩,Z2868,Z4568⟩,⟨⟨Z620,(R Z5702 u100 100),Z620,Z620⟩,⟨Z2076,(R Z7519 u111 111),Z2076,Z2076⟩,Z3372,(R Z4795 u90 90)⟩,⟨⟨(R u20 Z974 20),Z6744,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2275,Z3828,(R Z4955 u78 78)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5338 u90 90) u93 93),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u28 Z1410 28),Z6937,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2669,Z4328⟩,⟨⟨Z456,Z5484,Z456,Z456⟩,⟨Z1831,(R Z7199 u111 111),Z1831,Z1831⟩,(R u57 Z2946 57),Z4636⟩,⟨⟨(R u71 Z733 71),Z5766,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z2136,Z7604,Z2136,Z2136⟩,Z3470,(R Z4839 u100 100)⟩,⟨⟨(R u28 (R u20 Z990 20) 28),Z6793,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,(R (R Z2346 u110 110) u125 125),Z3880,(R (R Z4995 u78 78) u100 100)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R Z5376 u90 90),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1605 u93 93),Z7038,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u20 Z2685 20),(R Z4384 u93 93)⟩,⟨⟨Z531,(R (R Z5530 u93 93) u100 100),Z531,Z531⟩,⟨Z1920,Z7293,Z1920,Z1920⟩,(R u57 Z3031 57),Z4712⟩,⟨⟨(R u96 Z804 96),Z5801,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2210,(R Z7817 u116 116),Z2210,Z2210⟩,Z3594,Z4866⟩,⟨⟨(R u7 Z1141 7),(R Z6827 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2413,Z4042,(R Z5028 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5206 u86 86) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1239 57),Z6887,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2550 121),(R Z4114 u78 78)⟩,⟨⟨Z334,(R Z5406 u90 90),Z334,Z334⟩,⟨Z1729,Z7068,Z1729,Z1729⟩,Z2852,(R Z4506 u100 100)⟩,⟨⟨Z573,(R Z5676 u100 100),Z573,Z573⟩,⟨(R u71 Z2016 71),(R Z7409 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3211,(R Z4774 u86 86)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6715,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2252,Z3784,(R (R Z4941 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5319 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1390 u92 92),Z6912,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2651,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u1 Z398 1),Z5457,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1813 u100 100),Z7152,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2876,Z4584⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z5715,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z2083,(R Z7550 u116 116),Z2083,Z2083⟩,Z3382,(R Z4801 u100 100)⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z6749,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,Z2284,Z3835,(R Z4959 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5357 u90 90) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6942,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u20 Z2673 20),Z4336⟩,⟨⟨Z481,Z5490,Z481,Z481⟩,⟨Z1838,(R Z7224 u111 111),Z1838,Z1838⟩,(R u121 Z2957 121),Z4646⟩,⟨⟨(R u71 Z745 71),Z5780,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2164,(R Z7627 u111 111),Z2164,Z2164⟩,Z3517,(R Z4843 u100 100)⟩,⟨⟨Z1049,Z6800,Z1049,Z1049⟩,(R u62 (R u46 Z2356 46) 62),Z3884,(R (R Z5000 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5380 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z7044,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,(R (R Z2740 u54 54) u61 61),(R Z4402 u93 93)⟩,⟨⟨Z541,(R Z5570 u93 93),Z541,Z541⟩,⟨Z1924,Z7299,Z1924,Z1924⟩,(R u121 Z3046 121),Z4730⟩,⟨⟨(R u1 Z823 1),Z5830,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2230,(R Z7827 u111 111),Z2230,Z2230⟩,Z3620,Z4874⟩,⟨⟨(R u71 Z1161 71),Z6863,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2498,(R (R Z4058 u78 78) u90 90),(R Z5035 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5255 u86 86) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1277 121),Z6892,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2585 u54 54) u58 58),(R Z4120 u78 78)⟩,⟨⟨(R u71 Z361 71),(R Z5415 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1755,Z7074,Z1755,Z1755⟩,Z2856,Z4520⟩,⟨⟨Z583,(R Z5690 u100 100),Z583,Z583⟩,⟨Z2032,(R Z7472 u116 116),Z2032,Z2032⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4787 u90 90) u100 100)⟩,⟨⟨Z958,Z6720,Z958,Z958⟩,Z2258,Z3801,(R (R Z4945 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5323 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z6923,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,Z2658,(R Z4284 u90 90)⟩,⟨⟨(R u65 Z424 65),Z5466,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1817,(R (R Z7170 u111 111) u116 116),Z1817,Z1817⟩,(R (R Z2900 u54 54) u64 64),Z4594⟩,⟨⟨Z654,Z5741,Z654,Z654⟩,⟨(R u121 Z2115 121),Z7572,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3415,Z4806⟩,⟨⟨(R u20 Z982 20),Z6760,(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2292 u100 100),Z3859,(R Z4964 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5362 u90 90) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1568,(R Z6957 u116 116),Z1568,Z1568⟩,Z2677,Z4354⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5499,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1879,(R Z7262 u111 111),Z1879,Z1879⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4668⟩,⟨⟨(R Z779 u32 32),Z5784,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7665 u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3524,(R Z4848 u100 100)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),Z6807,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,(R u62 (R u46 Z2364 46) 62),Z3990,(R Z5010 u78 78)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5388 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1692 65),Z7049,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2757,(R Z4414 u93 93)⟩,⟨⟨Z547,(R Z5658 u100 100),Z547,Z547⟩,⟨(R u46 Z1933 46),Z7314,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u121 Z3056 121),(R Z4740 u78 78)⟩,⟨⟨(R u65 Z847 65),Z5848,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2239,(R Z7832 u116 116),Z2239,Z2239⟩,Z3663,Z4892⟩,⟨⟨(R u71 Z1169 71),(R Z6867 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2506 u110 110) u128 128),(R (R Z4068 u78 78) u93 93),(R Z5045 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16138 ok16138)
