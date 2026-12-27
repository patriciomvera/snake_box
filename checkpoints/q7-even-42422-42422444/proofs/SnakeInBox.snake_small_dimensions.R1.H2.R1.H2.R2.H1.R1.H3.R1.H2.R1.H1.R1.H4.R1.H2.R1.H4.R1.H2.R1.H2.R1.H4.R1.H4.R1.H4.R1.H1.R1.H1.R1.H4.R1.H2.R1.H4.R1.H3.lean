import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s34097 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 90117) (lf 90117)) (node (lf 87971467575436) (lf 954846691940007960) (lf 87971467575436) (lf 87971467575436)) (node (lf 102816283967642) (lf 8634031091878768312378) (lf 102816283967642) (lf 102816283967642)) (node (lf 999919527894007962) (lf 828759098526138390) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1155211) (lf 3408255) (lf 1155211) (lf 1155211)) (node (lf 12148121765) (lf 918820092333621276) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182341) (lf 1035944470044786772) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777123) (lf 999900283352629284) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10805715081) (lf 954862082686615563) (lf 10805715081) (lf 10805715081)) (node (lf 129205167022243) (lf 837764096744439852) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 126451891175526) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 1071967774337515594) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118209782145171) (lf 126450683084811) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 954862083492184116) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 8781316788803793485836) (lf 14698569923) (lf 14698569923)) (lf 3326221))) (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 12819112095) (lf 1035911485635477528) (lf 12819112095) (lf 12819112095)) (node (lf 96114251522628260181950494) (lf 1035930176393625658) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610177982622) (lf 828750302701420570) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 112711552835717) (lf 83572212826136) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745419427) (lf 981870487116922908) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 117655798022230) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 1044936279760633894) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013723795) (lf 100064618610742) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292621) (lf 981879284283686956) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 828744803935240200) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 8560226106682844512324) (lf 811059) (lf 811059))) (node (node (lf 2214797321) (lf 125352782102539) (lf 2214797321) (lf 2214797321)) (node (lf 101167217803412) (lf 981883682867068980) (lf 101167217803412) (lf 101167217803412)) (node (lf 122609976631495) (lf 828759097855049740) (lf 122609976631495) (lf 122609976631495)) (lf 3162395))) (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (node (lf 10805829785) (lf 774704906270769180) (lf 10805829785) (lf 10805829785)) (node (lf 1515697) (lf 8634058123372137234508) (lf 1515697) (lf 1515697)) (node (lf 15504023779) (lf 7453376403172240179226) (lf 15504023779) (lf 15504023779))) (node (node (lf 647215) (lf 85769423388683) (lf 647215) (lf 647215)) (node (lf 15637733513) (lf 1035913683719208988) (lf 15637733513) (lf 15637733513)) (node (lf 7046995977) (lf 8486529214475047567450) (lf 7046995977) (lf 7046995977)) (node (lf 15638249700) (lf 1044936280029069354) (lf 15638249700) (lf 15638249700))) (node (node (lf 117108525670547) (lf 102262634921995) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 1053936878321745964) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 7305703361494888349704) (lf 16040714443) (lf 16040714443)) (lf 8523800663)) (node (node (lf 1269787) (lf 8633778871607937433624) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 98964503199796) (lf 105015642841239) (lf 105015642841239)) (node (lf 794711) (lf 7674755338759085572108) (lf 794711) (lf 794711)) (lf 3260711))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 12013854883) (lf 819740900531290140) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 963886876543598676) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 1071957877122252832) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 7600842271574581133446) (lf 94564442800139) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1044936280432214152) (lf 810742498443296812) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 120410282221763) (lf 126451354222688) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 8560226095687728234544) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 116557561462868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369121227842879504) (lf 8043618184630142189620) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 114912791199888) (lf 8560289124092278980616) (lf 114912791199888) (lf 114912791199888)) (lf 3195139)) (node (node (lf 8043618171440365453450) (lf 810731504266543128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416639129) (lf 1026920778652483638) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 1044936278552674324) (lf 1794139) (lf 1794139)) (lf 3473717)))) (node (node (node (node (lf 286731) (lf 3342667) (lf 286731) (lf 286731)) (node (lf 2214846491) (lf 8486484142194890063896) (lf 2214846491) (lf 2214846491)) (node (lf 483357) (lf 963872581281824826) (lf 483357) (lf 483357)) (node (lf 69825498701911) (lf 909828289865531414) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1155085) (lf 85771235328007) (lf 1155085) (lf 1155085)) (node (lf 15369412773) (lf 918820093944234012) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276495052932) (lf 1053958869091172436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777095) (lf 7674737337554715590692) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14027071633) (lf 98965106982964) (lf 14027071633) (lf 14027071633)) (node (lf 8633913990596238000266) (lf 918828890037256236) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920055308) (lf 128651317149802) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856913489) (lf 1044957171689521246) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026205551489900678) (lf 9060614240) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550824099) (lf 954862085102796852) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 6272586616372495335436) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260687))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 14966579355) (lf 6641602571436743295004) (lf 14966579355) (lf 14966579355)) (node (lf 12819292335) (lf 102262635364410) (lf 12819292335) (lf 12819292335)) (node (lf 6510338129) (lf 7305658335394219212826) (lf 6510338129) (lf 6510338129))) (node (node (lf 7527046280383705464964) (lf 810733698323546123) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15503581351) (lf 981870488190664732) (lf 15503581351) (lf 15503581351)) (node (lf 4765294601) (lf 1026938370838528086) (lf 4765294601) (lf 4765294601)) (node (lf 1908841) (lf 8560172046994641551398) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 100064014286859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96768634470564) (lf 1035922479141093420) (lf 96768634470564) (lf 96768634470564)) (node (lf 5302214727) (lf 7674521149379438624776) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 8191291226307494019142) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929289) (lf 128650914381835) (lf 88520954929289) (lf 88520954929289)) (node (lf 65424633159703) (lf 1053941275965521972) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 882806691430170636) (lf 122609976533143) (lf 122609976533143)) (lf 3293467))) (node (node (node (lf 10000343173) (lf 3441003) (lf 10000343173) (lf 10000343173)) (node (lf 10805780625) (lf 7822230220953321111580) (lf 10805780625) (lf 10805780625)) (node (lf 4765294659) (lf 1053954470105055308) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 7305649331493499338784) (lf 15772475619) (lf 15772475619))) (node (node (lf 1302673) (lf 85770362912779) (lf 1302673) (lf 1302673)) (node (lf 12416491657) (lf 85769960947740) (lf 12416491657) (lf 12416491657)) (node (lf 860169) (lf 1026940570264436826) (lf 860169) (lf 860169)) (node (lf 1630363545429098538) (lf 7674737340853250474026) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 117108525703317) (lf 1026932871938015243) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 94566456623148) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 1044936277747367944) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7986667575)) (node (node (lf 85232590957989897410068490) (lf 6641602569237720039448) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 837769593765707830) (lf 135802505322647) (lf 135802505322647)) (node (lf 712729) (lf 8559964871516177481748) (lf 712729) (lf 712729)) (lf 3195179))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 8338730055520019054755) (lf 7527109337371195686940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5704818755) (lf 8634058127770183745620) (lf 5704818755) (lf 5704818755)) (node (lf 127558718603428) (lf 7453376406470775062560) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 3288473613) (lf 94565516541963) (lf 3288473613) (lf 3288473613)) (node (lf 58827831894059) (lf 819749696624312364) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509461699) (lf 128650914381920) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574799) (lf 1071961177267748926) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84022336846697872777953286) (lf 116556688949255) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702701) (lf 8633913994989921583156) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 6051198665889813790732) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 18143888236557) (lf 7896044216647034552344) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 1053942376819408950) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224275482) (lf 8191291198819703324692) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2080595991) (lf 1053925882802733080) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 981886981401952314) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 1071957876451164182) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 81000834017446539126980612) (lf 837753102903230488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125905692565637) (lf 8634031075386093895708) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 116556689244244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 828759099599880230) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1543675923) (lf 1053941275965161483) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 8634031084182186917932) (lf 3288703019) (lf 3288703019)) (node (lf 114912724033677) (lf 7305541231908302716936) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662138960) (lf 7674737351848366751806) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 13745439023113) (lf 8053850123) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187621) (lf 8412679166894570913844) (lf 3557187621) (lf 3557187621)) (node (lf 117112082825364) (lf 828750301761896460) (lf 117112082825364) (lf 117112082825364)) (lf 3195157))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104918) (lf 7822194192156302082076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 860289795624386718) (lf 8486457149184428113996) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457250336) (lf 891813891624452122) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 253969) (lf 981870486713761799) (lf 253969) (lf 253969)) (node (lf 12416508069) (lf 1035913683048071196) (lf 12416508069) (lf 12416508069)) (node (lf 860231) (lf 1053959968602800214) (lf 860231) (lf 860231)) (node (lf 66528037642343) (lf 8560226090190170095654) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801155093) (lf 981886979388424203) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 94566456492076) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 7305604282303086018568) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 8191291228506517274698) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349909) (lf 9329115248) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107957927) (lf 1026919678603984948) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 999900281742016524) (lf 999917328870719638) (lf 999917328870719638)) (lf 3244321))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 2885984291) (lf 8412526031313100505116) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 1035940072535146572) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 828755800662294560) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433739) (lf 837764092583575563) (lf 1433739) (lf 1433739)) (node (lf 15637881009) (lf 6862999537914772619308) (lf 15637881009) (lf 15637881009)) (node (lf 58829174300739) (lf 119854821408858) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407411962027) (lf 909828291610361904) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 99516339626117) (lf 112157702848523) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226795) (lf 819754094670823476) (lf 12819226795) (lf 12819226795)) (node (lf 6510223437) (lf 8191237149027105013768) (lf 6510223437) (lf 6510223437)) (lf 135805122822326)) (node (node (lf 120407060603027) (lf 774702706844860440) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925142) (lf 954863183003811894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256153) (lf 7674566191972782178324) (lf 6510256153) (lf 6510256153)) (lf 3326251))) (node (node (node (lf 10268778629) (lf 3449251) (lf 10268778629) (lf 10268778629)) (node (lf 10773348923200854310916) (lf 837755299040804892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6778691653) (lf 1053958868151566420) (lf 6778691653) (lf 6778691653)) (node (lf 1892455) (lf 7305658340891777351716) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 94567329103916) (lf 5435957257) (lf 5435957257)) (node (lf 102816082665643) (lf 7527109346167288709164) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 1035953266137808996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 1044942878038360132) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 84023517546408279781031942) (lf 117656804851798) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686289) (lf 7822338320538517733428) (lf 11879686289) (lf 11879686289)) (node (lf 6107586579) (lf 828743704692031500) (lf 6107586579) (lf 6107586579)) (lf 3227913)) (node (node (lf 2214830101) (lf 7822338305145354944536) (lf 2214830101) (lf 2214830101)) (node (lf 34638576050203) (lf 7822338323837052616762) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 7674566193072293806102) (lf 122610245066955) (lf 122610245066955)) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 6375596055) (lf 1026904285441196056) (lf 6375596055) (lf 6375596055)) (node (lf 69823216672815) (lf 102262098362426) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245099727) (lf 7674755344256643710998) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 112710479126669) (lf 1053925885017407512) (lf 112710479126669) (lf 112710479126669)) (node (lf 10846928735012479320070) (lf 8043744272225569259548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 963883583311200390) (lf 1026938369496318038) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805726941383) (lf 891813892429758502) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403094675) (lf 98965107179572) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 963864886311043116) (lf 3288703013) (lf 3288703013)) (node (lf 114362968260748) (lf 5903633718300100444168) (lf 114362968260748) (lf 114362968260748)) (node (lf 974947) (lf 8191246189211708604484) (lf 974947) (lf 974947))) (node (node (lf 1677910025) (lf 1053967664244621323) (lf 1677910025) (lf 1677910025)) (node (lf 101716973625493) (lf 981883681256456244) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376054855) (lf 7305658327697637818380) (lf 6376054855) (lf 6376054855)) (lf 3227927))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 87046200935750735069642768) (lf 8486276978811053899804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819243169) (lf 954875279644983372) (lf 12819243169) (lf 12819243169)) (node (lf 6778806307) (lf 1044936278955327514) (lf 6778806307) (lf 6778806307))) (node (node (lf 385035) (lf 85768349646859) (lf 385035) (lf 385035)) (node (lf 11879637129) (lf 85770363469852) (lf 11879637129) (lf 11879637129)) (node (lf 7047094341) (lf 1026940568519573594) (lf 7047094341) (lf 7047094341)) (node (lf 7584161893) (lf 8560081977201117233194) (lf 7584161893) (lf 7584161893))) (node (node (lf 86321931657363) (lf 1053944574500093963) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 8634112148975479734316) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 7674584199774221926408) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 8781695128555888640080) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302635278484) (lf 6346382606463792283672) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101717107859607) (lf 1035926878798266420) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 7453376395475658784780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 11476967587) (lf 810733702887145500) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 963886874932985940) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339044) (lf 891813892027105312) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1695879) (lf 981879282806915083) (lf 1695879) (lf 1695879)) (node (lf 1044936280432230564) (lf 810742497369554988) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 99740291233317385788735498) (lf 1053967664244621408) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139946) (lf 1071957878195994672) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 6641530511650192507012) (lf 112158642372619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 819754096684089396) (lf 16040583343) (lf 16040583343)) (node (lf 7584096337) (lf 8560181037701221892104) (lf 7584096337) (lf 7584096337)) (lf 1720444884563640382)) (node (node (lf 120409073868947) (lf 810731502253277208) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 981884782378696758) (lf 12416639157) (lf 12416639157)) (node (lf 991329) (lf 828755799856988180) (lf 991329) (lf 991329)) (lf 3244337))) (node (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 15369281699) (lf 837755300114546716) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 1026937270790029396) (lf 125908377182403) (lf 125908377182403)) (node (lf 65428391780423) (lf 7305703376888051138596) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 9731940489) (lf 837768496066019380) (lf 9731940489) (lf 9731940489)) (node (lf 129205167038635) (lf 8412553061706957799468) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 125352379547748) (lf 1679437) (lf 1679437)) (node (lf 131407411994831) (lf 1071965575314260038) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 118208171548823) (lf 1053962166686400523) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959873587) (lf 918833287546896436) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 7453151215494289850380) (lf 14295916691) (lf 14295916691)) (lf 3195149)) (node (node (lf 86322065875085) (lf 8043735262827291246616) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 918836586081779770) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489244874) (lf 828753600967917590) (lf 122060489244874) (lf 122060489244874)) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 86321998758028) (lf 954846692342661144) (lf 86321998758028) (lf 86321998758028)) (node (lf 855786745484361882) (lf 954865383100809274) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 7305703369191469744150) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 11611185285) (lf 8486421093999130017820) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276964839618) (lf 1035944470581657684) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608643271) (lf 1044936279626416164) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879456905) (lf 963869282075574283) (lf 11879456905) (lf 11879456905)) (node (lf 6862972516324592599178) (lf 837764097147093036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104516) (lf 126452293828710) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407344681134) (lf 999913478834339920) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 118209782210711) (lf 128649974775819) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550856883) (lf 8486457135990288580660) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 828744804203675660) (lf 14698569875) (lf 14698569875)) (lf 3162383))) (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 14966595743) (lf 1053925883742339096) (lf 14966595743) (lf 14966595743)) (node (lf 12819325111) (lf 1035930176930496570) (lf 12819325111) (lf 12819325111)) (node (lf 122610177917086) (lf 7305631313796454940698) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 112711552966797) (lf 83572212875288) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282290339) (lf 8412697168098940895260) (lf 12282290339) (lf 12282290339)) (node (lf 5436399685) (lf 117656200675414) (lf 5436399685) (lf 5436399685)) (node (lf 9076870068535266394278) (lf 1071957877524906022) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 100064887046198) (lf 14161207443) (lf 14161207443)) (node (lf 95119232770189) (lf 981879284820557868) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 7010438362724686807048) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 8560289157077627813956) (lf 679987) (lf 679987))) (node (node (lf 88520954929301) (lf 126451891093515) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499191) (lf 981883683269722164) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 7305703363693911605260) (lf 122609976631447) (lf 122609976631447)) (lf 3195163))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 88521223381137) (lf 6715425576528734748700) (lf 88521223381137) (lf 88521223381137)) (node (lf 1515681) (lf 981896877006602316) (lf 1515681) (lf 1515681)) (node (lf 15772459235) (lf 7674737332057157451802) (lf 15772459235) (lf 15772459235))) (node (node (lf 81605370723245044590002182) (lf 85770967646236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416589989) (lf 1035913684256079900) (lf 12416589989) (lf 12416589989)) (node (lf 860241) (lf 8634103167064992415834) (lf 860241) (lf 860241)) (node (lf 1925227) (lf 1071957877793341482) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 102263910498362) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 1053936878858616876) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 882806691161735176) (lf 14966972615) (lf 14966972615)) (lf 8523800631)) (node (node (lf 50031738724379) (lf 702645112269930520) (lf 50031738724379) (lf 50031738724379)) (node (lf 100617327796375) (lf 7527109351664846848054) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967255) (lf 8560226075896518934540) (lf 8120967255) (lf 8120967255)) (lf 3309863))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 15235080355) (lf 819740901605031964) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 963886876946251860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 7305766425083811184672) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187857) (lf 94567328907308) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 810742498980167724) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 126451891093600) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 936853188446388286) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822230220957885309060) (lf 1053958868151468043) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124826914795126800) (lf 837768493180338228) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912791199888) (lf 5534689831825006821388) (lf 114912791199888) (lf 114912791199888)) (lf 3227907)) (node (node (lf 8043618172539877081226) (lf 7822239225953552613400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416639129) (lf 1035927977907241014) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 1071957876316946452) (lf 52232909840411) (lf 52232909840411)) (lf 3522869)))) (node (node (node (node (lf 548875) (lf 3375437) (lf 548875) (lf 548875)) (node (lf 2214846487) (lf 981868289704280088) (lf 2214846487) (lf 2214846487)) (node (lf 434221) (lf 8412679170193105797178) (lf 434221) (lf 434221)) (node (lf 69825498701903) (lf 936849887629803542) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 42334217805837) (lf 112159246352395) (lf 42334217805837) (lf 42334217805837)) (node (lf 15369281669) (lf 918820094346887196) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276964839556) (lf 1053958869493825620) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407277777063) (lf 8560181053094384680996) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14027202705) (lf 98962489376779) (lf 14027202705) (lf 14027202705)) (node (lf 8633913991695749628042) (lf 918828890439909420) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082885) (lf 8456700016) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913457) (lf 1071978769453793374) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7896026205551422750854) (lf 7516979211) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824083) (lf 954862085505450036) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 828747003226963980) (lf 117112149942421) (lf 117112149942421)) (lf 3293455))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 12819095703) (lf 6715389547731715719196) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 102263038017594) (lf 12819292319) (lf 12819292319)) (node (lf 6510338081) (lf 828755800259641370) (lf 6510338081) (lf 6510338081))) (node (node (lf 7527046286980976582794) (lf 837755296490422283) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15503646887) (lf 981870488727535644) (lf 15503646887) (lf 15503646887)) (node (lf 663623) (lf 1026938371241181270) (lf 663623) (lf 663623)) (node (lf 62129454243941) (lf 7453376409769309945894) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 918836583665713163) (lf 1220629) (lf 1220629)) (node (lf 96768634470540) (lf 1053936877919010860) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989323) (lf 8559964864919107715080) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 8560226107782356140102) (lf 2023603) (lf 2023603))) (node (node (lf 101715631349911) (lf 128652189565034) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437512784544503578662) (lf 98963563479092) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653068439) (lf 891813890684928012) (lf 135804653068439) (lf 135804653068439)) (lf 3326235))) (node (node (node (lf 11074084997) (lf 3457387) (lf 11074084997) (lf 11074084997)) (node (lf 725166411895472272) (lf 7896017197248293535772) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5033730115) (lf 112157703012428) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 7674584212968361459744) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433745) (lf 85771236130844) (lf 1433745) (lf 1433745)) (node (lf 15637880997) (lf 85770363600924) (lf 15637880997) (lf 15637880997)) (node (lf 12101532530699875680264) (lf 1035947769116541018) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 1630363545428901930) (lf 8560181056392919564330) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 99516071190661) (lf 1026932874555457612) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819243183) (lf 94566456688684) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 1071957875511640072) (lf 1712209) (lf 1712209)) (lf 16577781975)) (node (node (lf 102815008792731) (lf 7822194189957278826520) (lf 102815008792731) (lf 102815008792731)) (node (lf 135801968320663) (lf 837769594705231926) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120885273) (lf 828747003763834900) (lf 8120885273) (lf 8120885273)) (lf 3244331))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 1351717) (lf 7822257242551085383708) (lf 1351717) (lf 1351717)) (node (lf 55530505150531) (lf 981901275053113428) (lf 55530505150531) (lf 55530505150531)) (node (lf 1044961022799544484) (lf 7674737335355692335136) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 5435957261) (lf 94567329038380) (lf 5435957261) (lf 5435957261)) (node (lf 90067113590792198824411146) (lf 819749697698054188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 8053981280) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574767) (lf 891820490707484740) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84023517438318590189256710) (lf 117656804655190) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450159) (lf 837768494254080052) (lf 1450159) (lf 1450159)) (node (lf 6107603027) (lf 6124985642184786214924) (lf 6107603027) (lf 6107603027)) (lf 3482023)) (node (node (lf 15944730714125) (lf 837753100017549336) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515673) (lf 100063612108854) (lf 1515673) (lf 1515673)) (node (lf 1558297154224209946) (lf 7305604289999667413014) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162431)))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 1106053) (lf 1106053)) (node (lf 4228112411) (lf 83570400690200) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705591) (lf 1026922976333529146) (lf 69823216705591) (lf 69823216705591)) (node (lf 105784551419033653416149022) (lf 7674728322658879438870) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 81000834017453136196747268) (lf 83571944194072) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125906229436549) (lf 954848890426392604) (lf 125906229436549) (lf 125906229436549)) (node (lf 118211393151171) (lf 8412697199984778100822) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143526599) (lf 7305703377987562766374) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 98963563118603) (lf 1812111379) (lf 1812111379)) (node (lf 26941055131661) (lf 954857687056285740) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968260804) (lf 7305577260705321746440) (lf 114362968260804) (lf 114362968260804)) (node (lf 1657386792662138928) (lf 8560181067388035842110) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1677910037) (lf 9329115232) (lf 1677910037) (lf 1677910037)) (node (lf 3557072917) (lf 963869283820683316) (lf 3557072917) (lf 3557072917)) (node (lf 117112082825364) (lf 7305631306099873546252) (lf 117112082825364) (lf 117112082825364)) (lf 3227925))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 1318945) (lf 8043555121041219354652) (lf 1318945) (lf 1318945)) (node (lf 12819308721) (lf 8634031101774372962380) (lf 12819308721) (lf 12819308721)) (node (lf 1859683) (lf 909828290133966874) (lf 1859683) (lf 1859683))) (node (node (lf 385041) (lf 981870490002604060) (lf 385041) (lf 385041)) (node (lf 11208532105) (lf 1053928081825988636) (lf 11208532105) (lf 11208532105)) (node (lf 581641) (lf 117655798153302) (lf 581641) (lf 581641)) (node (lf 7584161895) (lf 8781587019075087368230) (lf 7584161895) (lf 7584161895))) (node (node (lf 46732801187861) (lf 981886982677020730) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 8634103141776224976940) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 828750301493461000) (lf 7449862223) (lf 7449862223)) (node (lf 135255098540210) (lf 8560226109981379395658) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 101715631349897) (lf 8456634379) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107957911) (lf 1026919679140855860) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 1044936278015803404) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3277089))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 3422855203) (lf 8486313007608072929308) (lf 3422855203) (lf 3422855203)) (node (lf 13624713411) (lf 1053954470507790412) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 7305676353091263610912) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695883) (lf 918828887084204043) (lf 1695883) (lf 1695883)) (node (lf 15637815433) (lf 7527082324569524437036) (lf 15637815433) (lf 15637815433)) (node (lf 99739700883462732043010058) (lf 119855224062042) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 936849889374634032) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117108525670533) (lf 112159515082828) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040452267) (lf 8633895980591412068404) (lf 16040452267) (lf 16040452267)) (node (lf 7583965261) (lf 8560172030501967134728) (lf 7583965261) (lf 7583965261)) (lf 206716307161192)) (node (node (lf 120409073885339) (lf 6862999526919656341528) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076626847213796245654) (lf 954863184614424630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 991317) (lf 8560009907512451268628) (lf 991317) (lf 991317)) (lf 3391789))) (node (node (node (lf 10268844169) (lf 3473785) (lf 10268844169) (lf 10268844169)) (node (lf 88255274414894044026257412) (lf 8412553052910864777244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042086981) (lf 116555749523540) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 828755800930730020) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288604689) (lf 94566456066059) (lf 3288604689) (lf 3288604689)) (node (lf 129204361732267) (lf 7822257251347178405932) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456714) (lf 1035953266674679908) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 110620845065368920025317422) (lf 1071964475802632260) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 100615582834835) (lf 117655797940235) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450129) (lf 8043699249423435006004) (lf 1450129) (lf 1450129)) (node (lf 14430150867) (lf 7010429357724455305228) (lf 14430150867) (lf 14430150867)) (lf 3260681)) (node (node (lf 1946329101) (lf 918817893310365720) (lf 1946329101) (lf 1946329101)) (node (lf 11584834533905444192282) (lf 918836585008037946) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245066907) (lf 8560009908611962896406) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 6375858207) (lf 1026904285978066968) (lf 6375858207) (lf 6375858207)) (node (lf 69823216672799) (lf 102262635233338) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245099679) (lf 8191291199919214952470) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 112711552868493) (lf 83570936971271) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144907794593103878) (lf 963856088607408156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177349128326) (lf 1035945568885276758) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941351) (lf 909828290939273254) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013707411) (lf 98964099989515) (lf 12013707411) (lf 12013707411)) (node (lf 26941055082509) (lf 963864886713696300) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713499443340) (lf 6051207670890045292552) (lf 112713499443340) (lf 112713499443340)) (node (lf 974931) (lf 8560181070686570725444) (lf 974931) (lf 974931))) (node (node (lf 18143619751945) (lf 125351842578443) (lf 18143619751945) (lf 18143619751945)) (node (lf 101167217918116) (lf 8412697181293080428596) (lf 101167217918116) (lf 101167217918116)) (node (lf 6376054807) (lf 828755799320117260) (lf 6376054807) (lf 6376054807)) (lf 3277079))) (node (node (node (lf 1409392645) (lf 3506533) (lf 1409392645) (lf 1409392645)) (node (lf 10625756950164884619280) (lf 8633850931400998748188) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1564849) (lf 963882477960216652) (lf 1564849) (lf 1564849)) (node (lf 7181492323) (lf 1071957876719599642) (lf 7181492323) (lf 7181492323))) (node (node (lf 385031) (lf 85771235885084) (lf 385031) (lf 385031)) (node (lf 15637815463) (lf 8486529180390187106332) (lf 15637815463) (lf 15637815463)) (node (lf 5436383241) (lf 119854284406874) (lf 5436383241) (lf 5436383241)) (node (lf 8121032805) (lf 909828291207708714) (lf 8121032805) (lf 8121032805))) (node (node (lf 99516071190675) (lf 1053944576715079738) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 1035922479812231212) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 828753600028393480) (lf 16040730831) (lf 16040730831)) (lf 8121147479)) (node (node (lf 828746454143238280) (lf 6641530511643681980440) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669479) (lf 1053941276905127988) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272597) (lf 7674737324360576057356) (lf 6510272597) (lf 6510272597)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 12013838499) (lf 810733703289798684) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 8412679184486756958292) (lf 14161600707) (lf 14161600707)) (node (lf 13134550210374361710628) (lf 936849888300892192) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1433759) (lf 981879286095626284) (lf 1433759) (lf 1433759)) (node (lf 1044931881714614408) (lf 8412526040109193527340) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 113813212455107) (lf 125351842578528) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857655943338) (lf 7305766433879904206896) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7822122132367603810436) (lf 116554675683335) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 7527109350565335220276) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 8191291192222633558024) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1720444884563509310)) (node (node (lf 6862900449933387776138) (lf 8633886957998994522136) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416639157) (lf 100063075106870) (lf 12416639157) (lf 12416639157)) (node (lf 794649) (lf 828759098391920660) (lf 794649) (lf 794649)) (lf 3260721))) (node (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 99517413499043) (lf 837755300651417628) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 1026937271326900308) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 8560081973902582349860) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 918833285130780683) (lf 10805715085) (lf 10805715085)) (node (lf 102816082649251) (lf 8486340038001930223660) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921925) (lf 125352782200932) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994799) (lf 936859785516154954) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 118209782161559) (lf 119854821228555) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282405043) (lf 918833288083767348) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 7674512144379207122956) (lf 14698602707) (lf 14698602707)) (lf 3244301)) (node (node (lf 88521223348365) (lf 954846690329395224) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155454634) (lf 7896161328929044070458) (lf 104466155454634) (lf 104466155454634)) (node (lf 122060489244826) (lf 7305658333195195957270) (lf 122060489244826) (lf 122060489244826)) (lf 3227975))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 87971467526284) (lf 963853889584152600) (lf 87971467526284) (lf 87971467526284)) (node (lf 483381) (lf 954865383637680186) (lf 483381) (lf 483381)) (node (lf 53332690034775) (lf 7674638250666331865110) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1400971) (lf 3473791) (lf 1400971) (lf 1400971)) (node (lf 15369347237) (lf 8633995046589074866204) (lf 15369347237) (lf 15369347237)) (node (lf 954875284410613892) (lf 1035944470984310868) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643239) (lf 1071957877390688292) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14026940553) (lf 981883680853491723) (lf 14026940553) (lf 14026940553)) (node (lf 8633859947400709554314) (lf 918828888426643500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104460) (lf 126452293894246) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407076245678) (lf 1044949475108126800) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6715326495144419672198) (lf 128652189450336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 8634031088580233429044) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 7305586270103599759372) (lf 1744981) (lf 1744981)) (lf 3211535))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 10671579287) (lf 83570937692184) (lf 10671579287) (lf 10671579287)) (node (lf 12819325103) (lf 1053944574903140410) (lf 12819325103) (lf 12819325103)) (node (lf 122609909481630) (lf 7305649328194964455450) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 6346382602072256233604) (lf 774704900767711243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15503515811) (lf 8486484144393913319452) (lf 15503515811) (lf 15503515811)) (node (lf 581701) (lf 8634103164865969160278) (lf 581701) (lf 581701)) (node (lf 9076843046387410583718) (lf 7305766428382346068006) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013756563) (lf 1026920777309929483) (lf 12013756563) (lf 12013756563)) (node (lf 97318390243469) (lf 981879285223211052) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 7231799291609604079624) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 8781695121958818873412) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84122774184073) (lf 126453166309478) (lf 84122774184073) (lf 84122774184073)) (node (lf 30239992635415) (lf 1026919677798645812) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 8560081960708442816524) (lf 118211661586583) (lf 118211661586583)) (lf 3244315))) (node (node (node (lf 4630814725) (lf 3359083) (lf 4630814725) (lf 4630814725)) (node (lf 10805813401) (lf 6862999529118679597084) (lf 10805813401) (lf 10805813401)) (node (lf 1450145) (lf 1026932871938179148) (lf 1450145) (lf 1450145)) (node (lf 15369789635) (lf 8560181047596826542106) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187979) (lf 85769960259595) (lf 1187979) (lf 1187979)) (node (lf 11879620745) (lf 1053928082765594652) (lf 11879620745) (lf 11879620745)) (node (lf 663561) (lf 1026940569324912730) (lf 663561) (lf 663561)) (node (lf 61030076604459) (lf 8560172049193664806954) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 86321931657349) (lf 102263037575179) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449600047) (lf 1053936879261270060) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 891813890416492552) (lf 16040714439) (lf 16040714439)) (lf 7986798679)) (node (node (lf 85231410240267290920763402) (lf 702645112806801432) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 837769592691966006) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272537) (lf 828744804740546580) (lf 6510272537) (lf 6510272537)) (lf 3326247))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 12013887651) (lf 819740902141902876) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 981901273442500692) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 7305793446681575456800) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1140957193) (lf 1026915279751708683) (lf 1140957193) (lf 1140957193)) (node (lf 58826892337187) (lf 810742499382820908) (lf 58826892337187) (lf 58826892337187)) (node (lf 129207314784459) (lf 126452293746784) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574827) (lf 999903583229689918) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237015) (lf 116557293224020) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 8412553066105004310580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027440272) (lf 5682263784414951669772) (lf 14027440272) (lf 14027440272)) (lf 3260675)) (node (node (lf 1286173) (lf 819738703118647320) (lf 1286173) (lf 1286173)) (node (lf 1515701) (lf 1035927978309894198) (lf 1515701) (lf 1515701)) (node (lf 50033349713947) (lf 7674701299961603538964) (lf 50033349713947) (lf 50033349713947)) (lf 3359031)))) (node (node (node (node (lf 286739) (lf 3391821) (lf 286739) (lf 286739)) (node (lf 4228128799) (lf 1026904284635856920) (lf 4228128799) (lf 4228128799)) (node (lf 434205) (lf 963872582892437562) (lf 434205) (lf 434205)) (node (lf 69825498701855) (lf 999900282413105174) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 80999653353768227677749252) (lf 9060483083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517413499013) (lf 7896161312436369653788) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 116556286525524) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 8560226089090658467876) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7674638256168252833928) (lf 98965375418420) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1417261) (lf 7896161321232462676012) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 5460866824533992112136) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 1071984267011932264) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253401) (lf 9329049696) (lf 1253401) (lf 1253401)) (node (lf 6863008549520194945170) (lf 8043744285419708792884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295908548) (lf 7305604284502109274124) (lf 14295908548) (lf 14295908548)) (lf 3326223))) (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 14966579351) (lf 6862963500321660567580) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309487) (lf 102263038083130) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332689952801) (lf 828759098794573850) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046286980775231620) (lf 837755301926486044) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8486322024707295297670) (lf 981870489130188828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094343) (lf 1035945569556414550) (lf 7047094343) (lf 7047094343)) (node (lf 66527500755045) (lf 7674737338654227218470) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 29139004497941) (lf 954865381221548043) (lf 29139004497941) (lf 29139004497941)) (node (lf 95119165653132) (lf 94565516967980) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731147) (lf 8781325793804024987656) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 8781587036667273412678) (lf 1859795) (lf 1859795))) (node (node (lf 101715094462601) (lf 128651317035019) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437512784544503578646) (lf 98964100350004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 909828289194442764) (lf 135804116066455) (lf 135804116066455)) (lf 3178785))) (node (node (node (lf 13221568645) (lf 3506539) (lf 13221568645) (lf 13221568645)) (node (lf 1335331) (lf 8043591149838238384156) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 112158239883340) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 828753601639006240) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695889) (lf 810742494416699403) (lf 1695889) (lf 1695889)) (node (lf 15637717129) (lf 85770363666460) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 1035947769519194202) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 8560226092389193351210) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 117108257235077) (lf 1053954470104891403) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040468655) (lf 6863008549512073887796) (lf 16040468655) (lf 16040468655)) (node (lf 6510223439) (lf 7305793433487435923464) (lf 6510223439) (lf 6510223439)) (lf 16577781943)) (node (node (lf 120407194837147) (lf 7895981166252251250712) (lf 120407194837147) (lf 120407194837147)) (node (lf 7010591510958326464662) (lf 918834385984782390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794709) (lf 828750302298767380) (lf 794709) (lf 794709)) (lf 3260715))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894341157) (lf 7896044218846057807900) (lf 55528894341157) (lf 55528894341157)) (node (lf 5704884293) (lf 1026937269984690260) (lf 5704884293) (lf 5704884293)) (node (lf 125909249589412) (lf 8560181050895361425440) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 2214731785) (lf 94567060668460) (lf 2214731785) (lf 2214731785)) (node (lf 90068884478223274941366282) (lf 819749698234925100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 8456634464) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324327) (lf 909834889216999492) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84023517546404981246148614) (lf 117657073090646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1450157) (lf 837768494790950964) (lf 1450157) (lf 1450157)) (node (lf 6107619411) (lf 6272559594774731063308) (lf 6107619411) (lf 6107619411)) (lf 3178761)) (node (node (lf 1946378253) (lf 837753101091291160) (lf 1946378253) (lf 1946378253)) (node (lf 1531963) (lf 100064014762038) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 828750302432985110) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 6375596059) (lf 83570937561112) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705583) (lf 1035930175722487866) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424395685918) (lf 7674737329858134196246) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 95117487743109) (lf 83572212629528) (lf 95117487743109) (lf 95117487743109)) (node (lf 8412526040113556504708) (lf 954848890963263516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 981902374027870294) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 855785095410728998) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812127763) (lf 98965375549492) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 954857687458938924) (lf 3020251173) (lf 3020251173)) (node (lf 936861435992506508) (lf 7674512142180183867400) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792661942320) (lf 8781587032269226901566) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143619768329) (lf 8456503307) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387137825643986964) (lf 963869284357554228) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295793812) (lf 8560027917512914272268) (lf 14295793812) (lf 14295793812)) (lf 3162391))) (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (node (lf 53328528777241) (lf 774704904257503260) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819308705) (lf 954875278705459276) (lf 12819308705) (lf 12819308705)) (node (lf 6913040483) (lf 936849887898239002) (lf 6913040483) (lf 6913040483))) (node (node (lf 647185) (lf 85768349646855) (lf 647185) (lf 647185)) (node (lf 15637733541) (lf 85769423945756) (lf 15637733541) (lf 15637733541)) (node (lf 7047012361) (lf 117656200806486) (lf 7047012361) (lf 7047012361)) (node (lf 8121032807) (lf 828759099868315690) (lf 8121032807) (lf 8121032807))) (node (node (lf 83417800140907063963435012) (lf 102263910301754) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 1026915280557473836) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 7305631303900850290696) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 8560289163674697580624) (lf 2023543) (lf 2023543))) (node (node (lf 6789122479188201341064) (lf 8456699915) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015777091751) (lf 1035926877858742324) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108003719927611542) (lf 1071957875780075532) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 2886000675) (lf 8633886960198017777692) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 112158240014412) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 7305703374689027883040) (lf 1876069) (lf 1876069))) (node (node (lf 1302663) (lf 954857684640038923) (lf 1302663) (lf 1302663)) (node (lf 15637880969) (lf 7822230229749414133804) (lf 15637880969) (lf 15637880969)) (node (lf 99740291179273090748661770) (lf 119855224127578) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 999900284157935664) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117110136348821) (lf 112158239719435) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 819754095744565300) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 7674737322161552801800) (lf 62128917192781) (lf 62128917192781)) (lf 69826438225983)) (node (node (lf 102815008776339) (lf 7822230218754297856024) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361651826838) (lf 963870383869182006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696345) (lf 828753600833699860) (lf 696345) (lf 696345)) (lf 3178801))) (node (node (node (lf 684626317392527492) (lf 3506553) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611185315) (lf 8486340029205837201436) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 116556286394452) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 7305676355290286866468) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5436088337) (lf 819754091852234763) (lf 5436088337) (lf 5436088337)) (node (lf 102815948431523) (lf 8043618180232095678508) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058123378647646346) (lf 1035953267077333092) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110621361578709332299202606) (lf 936857586492899398) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 118207768879251) (lf 1026940568519524359) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 918833286473154612) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 7231790286609372577804) (lf 14698586323) (lf 14698586323)) (lf 3293449)) (node (node (lf 88521223397525) (lf 918817894384107544) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 8486421110491804434490) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 7305649325995941199894) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 10805829787) (lf 1035911484695953432) (lf 10805829787) (lf 10805829787)) (node (lf 11732412989545260630046) (lf 102263037886522) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610177982670) (lf 8560226081394077073430) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 95118293049477) (lf 83571944390680) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144912193109417990) (lf 963856090218020892) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035945575395639430) (lf 1053959967663194198) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143297191) (lf 936849888703545382) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 98965375615028) (lf 14161191059) (lf 14161191059)) (node (lf 11068262641749675245580) (lf 981879283209945132) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114362968211596) (lf 6124994647185017716744) (lf 114362968211596) (lf 114362968211596)) (node (lf 974899) (lf 8560199085085080240196) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 125353654616164) (lf 2214797333) (lf 2214797333)) (node (lf 101167217918100) (lf 8486484157588052852788) (lf 101167217918100) (lf 101167217918100)) (node (lf 5839052823) (lf 7305676342096147333132) (lf 5839052823) (lf 5839052823)) (lf 3293463))) (node (node (node (lf 2483134469) (lf 3539301) (lf 2483134469) (lf 2483134469)) (node (lf 10625756950164750401552) (lf 774704905331245084) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1564833) (lf 963882478497087564) (lf 1564833) (lf 1564833)) (node (lf 7181459523) (lf 8781505947684724785178) (lf 7181459523) (lf 7181459523))) (node (node (lf 385055) (lf 1026906483658555403) (lf 385055) (lf 385055)) (node (lf 12416508041) (lf 1026906484464451612) (lf 12416508041) (lf 12416508041)) (node (lf 860229) (lf 119854821277786) (lf 860229) (lf 860229)) (node (lf 8121098345) (lf 936849888971980842) (lf 8121098345) (lf 8121098345))) (node (node (lf 117108257235091) (lf 102262098051083) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 1035922480349102124) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 7305658325498614562824) (lf 13893198023) (lf 13893198023)) (lf 8121147447)) (node (node (lf 828750302635278472) (lf 6862891440528599253016) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135802102669463) (lf 98964100481076) (lf 135802102669463) (lf 135802102669463)) (node (lf 712789) (lf 8191246158425383026700) (lf 712789) (lf 712789)) (lf 3211559))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 15235063971) (lf 7527091322972686172188) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 8634040113371674230868) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 999900283084193824) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695903) (lf 94564442800135) (lf 1695903) (lf 1695903)) (node (lf 1044936279761125512) (lf 8486313016404165951532) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 120410416455883) (lf 125352379449440) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207784521898) (lf 7674737344151785357360) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7822230220957885309074) (lf 116557293027412) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695688749) (lf 7822257255745224917044) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027440332) (lf 8560226073697495678984) (lf 14027440332) (lf 14027440332)) (lf 1720444884026638398)) (node (node (lf 8043492070650799079562) (lf 810731503327019032) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101717107974297) (lf 100063611977782) (lf 101717107974297) (lf 101717107974297)) (node (lf 8120967193) (lf 909828289731313684) (lf 8120967193) (lf 8120967193)) (lf 3309873))) (node (node (node (lf 352267) (lf 3359103) (lf 352267) (lf 352267)) (node (lf 125905692565667) (lf 837755301054070812) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 1026937271729553492) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798918) (lf 855785095276511268) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456909) (lf 918833289358835764) (lf 11879456909) (lf 11879456909)) (node (lf 129204361715875) (lf 8633913990591875072044) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921869) (lf 125352782266468) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344877774) (lf 999910180299456586) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 100615985488019) (lf 119856096542810) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550840499) (lf 918833288486420532) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 8191020978444014092300) (lf 14430134467) (lf 14430134467)) (lf 3260685)) (node (node (lf 720662262378037388) (lf 8634031073187070640152) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155454618) (lf 954865382027067450) (lf 104466155454618) (lf 104466155454618)) (node (lf 122060489179290) (lf 7674593214670058078230) (lf 122060489179290) (lf 122060489179290)) (lf 3260743))))) (node (node (node (node (node (lf 155659) (lf 3195211) (lf 155659) (lf 155659)) (node (lf 1302559) (lf 963853891194765336) (lf 1302559) (lf 1302559)) (node (lf 483373) (lf 954865384040333370) (lf 483373) (lf 483373)) (node (lf 69825498701915) (lf 891813891356016662) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1663115) (lf 3506559) (lf 1663115) (lf 1663115)) (node (lf 12148056197) (lf 918820093407363100) (lf 12148056197) (lf 12148056197)) (node (lf 1026932878448541828) (lf 1053958868554301524) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726957799) (lf 7305766427282834440228) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11879587985) (lf 98962489376775) (lf 11879587985) (lf 11879587985)) (node (lf 8633913991695816810634) (lf 918828889500385324) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495237412451287052) (lf 128650914431082) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1076488969238724782) (lf 1071971072872398928) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7895918115861830975622) (lf 7516979207) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388627) (lf 954862084565925940) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 7674521151578461880332) (lf 5704818709) (lf 5704818709)) (lf 3244303))) (node (node (node (lf 1597579) (lf 3211615) (lf 1597579) (lf 1597579)) (node (lf 12819095707) (lf 83571340410904) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 1053944575440011322) (lf 12819325087) (lf 12819325087)) (node (lf 1004422578034032798) (lf 828753601236353050) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 7526974222789667537028) (lf 774704907143184412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282355879) (lf 8634058096983858167836) (lf 12282355879) (lf 12282355879)) (node (lf 7047012421) (lf 1026938370301657174) (lf 7047012421) (lf 7047012421)) (node (lf 9076870067985174806694) (lf 7305793449980110340134) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 100063611633675) (lf 14161240211) (lf 14161240211)) (node (lf 792728653582860428) (lf 1026915279752134700) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 7305586267904576503816) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 8560199086184591867974) (lf 2023651) (lf 2023651))) (node (node (lf 101715094462613) (lf 128650377510923) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638307581975) (lf 1035926877187604532) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 855785093665898508) (lf 135804653068487) (lf 135804653068487)) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3391851) (lf 9463472261) (lf 9463472261)) (node (lf 10805813393) (lf 7527082315773431414812) (lf 10805813393) (lf 10805813393)) (node (lf 104465954111648) (lf 1035940071327137868) (lf 104465954111648) (lf 104465954111648)) (node (lf 15369789603) (lf 8781587012478017601562) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187975) (lf 85771236081692) (lf 1187975) (lf 1187975)) (node (lf 15637815461) (lf 1053928083168247836) (lf 15637815461) (lf 15637815461)) (node (lf 7047094281) (lf 1026940569861783642) (lf 7047094281) (lf 7047094281)) (node (lf 1630363545429098570) (lf 7453376411968333201450) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 99516339658901) (lf 102263910547514) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 94566053969964) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 936849886690279432) (lf 16040845519) (lf 16040845519)) (lf 7986798647)) (node (node (lf 85232590831888008332066826) (lf 702645113209454616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 8633913996089433210934) (lf 135802505322663) (lf 135802505322663)) (node (lf 991319) (lf 7674521155976508391444) (lf 991319) (lf 991319)) (lf 3162411))) (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (node (lf 15235113123) (lf 819740902544556060) (lf 15235113123) (lf 15235113123)) (node (lf 5167947843) (lf 8412697198885266473044) (lf 5167947843) (lf 5167947843)) (node (lf 127558718603460) (lf 7674728328156437577760) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 2214731789) (lf 1053936877918584843) (lf 2214731789) (lf 2214731789)) (node (lf 58827831877675) (lf 6863008545114027376684) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416439491) (lf 128650377511008) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826572574823) (lf 1044939579503476798) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 47832447000599) (lf 116556286296075) (lf 47832447000599) (lf 47832447000599)) (node (lf 1369155862660497424) (lf 8486340042399976734772) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14027423888) (lf 5903624713299868942348) (lf 14027423888) (lf 14027423888)) (lf 3318163)) (node (node (lf 18143888236565) (lf 7822257240352062128152) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622745) (lf 1053942376416755766) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224275530) (lf 7674737328758622568468) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408183)))) (node (node (node (node (lf 548899) (lf 3440973) (lf 548899) (lf 548899)) (node (lf 6375612447) (lf 1035911484024815640) (lf 6375612447) (lf 6375612447)) (node (lf 368669) (lf 981886980865081402) (lf 368669) (lf 368669)) (node (lf 69825364451415) (lf 1044936278686892054) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81000833945388945089052676) (lf 774702708119928856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125906229502117) (lf 954848889352650780) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912925767) (lf 116556689178708) (lf 6912925767) (lf 6912925767)) (node (lf 135805324288167) (lf 828755801064947750) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1204243) (lf 1026919677798285323) (lf 1204243) (lf 1204243)) (node (lf 26941055131685) (lf 954857685445673004) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 828739306377019400) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 7453376422963449479230) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143619768341) (lf 9060679776) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 963869282746941492) (lf 1482805) (lf 1482805)) (node (lf 14295908500) (lf 8781343810401557757964) (lf 14295908500) (lf 14295908500)) (lf 3178773))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14966841503) (lf 7527046286976412385308) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309471) (lf 954875277631717452) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510223393) (lf 7305703371390492999706) (lf 6510223393) (lf 6510223393))) (node (node (lf 139275) (lf 918820090991050763) (lf 139275) (lf 139275)) (node (lf 11879637157) (lf 1026906483659112476) (lf 11879637157) (lf 11879637157)) (node (lf 5436399625) (lf 1035945570495938646) (lf 5436399625) (lf 5436399625)) (node (lf 7047274597) (lf 8560181054193896308774) (lf 7047274597) (lf 7047274597))) (node (node (lf 46731190542357) (lf 963872580610506763) (lf 46731190542357) (lf 46731190542357)) (node (lf 96768634421388) (lf 94566053838892) (lf 96768634421388) (lf 96768634421388)) (node (lf 6375989319) (lf 828747002958528520) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 8781695123058330501190) (lf 1859763) (lf 1859763))) (node (node (lf 88520954912905) (lf 8053981195) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091763) (lf 98964503003188) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568553951430) (lf 936849886958714892) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3211553))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 2617548835) (lf 810733701276532764) (lf 2617548835) (lf 2617548835)) (node (lf 97322144410151951708749891) (lf 8634112166567665778764) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772442819) (lf 7305658338692754096160) (lf 15772442819) (lf 15772442819))) (node (node (lf 1302667) (lf 810742500255236140) (lf 1302667) (lf 1302667)) (node (lf 12416589961) (lf 6715425585324827770924) (lf 12416589961) (lf 12416589961)) (node (lf 58829979623499) (lf 1053962167626055770) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 855785096081817648) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136316053) (lf 1053954472319729740) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 7527091336166825705524) (lf 11745452199) (lf 11745452199)) (node (lf 7583965263) (lf 7674728314962298044424) (lf 7583965263) (lf 7583965263)) (lf 16577650871)) (node (node (lf 102814874558611) (lf 774702705234247704) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925158) (lf 918834387595395126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967253) (lf 7305631310497920057364) (lf 8120967253) (lf 8120967253)) (lf 3309867))) (node (node (node (lf 9731907717) (lf 3424633) (lf 9731907717) (lf 9731907717)) (node (lf 10773132750418740527108) (lf 8043618171436002656284) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6778626117) (lf 1035944469373648980) (lf 6778626117) (lf 6778626117)) (node (lf 127558718357668) (lf 828753601907441700) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 3288473609) (lf 94566053412875) (lf 3288473609) (lf 3288473609)) (node (lf 90068884532267569981440010) (lf 819749698637578284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 8456700000) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833839) (lf 936856486981271620) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 84023517546408279848181766) (lf 1053959967663112203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879686289) (lf 837768495193604148) (lf 11879686289) (lf 11879686289)) (node (lf 5839151171) (lf 6493920523659648335884) (lf 5839151171) (lf 5839151171)) (lf 3211529)) (node (node (lf 18143888187405) (lf 837753101628162072) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341787) (lf 100064014827574) (lf 4228341787) (lf 4228341787)) (node (lf 12765570287405265141786) (lf 7305631311597431685142) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 4228112407) (lf 83571340214296) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705567) (lf 1053944574500405306) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658223678075989245982) (lf 8560181045397803286550) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 95118293082253) (lf 1026904287253135384) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368103) (lf 954848891365916700) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 981902374564741206) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 882806693175001126) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10134659219) (lf 98964099989511) (lf 10134659219) (lf 10134659219)) (node (lf 24741897609229) (lf 963864884700430380) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 8559955857719852957704) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792259289136) (lf 7674737355146901635140) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2214797335) (lf 9329164384) (lf 2214797335) (lf 2214797335)) (node (lf 99517816152213) (lf 963869284760207412) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 828753600296828940) (lf 1761367) (lf 1761367)) (lf 3211543))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (node (lf 10625473221738958618640) (lf 8412490002516081475612) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1564857) (lf 954875279242330188) (lf 1564857) (lf 1564857)) (node (lf 7181475939) (lf 999900282681540634) (lf 7181475939) (lf 7181475939))) (node (node (lf 253963) (lf 85770967449628) (lf 253963) (lf 253963)) (node (lf 12416589991) (lf 85769960816668) (lf 12416589991) (lf 12416589991)) (node (lf 663621) (lf 117656200872022) (lf 663621) (lf 663621)) (node (lf 66528037642341) (lf 7305703380186586021930) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83418980732527781374738436) (lf 1026922976333217803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 1026915281094344748) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 8560009900915381501960) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 8781650092559614853200) (lf 8523817079) (lf 8523817079))) (node (node (lf 720660063086346376) (lf 9329164408) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015777091735) (lf 1035926878395613236) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553853078) (lf 7305766414088694906892) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 11208532131) (lf 810733702350274588) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 112158642733132) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339076) (lf 7674638256163890004000) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1433735) (lf 954857688331354156) (lf 1433735) (lf 1433735)) (node (lf 828759099600830600) (lf 8043591158634331406380) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385855918090) (lf 1035953265466703968) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857656139978) (lf 1044936280431722544) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 117110136283269) (lf 112159515148364) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040452263) (lf 819754096281436212) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395921) (lf 8191246156226359771144) (lf 53331750395921) (lf 53331750395921)) (lf 1720444884563640414)) (node (node (lf 120409073901723) (lf 7896017195049270280216) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653868811560468630) (lf 8412697182392592056374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120868889) (lf 7674593213570546450452) (lf 8120868889) (lf 8120868889)) (lf 3211569))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 12148056227) (lf 8633913981795782049820) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311491) (lf 116556689047636) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 8560054952304818077732) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436219409) (lf 837768490630152203) (lf 5436219409) (lf 5436219409)) (node (lf 129204227498147) (lf 837764095133827116) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 1053967665184194660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361574202983892762670) (lf 1044943977549987910) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 100615985504407) (lf 1026940571136852058) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421747) (lf 8486421107193269551156) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 7305577262904345001996) (lf 14295916739) (lf 14295916739)) (lf 3178765)) (node (node (lf 88521223397517) (lf 918817894920978456) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 8633995063081749282874) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 7674584207470803320854) (lf 120410684874907) (lf 120410684874907)) (lf 3457347)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 10805829783) (lf 1035911485232824344) (lf 10805829783) (lf 10805829783)) (node (lf 11732696719070832476190) (lf 1026922977138868282) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1004422578034032798) (lf 8781587010278994346006) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 112710479093893) (lf 83570936971275) (lf 112710479093893) (lf 112710479093893)) (node (lf 88859811120685952352403462) (lf 963856090620674076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442438) (lf 117655261151318) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805189808295) (lf 999900283486847014) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403111059) (lf 98964502642699) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292645) (lf 8412697176895033917484) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 6493929528659879837704) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 8191291225207982391364) (lf 811091) (lf 811091))) (node (node (lf 1677893641) (lf 125353654681700) (lf 1677893641) (lf 1677893641)) (node (lf 99517749035156) (lf 8634058110177997701172) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232641372183) (lf 8560054939110678544396) (lf 52232641372183) (lf 52232641372183)) (lf 3326231))) (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (node (lf 10805829789) (lf 774704905868115996) (lf 10805829789) (lf 10805829789)) (node (lf 12416589985) (lf 8412697194487219961932) (lf 12416589985) (lf 12416589985)) (node (lf 7181459491) (lf 7305793443383040573466) (lf 7181459491) (lf 7181459491))) (node (node (lf 647199) (lf 1053928081825431563) (lf 647199) (lf 647199)) (node (lf 15637880999) (lf 1026906485001322524) (lf 15637880999) (lf 15637880999)) (node (lf 565257) (lf 119855223930970) (lf 565257) (lf 565257)) (node (lf 15638257893) (lf 999900283755282474) (lf 15638257893) (lf 15638257893))) (node (node (lf 99516339626131) (lf 102263910432826) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 1035922480751755308) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 7305676339897124077576) (lf 14966972619) (lf 14966972619)) (lf 8523800679)) (node (node (lf 828750302635262088) (lf 702645111196188696) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015642841255) (lf 98964503134260) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120885333) (lf 8560181039900245147660) (lf 8120885333) (lf 8120885333)) (lf 3227943))) (node (node (node (lf 188423) (lf 3506545) (lf 188423) (lf 188423)) (node (lf 11476983971) (lf 8043600157037493141532) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 963886876006727764) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727093284) (lf 1044936279357980704) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1695919) (lf 94567060471852) (lf 1695919) (lf 1695919)) (node (lf 1044936280432230536) (lf 8633886968994110799916) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 129206509478091) (lf 125352782102624) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071985919098699946) (lf 8560181059691454447664) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7822230218758660702340) (lf 116554675683339) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695672337) (lf 7896044232040197341236) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912791199888) (lf 8781587002582412951560) (lf 114912791199888) (lf 114912791199888)) (lf 3162371)) (node (node (lf 8043618172539944263818) (lf 810731503863889944) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515703) (lf 100064014630966) (lf 1515703) (lf 1515703)) (node (lf 991257) (lf 936849887495585812) (lf 991257) (lf 991257)) (lf 3391797))) (node (node (node (lf 614411) (lf 3383707) (lf 614411) (lf 614411)) (node (lf 125906229436579) (lf 7896125283639350624284) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 8634112170965712289876) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 936849888569327652) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14026940557) (lf 954862082686615559) (lf 14026940557) (lf 14026940557)) (node (lf 129205167055019) (lf 837764096207568940) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 1053968764695822438) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877742) (lf 1044946176573243466) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532435) (lf 125351037239307) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 7896161325630509187124) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 8559955859918876213260) (lf 14430134419) (lf 14430134419)) (lf 3293453)) (node (node (lf 87971467575444) (lf 954846691403137048) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155389082) (lf 8486457139288823463994) (lf 104466155389082) (lf 104466155389082)) (node (lf 120410617757850) (lf 828755799991205910) (lf 120410617757850) (lf 120410617757850)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p34097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4242b250038f321fb23d3c1c90f4e0bba3f8c6230c4a1f362bd85fe8f4f1f343d347c390561fc23d4c7a90f8520263f988088f4321dc3d04ff39fe60b9c80150af80f203a418d803d011942b60418229213542ae0158017091142a610f80e0a14f01347b1429b80c20a6a852c10100eb019403a40c381ee149406150a38d66159a3c4c7890185428603083a7203d427e085909d8a6e038284dc10b213314e4070509786d6038284ac07d208d424e0348691093d4186830823aa0f7113483d501fa03e030a848c33b1fe5423e085908c8ff31fe4403c879100d4236042834701c113ce04384f28c2f1d5430b5021818640840b5508b878a10c227bc08709ed4226034834901c14216109807b2109421e1d39006a10b0454841c3a7208d42060198090a0ff1dc43e5478d8f1a030a210c755084141f602e819502d541ee36284d8a0c7065483147838f06030a7fbcff70535218e43d88630e4941e602e803700d941de0ca80ed066a401a83ac05d2031401e02e902b10561f0c14c800d000a401a815c05d0eea1e74815501fa03e0a723f7c84f0fdd41ce061900ba01608ea838c7990f491f3e41587cea0230214808506d842601ec836506f84b20caa400c7f3100141b620e81c50fe21ea641587a88f0b1e14061506ba09608da834c7710ef5419e2b686050bd141963028cde85d701f417547e990f61fa2831c05d01da082c11b816920c31e643d847cd909e1f3282fc7cf10561dfa81ec08101fa0c9481e49db848a07fa3b4c769102d27064e089db170a04bc52a49c1938204b40988a90938327f409989c0a0bb1cdc3a94f999102207e43d881e90df21c4437478b8f16030a40cc87b10311f1e3e38f9906c1416e3a086090eb541661138430a0af1ab47aa501d81f6407243ec87f10fa3f6282ac53b01c1414e2a38622a06f03e481b4fed8192033c7f6505180ce08ac1db8184a09f21dc3e3504d84aa19ec14f47bf90d21efa825c7b10ee321a43b8504180c24102824c195046d411e02f80c3204205c2822c0dd0861410e3e487d706c5410601a806c8ef321e43bc503f9e8e20ca7ffc7251ffe20ca81ec051014940ee43c87c8a03f407c3df502f80c240ba81cc20903d2030c047878310ee1dda81bc081008e029281ac0470092080a59fcb3f20671b9459d476981861da43c647878f0e030a3fdc8690ff540c63e1882b0ffd40be12a829aa05b11342cf84909f2301247c8502b80da000c0b4436586ca030a814c08d06c21de43ebc8790fad409e04390258a6a0382811d02101851f763ee80c28f3321a43cc50218f32407e43487868fbb1e247c6816886cb1e2c1b287678ece1f7280ec08103f63fb23cac8770f29406e02f803701da065480cc06d1fdf030c7f7876ca02f213c3d350039f360d823ddd0030f7540561088168a02721dc3dd47a390f21e8a808c2590615403e06187a310f21e12806c7ad0471402e7f787ac83bf020c0ef5009822e06123cdc79b109e1f02803c16900da40163ca900390ee1db2800c7af0f2321e43c84fff90fe21827fac0851fe93ff602381a900e93e060438f809ff71d9c3e14ff99102211e43d88469fef1f0c06187670f153fd61a8830683c7020c0f14ff384aa0a620f1c11f03c53fc61b080c30faa3fbe43b87829fdb013c0524feb8192216e06584308ed71dac42d4fe981f201d27f3c54b0a253f961448fa09fc7020c0f14fe18b6616d42a186209e931cdc7a4426184c2098c3994fdf80e606f27eec17b07a53f6e04c851c9fb31cdc3ad4fd790da1f7e43d87de9fab0dec1ce4fd384ba00ba7e8c7430eb53f3e0aa858e8fcb21fc3f24fcd84863f2e0a481fe9f9315b42f44fc78ae63f160a4858e90cb2194392481b90e2206a7e1c1271f830494399481d90fe20727dfc725104221c44324fbd87fa0ffc1c483049f7700a401586529f73099c1a983049f6f091c04c82009f6b0d441814fb3869e0c127d8c47b0a253ebe27285128acf1d5c388887d10fe21522aec55d019a159a7d6c017005612127d5c25b04b210027d4c3fd0802021412c835106093e9e2d485a102513e961cb811b02b13dbe22c8f6e9f47021c29e845909ed3e861f2839a9f3f3e546ae84b11aa93e761b18f9b8f763e6643b87d48fd721dc3f54f97819a03741254f95898612ac6ac4f9380d6126c3a584989f23019408081af00e93e3e3fe8f8d909e1e6a7c5c49b1f131a0c34687329f0f0df41cd4f8581a60364017425d84b6097439945b18e9616c4035853d09353e0e035853d09313e0629f84f69eff151c0704f7d8e4e1cb42d94f7b8446187a7bcc5210ab518c630386309eef040410f81a904953dd608b815a9ee714e42b24f71869a1c127b7c0870a7a13ba2dbc5b70e5216c27b6c5390aca03243114f6b8b6616c43a58f689ec3021c2298f609ed314dc310c06b08a2126a30ec62101ba18727b3c5370ac93d9611185390c453d8e032810500e93d86285853509dd3d7e29b84989ebb15f42bf873107363d6e149827f005d3d6612f83029eaf133c3654f558ea619647a9c86d106b21ec41a4f518e621ca4112822707a13d3e02b82049e9b133c2f64f4b8d3a3cfa7a4c7530eb221ac7a3c87f10f93d1609381dc9e873d0c63985bf193d3d0e2e185cf18bd3d062bb8579005d3cfe12f834f05593cf6302856d0bcd3cee2a985591899) (ReplayFast.packedGroup 6 0x268a8d3c6e50eb146962c6872d0ccd468e2ba858ca343116424d519f8cae122e40688488907120c00d848aa33b14342ae519b80a6143c2298484a3331cbc33651978aea163a8cac37d0801464e30785eea32315d42c9518f86fa0e7a8c6c47b0b25462e3a785b8a3131d3c1e8480b90161b2a8c3c5730b21461614483a0a30715cc2c7518188f619b28bfc74f02f60f424c0c5d9130145f617c84008d971b94365517b8c861b5a8bcc4e50bf1202e41f880aa2ef074c2fd51758c8e00ba8b9c6070bd545c62328656a2df054c2c9516d8c8e1914017516b8aea17e28b4c07f00fa1b2a8b3c155073d459617c86d8a2c7190c334516185f20fea8afc811104545761be83faa2b701fc03c9152a2b30f947c3515780fe01f41f9515590de21228a9c5550a090fce31b86cc86f30de420983f2a2a315ac2f6505986a20fdc82c514f80c21ffc3fd8ffb0f0e002414d514d88a212628a5c053014d3e3e11181092131219602f859f10ca3e3c0b8514983de02328a3c3370839451632486d6a2870cdc8a0c78b0f86107289fc047014d44f630c913b8af617e289cc225023e076a89bc0cd0196436c3248702a1fb023487e8238a26b0894899c1a7030944c6106906aa25f085c1d38168a1ab0cec12a90d4a25b046410e81f503b543be22885a921dd44ae0ed81df024e17e2894c30f04a2410a893c0a3040142ee32890baa24b1a4c34c8732a24719c424f51218ca61cca22dc45d08b61cca88fc537093544762b9858ca23720dc41085e68f77093c83c87bb053144661bd839aa22f150c2505115834e0562889c22d030940363ca900ca223190c33350a980ce42a20e2c3f1067a1e8482781c5001a0bba0e2c3f104260712887c42701c144361a5822f2135442e1178f7ea213040c03a510782b6058c08d839aa20b1c1438191038c921b72861c22b00ce430a880c671093543fe11c808f21fb1de43d750fba052122287cc54721b543de1e483c10e651c9619a86750e161bca227c44f0e493dfe1ac8f7ea1eb190c36e50f38f261dea878c79b0539412e8258238a1df150c24c502d8f261e64816503981e607bc01d9038a1db14040475039862640e2875c62f047100460b58f8d002143a629b855ea1cf03ec2b250e58bfe189a871c451090943860168486a1ab41043b6904f21a93e7619a86750e163e7414d50df8b3e05c286ec7832019436e1ac8704a1b304fc13b802ea1af161c09b50d586220bb2869c4510941434618680a8a19f151431050cd809601d2865c22b213f045c0c2508586b2151407050438666410c1765081805204841ce8294a0fb1994244507b8ee201b283bc66520bf1144244504da0fe01b281cc08d20be0bb23e3c07d061e09443e3502d826e16f40b5502988ae1154399501580da401480a501f81d200f418d8ff6a03704242af43d5832a40521e6c3cd0e560f52061c0f701853fce0308ff28f8f0ccc3e34ff780f240a27cfc0611fed3e56030901e9f17039c81c487f80d63e2a43dc04900e921e6105901a8b6316c42d94877866e0d9a438c07f20f5185e299861690d30d04842486780c64132432c52b205921863548f9e90bb01ac84f4853841641f2428c20b20ed213e03c9080909713147ca406d80ba01b20e2c07b03890a660308298812301e4048409380f2024a176c07d05d9071e03d81c6839301ec0e4408d80f2023226ac07f09a912460318490853f018414f429d80c20a720b8c05f02e105ae02f816a82db017c0b6416f80be05ba0b4c05f02d1134e03f84d289af01fc26b408f80f2023a420c5550a050bbe03e82ee89b301fc26c483790e22192418c871108120364388836900b21ec40647d390f61f4a3b1c8690ec51ede43487b68f2721a43c9478390ee1e0a3afc8770ebd1fd643b88048fc71fd43f1482f906220ba412c8311049204e4188812889f2174227484590ba212a421c85d1085204642e881090072174401483990ba20e23b2c87f0ec920fe43f8844905b21fc41f47f38fe6214a415c7f31059205e3f98816905320ac42847b990561ee23fbc84f10511ece42787b28ec321e43b047b590f21ed2392c8670e491d964308724889f1fdc22740118eca00423b1c76300211d863b080108ebf1d7c008506b81da017483550c987e2084c19e841ca12301848485015822a017c80a50bd841242f2849c53721253ee60428fb89f6702147d94fb5810a3ed27d2c0551f493d7e0358f5ea18f04147b350c582123dca277c08709dd02b604080ac815302040544f4b80d23d2a278c08709e113d604384f4855b01a4156430b810a0c2a181c08506050c160428304860f02141834f59810a3d62184c0850611126e035849a830b019c0c2418980ce06220c5c0670315029e04080a6814b020405240ab810202aa0c3c067030d3d160418f4483bb020c0ee41db8106076a0f0c08303c11276035849c893f01ac24f449980d612627c1c4591f053cfe0348f3ea1870d6482a47c78f8e0bb27fec0fb00ce3ff2860c1a1047142fe033821f03560612835d06b00d9402610f80670346402285ec07b0226079c0e250bb8c9e00ba85cc5110ac141060779040a16f019c10f81a903091f5e19b80f306c11f263eb87c89fd3011c0328fe8a017199424340c3818618b480550b5803a00ac24d47a780f61e9a859c2230495128603584a0a163)) (q (ReplayFast.packedGroup 6 0x1946899291098a379a68ac54f1311248668a88c3252212bc03480671b8e377c6eb83eb112606546e8843507be37941d38920a5871afc2444d1580ca4a442558d1491870364063806503624b0c46185651a29129e2538d4ea59b190433452cb8e5a1c9c2da52c98bea188a7c5c07b1f154b1e40387bca58b0d0484352c3a586230e2ec85cd0bb6259444e814f0292246420688c2a58706c406c80c700d612cc2b28de6a58300cc80c52bf89663bda95ec4a91ddd41f6010801320f906c60358065095606c42628d44a577477404750f38bf20772711c1ef21e536366c68e2303d6364a6c6c1ef03ce36320d8c4c50361373e03580671bde06446e752b98ae6463295bc7370ead4ad63198656a567139436b41b1895601ac03285d90b9a176c31785c112e2259444e8d350362460a958c0a30a394abe127928ea55b1134269520d84224832879c08f21e604da955d2a71a894aa6035806700ca34ac2568d26a54f12bc25d8eeaa54b01ac03480650956131469e52a381b2035403580670c4a188c2bd85b49b9b065c6904dc59b9a06540cd8dc49b9b37340c88deca5430a7c3cd8170a53f06540cd8dc6a53b133c282529b9b8e065468a5299832a396294bd19907354a56035806925271904352529181b2031c2b25147841a451a947c3351f3d4a36092811b03fd4a2e1c183fca513093c943c34305354a1600d8021004e00b42c8cf410b214a0e7c2849aa503151424d508b86aa422a93fc0cd01961c1a93ec50f24f7114c27745f38be63f8a93cc5e30391108610d8345084149de108811502e149d602f82190f1549ce2be84610e6549c606380c508a6015c01741a38346061a937c33b053d49b602b8486a4d707e40b15269842e05c2933c4dd227949964228822a4c7019c0c3802301c1498643688350cad497e2b9925d8e9e1cca92dc7210729496623892578c6e195a7ebc3dd1fa91f8623786bb0cad1c7635b871d1072196438c87210ea63f5c1ca471d8fc221cc1ca871d0ea5495611091daa4a3181c928871f0e36494e3638ff90ead494630391bd2489493e10081ff009e02a2926c4e50a3520ee409883aa4971d3c2d7524989be14628cfc6e50c6e467c36352478702050c1cf52458c0e179a921c637106620fc36352418dc618ec363523f81460caa91ec087010a440a91dc35b0e2548e67478e9b0d8a3a8a91bc80d10b148d691781c2a4670db419552318fbe0e5290dc12b0729372e49181c2851f0204042828f0659248e0408085124524ce140832691f30a041d041c391f2070c4994943810e020428c41c38386486a46dc31b1b35235e2a98710919f021c04185fc8387101c0e148a79e8e1d6211ac6e10eb1070e0e1823511ad223e6e68dcb03d235c211ac5cf11c5070e47c8943130a236c46788a70386229c44780cf018a020c471824b046a3882467c0810106080c0aa88ce928702040418409114e052410148f991f2250c91783e5119f1014467522f86da48b604080850655250e4a189350bba0fac44848f9880e0f9420588f8a457104c7a452298c6e1962911c72f073d265e26785e6930b021c04189849287265c4a1521b880e23c271ec4cf0d99265e1f2921a930b15d42ff493b8102021419648b39276488c45989848d031a0439949858812231a491c281065922ce45980cf244624ec0688431130a176449149858bb22612459c023019e062c912893b24461024459498d8aca14624c2c8bb01a6034404380850106070c4c69105132e1b6c20989850dca38f2913c6070bd1489604380830f99488e040808324424024101521b880a247249dc93b115a486c80492218102487e0418200a43724ec45689478102020c101493ba43624ce06980d1019e021c0428083127e251c3f89105126a17f436d89331276181c3728f0aa43b20dc441521ba436103447c521b8046033c1f48184a43340140b4521780a602a27f0c17b0ae63f842c6521584ca099c39952138e66099c200521180fa0ccc3c547f98a52113424887f909b11d7e030824f0ebd483e296844d0cf61242906c1152041482e4d184f6a41301fc29587828c530d0410d878687cf0f9c0a583a08c2b18a430a5207844e0fdc0ed52058e7e1d62901c10704420382900c22301c147fe2a2849ea3fb0d1c18f91fb84b20c0a43ec87d10d547e62b585e8a3ef1adc32f8f539ea61d4a8fac57d0b4e117439951f38af645da7e7c5731f9d197631b865ca3e3455436451ef8e2647b63b58872a3d706646b151e99f3217a28f3c10901f635ea894c6c52251479601984fd011d478e02a815ea3c31a7415651df8d8a13528eed07b0ef5435e02190d6a3b702141a880e0a3b31b647d151d7822204546b2502180be408283fd07f05d5475618991d384aa0baa8e8c059005d473e325874d0e65473606680cb0e05472e1b8809b06551f2619983610f920baa8e4c33304a20c3c17651c7844a047c0c551c58a86127a8d0c53d2341408e105902302dd470e1fb8fb4a3831b248dfc41105c60fea8dec825110e208c42286e50d8e1c643ab46f188460e0c1fd46118c221bc43ab51bb814608128dcc5471ee146de5b7840b160546d62058af6a36718d432c51b18cfe20b441951af85020e6a8d4c147235146b6394858ea357053c8d4c3e70739268e2bd85fa82c704640ed415d82c6005c0ae49819302) (q (ReplayFast.packedGroup 6 0x7c047809103d64b84186831308da38948e18e748ebf01ac02d8dbd1b720864904463d81de00d40358067098a067c2648e1500da385c3b787790ade361496d84f901220c6c1658df48adf036487344d186360232236c06b00ce37d47438111225d113e2a7806b2522113a233c4670976130479544679e2e131c78d444f898a12fc78b43a59a261444952423d8a9e22dc035823d1cb20e9472a8467089e11b403580d9018e131c2af8e6a889f01ac227846d85a239b2233c06b00ce37bc08880691c9e04ac6e7803500b600840098d9300f2039423684d10ef6023c27c82c31c9241e4127876f0ec21e4423381371cca161424244d180d6364c072812b1b9e349a236c06b1b2603940338def00d2393c0958dcf006a07946c6846d1cc6085c962446d803a03540ed83ed00d6481c729846d062e0b0c724446d80d201ac72782550676039482682ea874b22dc0358067047a37bc08880691c9e3964095854f1b9e035400e9041066a1db48278795225e398c1d281e508da364c6c6920703b6394c1f691d488db22dc2a7823d00d639641d281e50256373c0348e4f20821dd43b3833501de031c0098469814a0c341b0444f898e130473585111cc90e9603580671bde04440958dcf00d2393c820876d0f2a44bc731876f0f6a1e443bc80ef006a04dc2c283a51cd6113c73284c108da11a4736808f1b260b2c724875f00fe222c2868e68889f01ac0108013090a13e4288808f1b250e96034806b1c9e03bc06380210026007c2a584bb098e230c736907d090a122472484f90caa093c04782711b260c3418780a51ca6470c0ff423d916e153c035806900ce03b40cd9291074a113c268820b1bf6385470181b120821dcc3d9823c89a3153c45b819b00d601a403384d11d5a385476e811120821db43ca92d310a513462a788b7033603b401a81b12095113e1d2854f01da22dc01a806b00ce113c0d884d11a6a381a268c44f0362153c26383a5116e03b401a8d3500d6019c1688e16889f4a440358e671de90e96948854f116e066c07680d5018e01ac0348067003a004c0f281ef03ce0e947568e151b76390c10580a503b60c341f6844f207a0c847448ec920f2093c19d907e889f007406a81db07da019c0358e1500d23ab476e8deb2082421c3b68f11209e481c8e98ec8874b22dc0f781e50a9e066c076806b018e01a403380130976131c69f83a51c0e37ec6c28e17014a0c341688e031bd641041d4c7750ece0d821d2c01d03ca035445b854f0976131c69f81db03de01ac063806900260e9474c8d991d4e3abc05380a505a2143c7498eab00fe14841d492f507ee39c4752833710f10ea616882cb06510e9610588b70222079400e854f0976131c69f81ef033603b401a806b00b634546d58dbf05a2368c6f5904110a2421c3b6876f07520e946db8795240e214c6ce807d21aa4bcc3c1856f09a218f42274d1581aa00740ee854f116e031c00980a7014a345481e83211a62131c25d806b1c5238c428782d11a823a2c765807f1a7938c626384bb00d60b4478d4e2980d614942908d410a1e17d478c4d4180d60b447934d159a2a37ac0638013014e035400e81dd097601ac28785f51e3218b4292888d1a8134566f580d5003a082c0ed819b01da01ac7148d410a9a3452714c07d00fe3b1c1fb90871e1d37ae035801d066a0d0419d8edb240e3ada6a0c20b033603b401a805b203134fe0f381e5033603b403580c700d2019c02d80131b1a38a47188deb1c7e3914053820b0a1e3904168807f0a4238bc82083351fdd34f619d88789a6b082c9724d31a522153c45b819b025601ac03380651dea06d40d888929a4f00d483d4d11a0d241022a7c06500d6019c69388b71a8a4b4c2218d35041604440c7816b0f321ec49488d5501ea06c411c81e503de344407a806500d6019c693820b0222063c0b5879d0ece3e340348d3d018e016c00980a5061a34c469f92f7064215642a78d41111a0cd43c44d3181ea019403580671a4e082c088818f02d61e643d88797207601a469e80d5003a01f419d825520420bac2a683ed0472076c0f38d30a5ef031c00980a5061a01a403580651a7a0c846a0833501e60d8a978c1ef25e14bd6063801306460292979c07d04aa1d82978c0e7011d25964ae85d912c94bbe0f790fe9c4700ec0738e22a5db11ec33392eb8e5a164a974c677066a03cc8a784910016003c9474d2580ce019469284a31a51129e25684a6a3db47b438852e7874e2142972c1952097412c03652e38eda01b2970c31b01214b7e3208666a5bb0e8c7ca52db81b2031c2b047698ed2156a96cc24f05314b5e373867c9dd71cc439585b892e325c46a284bf1dd525c625984a51a8525ae4b885d912d54b5607783350f0640843b6800300d94b4e2e085c7131d4b468f6905c9bcf01ac6f392cf8966131477a52a5897e132478d4e6786b601ac03282d110964a947338d54a54b12c42598d5ca3bb09547cf502f867640ba7f0c74f1fc1213e077806b00d239c46cc8037063647744274e6780d6344c16884c51db921f643e905c9bcf01ac0328de59a8a12ac6a3492186360d92484c7bf0535230e73284af1ccd22de46188b7131e174c4ae48b79186263c49085df112605240a788b7081a24226ebc06b00d24a947564dc7898a3a22689c4c509923caa490c92100d6) (ReplayFast.packedGroup 6 0xfc70e4d859b0a16da8eac5350ac941f606580cd20f9474e06684f6a3631d2c353519386da0b6416d83eb00e946160438f410b1a163c229916f828200ba8aac60f0bcd452627b85350a3944fe2ec85df1419324e3048c92a26b11f48b7513387be0f32897c849101a495a87ec5d90b8e3272876c02900560c2c06f84f6a1cf00ac00d815ea1b300a47f150d586ee0e52868c0a31ccd036601080d8a18309ac764508b8afa00ba811cbbd20462eb2843c1cb0401036606c84f6a1031024526507f88c2114c333507d861600b427b507b8d623ee4749ce93110541c61e89069844a047c0ee504d8d6e1c4a743c6b71d0d412e2068a92a0831aa435050398a821c0a811cba11c0a2f02805c41103820ff27fbc8471fdf215c3884fd78ab21c42733c36d1ccd3ee639f86e70ead2b1e2068ac69f673ecc6434de39bc61c346ef4fb38dce31fa548c40d15213dfe37286ed1901271e0998131138d3d6637286ed17693c6e2b592449e2300bc1c588618afe1cca425c86110953c3e2de8ca09dbb181c43e4edb80b21222642c6e3190919f6247867c9c8709643364b699c862da2764c36d065d3b1e35f86689d6f016428e4ead8d961b94755c845110a1d62753c47f1d4b0a443364e9390de4172745c6e724093a2610e80e09d0f21b482e4e79881a2a3a73ac05f204539c6142866c8917122c32c4e6d8e6e3d52735c2850cd139a61b684469ccf0a141974e65a2aa1b2a731c6b924b1396612f834f061539565b5840914ad0dbe1b7832e9c9f393c729c40d080a29c2727cb630812293a722ce451c9310142068a6a9c8b29242048b5c9c8710342028a769c830d4c3814b598e6e1cf45ac4e3f8b9e16ec5ca4b6996d2102452a4e3180b2402a717c0e721f938a614390d89c4b045c8404e1d81d23fda227c6ab089d035e35680d68c7b039c31e4e1b8e7e4b5a314c0610c51386607690c08c2b149430a48658432219270bc33320713856082887a9a27152c6894d1b8102346a709c03d25c1129e25a84a69c0b1b949284e03842a49e26fec0eb21d937ee1a592029bef088c3124df5807645226f8c56d232521de079887690e314a443846178436185a433c33f10cd224e11488929bdf08a42a74deb80764bc20d1c21f0345379e115908a9baf1aac8d94dcf86ae47826e3c11f226937161f291848be708a42f94dbd828e3f5a6ddc6d11f7136e61a78f589b6f13cc278857508a6164a2f6c71f0bd936ae0e985fc9b4717ec39884009b3b151c6ccc35301c125be03f896f1e7a25e26c9c40d117d36360e9898e91d3102c4744d8787060f3a6c2d24b2011217e409885e9a831cbc3524d3f86fa0ff269ec30f0fad34d62a38d31845e188a696c25524dd34a602a81609a4f11cc32e4d25881a103c5714d238e8a1cec3a08d049a4337146908dc5032e34ca627d1b30cb218dc6274d1f8d721acc35e8cf29a2712bc23348619a26218268ec401063e3ea2425cd1310963572689c4b31a2517ce09385f29a37019407c8f7e9a331e6c0b74d15849e0d0414c4d1181f244fa4c7c5750bf52626114816292d71934017496588a23d7a461c401086122de3449280913b097c7d948938a7e4b22446c64f09c61b5a3fac117076644ca37fc25705591bf637e80df0dfd134617c8328889f18d48d986e7236110fe83881c884e3014c05241b1809a01d206bc7390c6a49843a940919126173c44e405b8cf64a1a009c06700ca113c21f80910026016c2218d1880b703640638565095e019c2218df08027019c227843f012222dc03480d7006a12bc25a819b002613e402d92911bfa38746c382d125e23444702405b80260364063856509f2066c07684b5095e019c06c80d500d2016c4618dfd1c3a143c1688e191c0a01fc294844d066a41043b687f50f06134c10785e10c46386a009c19b01da12d4257803500ce036406380690042004c2af88c31bfa387424386550cca0b446fb8e05049e41e43b787790f6a134413890d11b0d035e032844f00ce01a468e843f01224a4469492a905a2347c0d8888d01ea148c06c80d713121c3469684370596348c3828d1b041a19c495744d183de13423dbc77b0f6e09c2461c0671a4a12a42578e129117128c6ad47cf83ee029a3ddc1f1047118f601d92ee8adf178430f454f8bea0772236c20b01e64082234c2eb0f9e4842227c091116e04ac2ce896b230625942e685d3131d10fe9488de6874b086411ec59f02d502462a7806b01224a449674091847a153c45b80d9018e01ac21f83a5033e13142648edd1dbe1584035856f1b46039401a84f901221dbc036409181ca01ac0338e0300d23a4c01a801d0ef2023c04882cb03ca07ac73c8e2f062e37ac75b87bb240e0e9c76d43a5889e08f445b854f006a01ac010801301de18f40c8811108da0e942b78dd7066a41043b787750f221ed43b382cb1b8e093c23484890caa0c641384469818e004c2c2813703ca11a21d2c06b01b2031c1d2855f1a2511b631e8111032201ac034846d09923abc820876d0f2a44bc21a8f12909f142c7b0875fa32e1212236c63d032203bc01a806b0ebe375c820876d0ede1e543bc87b50596371c23684c51b7511b61278021002611b418d84f904e21954243475f81b2031c2b0850b09f20644077803500da1db43b787950ef20b2c427833508da43143af446d80d6)))) (q (q (ReplayFast.packedGroup 6 0x47c43a9536f802603829b6c7430eb14dae2ac8e42a6d3102c58753678bb231da9b2cc7726c7177450153618b9a2f725dcc73917714d7e9af8bad0b9a2e229afc5d90ba62e025e8c5d317a1280650a85cd1401416e82d8fd117a94d7633d928e89eb033c27a535b8a7e18924c6c081010e0314069898ca6b30fec9aac01325e9408e97a83fa85f7007c13482fb01c13c3e81193550ba63c3a9abc24503fe471c0dc535598b2171c63a535388164c429a4c083004a4cca984c1091fb5408e2e685d90b8231825f2c7370e7a1ce45f24ba3a5c2108c0e581870799237e32382790cd903665d1848108f211ec06c837d02aa0e741cf827f08864c2206ccba301b215d46c681d30bfe14fc46f40d981b22e8c23d902326923f1c9a8c5d9269d4d269a69348a69f177c4ec4fcd82923f3490b8202a69b17642e08b94a68b18ec37186c89747468c9a24b978d7a1acc5db4b8d971a2e8c3028b96971b18243038b8ca68b44749a2534b8aa21c429a2c0d90b2a05240aa934513ae408a9a4cb99171e2dd45d48baf175618fe267863e93af275c4ec85cb171d275e2ee85c313ad4d1e11081fea0472eec5d08b7b099e408a9a2c5950b1a1cb4398857723023ea40fc9148a66b0ff41ff808525e94cbe041808507fd4c860e79332a63b177c2e38a04a637033430f53119646419c58c5309928e08140ff9217039e031c01752f587120e2c01751a58c8e09a28a4d1490a353cc628d80ff0ac9238e1a3830481b303642ba8d8d03a617fc29f858d11bf11ec22984f088d31b9495b40d991be03644718f3108d246942ec92f52622133c702840b168d4bd62058b08a5bf0e243238732a40b133c70251a58bb24c62798cf6d1f61238e47188df91be176498648e3a34a237c06c88e3240a4c4423d840b1e6148164719318a3db18ec37691c124094696471931111c6237c06c840b26324694798cf311c0a133c58451a58a3616342ca872d0e6207e47d491809e632c1c2678b070c0e15742a88f30a017052498d4fbd8e9a0aac7abc6410d7e1a8a471c5d911bf4c2c234c469261d2376211838307ae361c1f0818688d32cac234885890bf07047a6485988162cba234c46908ca11ec2058b2d160a1b9426785530d7a140c42f871088d303642058b2d0dca216458284cf0dca238c46e88df07da3d5c57484690d521ac459486410cd60a2c13c8f410b193d5e97086f103820b8c7ab884d104a3d346adc5690b19216639b8fb10a963ef442c886f1ab53ef6721871116521aa496f4f3d8c1e4ada75fd1ef20b9390e37386b10e21356e3a98b218d524692577c6a50d462bae2a284988c23177c7e38a1081b3021c06c853f1126188c27ac0db045e3ef21cac5590d7a47b482e40d9881618446c680d915d62d2c7218aef06ee1cf427a8b25099a11ec6ad866d0cce09ac354875310da1f7c40f83951e7a04ac95c8b1a95d7102c3088d8d01b23afc5758b23164213d4372847b1ab6199c354905d10e61dac7eb4aeb9b1a036426686071c0a2d1c7218aeb25de2cec320900b09eb13d4016801b2309402e1bb847b0cda199c13586a920ba21b443787df20160e543989320a5e70b8c99746119b1a3afc1f68e4308162ba45968b310c222cba31fc56d0c1e46f42f34611963a237426686bd08d31b943a1905d1e9221b4439886b0832106c423876b1e8e1b2c36387130e22184431f80f708d1390e3788e4309e64c2427a4d5b8e5a356a721c47b01b24b8437881cf1c86032c06f82fb09ee117c2b29334a2ab15b48aa4f2988461bc43a792f29e3f1bc421192f49d7f3afc98c4be98e6e1cf45f44ebf8bb22caa6adc47b0b260364397864708c24ccc27b811901ba14d499a81dc95bf3c7c79484a91ab5295698e8adf14a9394675e8e510c5a3afa649c60719254d0e3a6864d0e654d0602780fd01494cfe307860719414cf62078a5aa67722741fd5339813e4cde23e851ca66b021c89a802f08a614740fc8592a66710041fe835106094cc61c1925ea65f10441ff532d8c1e3262995c72f07f54ca66928a58945f102c51753278c8e09e4334465d88ca1972992c74b0e654c8e152864d04d14c860958592a017181c410888322e6402c7ec4b1588162c52721ce4306094c7e1c184029ea73d4c92b52efa5de3fe49894a37881a28da98ec40b081a28ea98dc24504092f361bb8bcc9c87191c7214b2b88162caa98cc40b16854c5e2058a5aa62b221c989c6ed0e7e1d5a988c40b16454c3e2058b1c963f102c58f52db85564b6a986c40b16954c2e2058b30a613037c0168304a60f03ec05249e1825e2782982c37508014c0e2cf8d7ca6032b542078a489487103c52152ff8c121d5a97ec40f14a120b6416886aa0af18d439c9056a2eb19bc334847f22e94bee3a683d2a5f317dc39952f79686102c5dd52f5913a361a979c89d07be361a5c2cbc10dda2eda588cb1108162e12056c05101594bc62058a3ea5df18ec37686c69463102c5184a37881628da972c54101c14b861c1842307f94b6e3a68d8695bf103c56f52d780a2029a969c4610ca54b261708d11065d4aa62c181d90bf54a961c191cea50f116429e84f0a4f31cc41fe526f850a0ca2930c4531ce149662df8a9a993b16fc64e525187f6089c0ee521181420caa901c40d080a22aa488cd931221478628585350b1a15dc2ba84f69c3b) (ReplayFast.packedGroup 6 0x17fc30c82fb02a61cd420588ed23091cd648c9184862b0c4431b809107060dd439884f50e6a2bb458c8b230e9215b441b88210b8a4c4418a89d08e6b02441ba837d070618dc188873109ea102c5ab8b950e922e842b688371042171483389df062b07040a489da85f7164c101850f1b6d02464f1809116560c5479482fb062a15cc63289e30122102c574873d0d763d4c232858c862b319431b89e305f62814048932119461bc497082e3113a072c46e87350e9a3a1c58b8b1d16622ca430786ed062a1d5a743c40b0121328e2058b170b96273c0a483eb26ad319604889e310b125ae3a5873308d3192c4b542fb8122278c59582fb0c6e0c4404889e326161cdc2349369261e15ac2058f2915d20ddc62ccb2d10c63a1a234cf4308d216fc5a18b1688d31adc31b8b0f18b23194136860f0cb240fc23442fb85f63c3a4fec5bf194502460488fd713c627f458ad33b1f8e4d3a502c2fb162927f64fe80919fae278c0488ba918e246a42eb8a1081233f5c90989e301222b645a18baa92bb074c1fe40919fae484c4f19321269246a4502931907ca0e6c1358091245220cc7a3883f23da25742eb8b4314254c6658785d7139d024650286ad12ba175c0489319141d25764ae8c6f26334e744fc4a05940a31642e589fa9ab711946ad52139fae278c9099319175d4cee2e38b8ea633278c0aa9183262b171c65152139fae278c63b8baf0bae46a450b505b88ea164a7ebc9e3175a2e164fe831093c717644f14b438dca4f2258fc3df1e3d2c362e185cf1619278e4f1831126762c7c7948573261a181c5c2905b0382102c3038b4315da18dc3a1921305c60fec208875b1102221440f876b22e61b147eb8b46a427181c9cd505b87fa1004909841105c61cd43a5875b1102102c4238b43167a1bb49d94b858ae64c343038bbb16ae1d0c5c281c120b60b8c1fd84110eb62204442881f0ed645cc3628fd71779416e3039362970b2eec1fe840124261044171874b170a1c6a58fd33b0bc2278c9908b1f0de24b8444e81c1039623743a6930d0c0e416c98a882526a54c56443840b16864c4c59e505b8c0e2eec5ca8bb7262a419a58fd33b13c64c6482d81c1163e181c5ca93b708220fec1719362a0b7181c1fe840108220b8c82d888326c6102c5a18aed163218dc2b691f2a6c72eec5ab8637270d4c664f1930c963f4c642f0856d163d4c369868bc0a677278c99d8ba305f74d240e98fa92666100444e82faa6770c444f18b1517474f1c5914b158aea13d24f1c9fd0622173c4f149fd82aa4cea4fcc277050e00ba4f1c3112352278c2ee89fc93c74e7c1888b1526c617745d191a913f2278c3038fa104d648a44198f47271a27fa9b1d1a90d6e17744ff4b15962a173c18845d58baa3d5258ac31126c62c545c55363a3524d8a2eac26b1f410c4606c8311166e17541be93ca8bab03641888c7b166e33749e591a90ba2286a188c311165e17549e0539b8a2a2d1a8f9c3770e8620da17dc1d30802099c01683fd084e47cc2bd86190bfe0bec7db84f08623173418853878a2a2ef24f2c74f270d175618889e506fa46a42ea8a1493cb2e8c4f251598ba227425d1c37d23524c845d149e586220df48d489e50ba2288a4f2c31127360df48d493c50c0e45647d481c1244e209444385d113ca4e3451253c586224e7c1be91a90ba2282a9cec57d0c964c929cdc37d23521754513533b87ca0e727fcc57d239d31ae30392271f323f42188cb13278a31d4648837d264246a49cf8c6b06222f4c5d1c6f108460f6444e933b0e9e2e8a188c607191218dc589939d062210448ae82e3191a1456372938d062b3fe436443118382181c1be8fd11102207c8b984cf186e3234372871b062a0c4428a83e527354f2e2058bb2a7931adc18c53c788162e8218cc31910ae20d44239229062a4eca897d12f27654f162058b88a7872cbc9e0c40b17594efe2058b80a633102c58c4b1f963e18dc98c4b1f88164c445768b1f104128162eb85bf1409457e8af8502a77b102c5d248a7914e21529ddc7890fee184a9dcc40b17554cee1c1933b1b0d4ede3a0856d0c1e47a43ad532180524c829d8c09f040947060e984e127624bd258fc3770e9220da38acb1f1735197681f92288a2b181c70286e5099a1d748e087151102152c41a865d0a291c6e9d98ff90eb9122e38d85e8863318dc38983110632122c9d94fd78d723f5a64ac6070c1232529daccd320ce32d2755ceab276718dc36450338dda40ca909d213266513d60e991770bfe13d49ad53b1828a027c10153afa46e1c5a9d6c53f0c3d4eae8a893a9a4ca1b1a9d3c4cf0a054e9622d84a0a74716cc2da85430c454e860668624a73f074c9cecd3f06fa3ea421b8f86a73707e41ce4fe7899a3f9a9ccc2890cd5036606c837d1fc94e5e2be8732a72b1b9475f53938c123ee29c8d37b271f014c1015315904a4c52918d2311101470642b8855108e3d1c3ab875d0e3247029c6c6e50e861d5a9c5c53f09e14e2617186c8a70f0f8c7ee47cb84a21d8c3e582eaa70b0964471538387c245fa982c2e326094e0630192b6a6ff0fac0df40d9a6fe03649af537f81b24df42e680d926fa102c2e98b2ea6fb4da420585d916254dee0ff820301f602a29bcc56b1e994dde2aa93758dca1c429b9c019005a1212913c56b244d4dc62ea8a00a3e3)) (q (ReplayFast.packedGroup 6 0x511432c4ff79fee1b1aa32c05927ad019e0339335023e00baa31c8351032197ca30c3930b11517e7c785370b5d517617f82f10121409610e808302124092a2dc21d03b551663488620a1330414032822f2131515e0898209038d5156183830304ce1b5a70cc62b041e386286fc21921bd514e082930a9c831b4c72054518c861b62a27c64922c949e60e99278a89b12a4790544b9d32167c74f54498322063c69b54478e5e1c9c1e94d459a7619ec6a25445a76609ac1718328a8874bac3365441a2ca0be4995444f8e7e113a8a1c18f288140b6051851a9a3708bc68d4e1381d2384a6fac0e71be9068e08b81a28327064c81640c3841e030a3eec05f0fb93fce106914285d30ba47f950318cf6483c818829ca883082c9e6543f8f821dcc03680050535483603d920ca87b012c7e9543b86e20da40704bc780ae3eb40ad4b53978e10145a954398dc21c42a1bc057090950d60849054a867174c2ec8c70a8630cbc196836906153f463038fd0a85f025c1b7542d81b60374381542b8102021c28d54298106021c2ff5427a342447c2895425830216d49de85b2a84706041e954218106021c06787f1119d507e0b983d2a83b1ca43958128a8374c3c9a454198e564e8aa0bc47b0ccd4e5e97a802f0272073c2bf9396a82b1d341558aeea82703e405454118c8a11e4333540f8cde19a43228484912b17642ef8894a81b0adc1eb540b8e5e1c9c1e854098c8e09e4a03c2a304d150163d1876e8d371a6c39954038ad61622a00c5f90bfe44f411480e097a71d343524bd197a22f4a9ffc5750af23f8a9fec64704fa19a29fdc21d1fc54fe610282010232478a9fbc05702bd325e99f8c9719794fd6912939b005d4fce01781cf26694fc62be8462a72f05d40945369839e04a2691c74f272d32be6918cae85270a4c9b453ef86f6473a9f6c5dd185d4fae2478cb6a50b11e494248618e962182739c083010a100246dceb511b639ca86cd0d906054fa67f18200a7af021c9eb53e7845e0ff29f2d30f24b94f8e29c86249e8707447a1525d8af649729f0c347069a1b629efc347060539f611281869b4f3b3c6d3831b1cf937f601f8dfca7bb0df41ce4e9386ee3a4a9edc225023e06129ecc2271fc546a61be91a8a7af114c01753d58bb2174c5fe53d38816101457b53d1880e101457253cf880a30429e6c11102d54f2621593a2a78b0d4418553c388be13ba5e8c5d917a1419e3ad8fd120cd4c6e064931aa7834d6c2ff470786b21c1a9dec543093530b66168b4aa773167c90653b78b6e3c3a9cfc4e10a254e6e2c181d127364e769c585fea73717e42fd84f103a23e129c3c1cd0bf54da67ad931126d14dc63a6930f0e654da609f839ca6cf04441059020a6c71144988531d8bb24c729b0c3d326af048c3994c2d9a120b9c6165353895a131c6a253498e9e2182990c6690e5e0e6a98cc13f005d4c461bf8381005d4c3e1c2930e964b2cbc2e68b1296372cc4592860516354c3e1c3802ea61714e42af52d580c24b5264bc609192d4bce9b88a010bb631d2951cf070eaa3b8a94ac74f0afe0e1c39952659e8200bc0a0858ea4c3180c6d1510fa21e494e2e99366846305e41184fdd8e9e3f72918cc07080a2e2a909c0a30a3147a60bd83cca383051c1d0518b8e620f3a5e9d36117a5443e64885cd19dd419e39f8be2a09f060c8c550418236047439943158e6e0c527f7c09704013f5e2a985049e87160c2fd4caf8e7232ba5dcc75320ba2ee2794c55116f13a4e91887589d0f0a141964da39d264ada651d04f0f59008632182f90db21b740438da319460be432186dd0db2150462c80210e56021c0518ea7247e138c19692f51ee24a5433285650a39368e62c81d31b460ffc6dbc0132215328e17c86430dba1b642a0926109dd3196212910e98c3072c1ff4021810e10041fd81cb03a61094070802109de10ec91f4c59812e0dc41954bd58dca159a48cc919234d27562ef89d49397174c2ef89ca939b171c2ef89cc970b16d488985ae8fc318dc3f04b1185c62c42595c1d30bfd2c663868768962313343664ae985460f4a502c4510939278e31b86c693b71abc6804919a37e4eca476c9f9073519f6371867c91bb2d1c1368bbc906f20d47f743158e821d0c5ea42fb8e82183c2b691e90ead03662b5856d18c1024604880d905f62c9c18a809101b20bec5938cdd106e4ef40aa91a9230628342e58c98906f024406c82fb164e337463685d7141a46a49de44f5a4ca3d3218ac37d27790bee2ec82fa86231d3c90a42fb81b2024459b93cb06fa2e12048c09106fa0bec1888b2b17510c4617d80910e620c4418a858f029213d439ac40b0bbe273a27ac735062b0bec048837d27850c4641b831105f602441c18375062a18dc2058b0f15d22c74598873d0ad6316218ac8370816024439881d30bfe133427a92250e5645dc9518603062218dc17d83830e5e2ba459893190e7a494c18a92ef238241743708b29250e410241bc3110e6b0bec048837d15b22ebc5a193b885f7024439882fb0e6a163c0a485d90bb6288a39ac2fb01220df418885cf16210c56436886b108e3d1c1f992f31fb10bee2ec831505f602441c1840b15da2c8c5a586070e862d1c18cc6e50ab21ae42b3431581220df45718bc1177a1b9435c831885f70c54188809106fa0e243988d8d03a6) (q (ReplayFast.packedGroup 6 0x119e35484b508cd3a1e04080851d0d35063958d40aa2b0e0c7395513810e021436e5233810202149979233038546560428083232954468d0911f0a31543e14091c0837704f40ba81baa5d711ec9759180aa1b00ac2c0948b8bfe522c2fc519f8a3a146423284cd233d542e12281492375408ea8482f52045542601781d92669541e23a84e10a35478e1c591e2aa0b190c01582f90716459487a84010a8207642775503810a021c87a4ea589023a92a80c2f909a253fe19680fd014d53f6323827d230153ee140832891771ae445d54f986b21b62a7bc54121b553d608090cca9e7137c36b54f18d4e1b02a77c5f51ef553b641a865ea9d7142441d865ea9d3074c97045e987de17a2a73c0f706c1539617c86f09fff3ffc32b54e3863a2ae2a70c5112295537e10b93cc836f06dc16a81b8a9bb31ec2e68cdca9b7174ca6d54b787c652daa6dc5d918d953664ef826d14352e0e5ff84051705535e122937e943f287c0988bb6a9ab1d341eb465d8cba469aa69c6490db147c631d86e30d6247c2a22c35b28895326820802e931317fc4c485f8a98f531c2e994c8a9a30bd420050e180324382a67c0ef20f1533620289eaa99711ec2c654c98b1a27eaa0dd41b005d531e2e9931d0ae627ea9d7d3af0cbd36ae2728daaa98b151c29f9144a7cf08a49f3467d8d6619f272bc0f101da395aa61c337203d53060168025003e006481143a9875241e2a5fc573297b1d3c0bd85b4a56f181c95b5413808e504aa5dc5732306163402b9114a973015c2c649978ada265aa5bc17b037552c637286c8a5f34be420054a18a8e527a710d4b11c425282a5ac6ab0dce1cfc2b354b3810a0d4ca1a54b183de5282a57c3410539462e394918aa95b1b4c18254ab8b3a450aa54c3530615529e29b849e903b0aac16c448b8c0e3d1c40e848b0ead52962378656a9470ae4a4254a19b22079c6c54e2183d638823dbc03d06361edc70947b98f721dfaa4fc3590e051f6e3d987da9b9b06846e6549d80520562a4dc027090d526608a816aa92f41040ac5495a42a0c0aa49c22707ee44aaa48c5e103b9523e90a8fb4a22b045c88a5481802e5202a46cae1080a2bfaa45c22903b552261168188a90f016401784791ff952161e283b9088d362603e807b1b11520e128830f0f911f1e6b78d690f8e35b2a40c02b090d51fe016802b071a40a2830c20b20c151f6105947b20c341840b4547b831e35c2a3cc6b9158143ae07a90ea9cfb047c73e5477802e01d2a3ac53d08b21282a37c00b2713003c7cf52a388a64e2a763c6411d8d487629986f6a2b30db419451199fd20b5a374c4e50bfd182e374860b0ead41362fd85ff0a7e114c6329334837b05ec0de501d881a2b4a7fec05905293c4e15480e09d9f4c44017813b0739394e32584950d4937f639685fb0bfe11849c54dbfa43a1d6a589c53f09dd2ac6398872b0b6529865899159165d209e30981c70f46209a51ac6e5106e48a245dc55308de22e638892370cad22d63728f5313c613ec38846399e263b7c6df8fb506263b2a2f7c24106bf10ac223431d956e51e418e8aaf0bde2ad4a378a7106be51d431c47d386da134231cc86d108e21ac7a387370eb2104431c88730ed61c442a98a8123021c862e98a8e8c7318cc397864307f64e24559435f956a51d41af45ef863a2abca3c8ab70bde3d2431c835f156918e614494768bdf0fb418e8aaf082629841ae8e53149d0d7e37286e715662ac43218ec686bb0a24a34431da8f22adc39b946f10d63d1c439876b10da211c41a88b9116a2ad47fe8a350816293c1f2831d0e224adc3ac904d0c06149410d841106b60d741af84470f0a1de42f78a7124562984a34946b04d6407432c91b323ee18e45588f9f1bfa0aac6cb45ef9176004c8ae93dd1f0e34fc171805504ee046410e93b3005e077455985810bab13b42fc431d956e1cdca3c8ab5146a102c52785d507ca51bc43587e51e8e21cc3b5886d103e1f4c41a88b900261b8437286e90dd61b9c5598ab10c92451436c82e30e4229c49ee8f8706020bfc02a826b0cb21c7c31c85ef0eb63b3c2118a6107560eb410c8f9f06be1c5c075831c9d9f0f947c386e11dce34fc16384471d9e409438692a28bdf133445d801308221d5469f81c1023217bc01784ed15411c862038a348bab1c841ba85d49ffb2ad4a3c8ab70e6e51bc43587e51e8e21cc3b5886d106a22ec009830d06da51ec764832928fa2acc26882f714e23ff47a48e8b080a1b845588a4f0c9245141f291af22320e841ba872b0702298402783ab005e0a5c22c86a69ffb22e445a84110826105420b8a6107be111ca3f86e715620aac16b8ffd079951fe4358f4710e61dac38892b728ce4132a3ec6e5288951ee1868737117222d413582810cb248a452786331566101453882f922ca1bc43708a610e224adc3ac904d04361064a335479956e51e435d8aaea8f32adc55a86a90d622ac4320866928eb0a141449471a8ea28d2a37d46f156a51e455b905d28e21adc55892cd155d51e6354905d156d51de2028a4ea8e31ac482e546fa8de28d4a388aaf051251d62058a4ea8e351c455b54739d1640fc6eb546f956e51bc55794718d764172a37c285156e417435486690c821ad4558546d87c20914223546b87b23f52a34c3d92231519e07b85251fe1511631b8839108a) (ReplayFast.packedGroup 6 0x1bd46bb8d751af619c47b450859a1a35cc1a295951ace08741118d651afa14ccacf80371ad20abc84280ef1add567e1118d7d0a660d1402f8207203203bcaced5451add5656ab78725aa7635fa06ad0a5045e35f429982271aca01ec10380dd1a1a03b4392833901aa5652acbc3d51ac955beab78d811a1a037406d87050d3a565aacdcd0d1ae60cdc076953d1ad20ea41878d6d1e96565e25a8d76aadf34340768d732a8a35bc38588770fb254f43b890791ad1551615b8d70a7730adc6b793038e160d9a842c07b040e1fceacb90748e4b4ee43928d7681ab037406480d51a1a02cc19f8345067235b46b98d6f24aa08ac113822f1ace358c8eb8d7d032a0abc6b4803700da1db43ca8853074a165c6bb914d098235d2392c07b241a41d42cb8039229a35d21e3c06b11d603848ed833106aa0d2c6b68d6b1ade0954842829b01de1f143f984c70e4a35ec36295451af1007e012801f078e1a7482193031aed0f1e12f8d6d04ae35a42cb802d004a007cacc8d770b3e35f42a3910b045e0f1c6fb956f021956662a284a0ab2f00dc3da50a9820e42a2acacd7f057635baaa9c2c1095a35fa852c2bd1ae106ceaa981b3009a4292aa9d52f1afe12f46ba554385a235c2878d0f102dd421647586770cea35dc8428d80853f085c02f83a725421e1c82387bf001a0a7a950c00700124a827cdc70d01ee0cc41aa83511ad635b4aa18d69205e3e6caa9528f80fa0954947559386620d241a58d6b1ae609541d39591853e1e6c93b558d9b02032c29385331af63dcc6be558b898a3432ac0d58504750f16105820d1ac60f146b950438d3a35dc8218d0d020a4d5e2558d7aa0871a74ac0487982424d5a1e3c1031a1a00dc0838d67021635ec07180cb04160654ac58d6b078e148429190431af235dc15694750746165c03690052a450f1e07181031a1a041c6b3958b1ad60654105803700fa033406595911aee563415683a300da21e43b6833d0f2a35cc0b783bf078e165c9d2559182063434085958f895e35eaac6c02d019a126a821c5210a4614946bc8d771afa410ca3a558b832a082c96295899ae2561e2198d72ab0b06340ca81851ac5560e199830f075156066bb868b2aff12d46bf557d845e1b4c872557b87ee17cc117835108620efc1e3845b0e661a5c9de507d8e1a0d8a2d3c06b0b4d3f062198d708f6b35c41588d688b4f0fdc2f98543045e476c3da8d791f0617d483e85a71fc61b547e047b58a8608bc3da91da8fff1b0c18547b581c6017c290807f0f121ecc0cb862f047509be2cb8343020a1ffc6bb853704de55ec33a955e84df01943de87c120761ed47c6816f02d60e9c00191d71ae235cc04182c9044e476c6b480e11ada0d2c1378d6eaaf74a24abcd5411ad11ffe2cb8105068619ec3ff920f05d635e46ba95778a6a142c2af47ff8ffa1ffc7c68ffb02d655d6006829aaae7019408180e0aae30fb4ab6c1e503b51a1e10683370f0506ae343956d035635c2847c335067635bc8478d6caadf14ec3124687835255bc3438d7aaadf05ec29185211aee3e0c6bc556d9a1a1a1cab5c4c51af51a1e0bd86871a1a06fc1de83b3096635dcab4c45b1ebd559e22c8f5ea3a340a48e8556580d241e40368d690062095c01c802f205235d2ab1cd710772358aab0c4ad2abf54bc6bf555d861e35b2aadc4ab23cd4c0e8859302a13314bc84c8d7caab30fb4218555785a635ba0d9c1b31ae155566b782cf1ae1554e1878362aaa30ee46b8554f843a359aaa6c3b51ae1552e7c18d76aa9301843c68f9f1012003c26c51dd80fa4772971c29d1f2a404c00092e2aa8712bcaa15547845e14e4032810523b60d6488580872209426629485231af235ec04390989f4717d47d143078e1619d419a836500fa01ec0048d6d1aca3e7414d83f706a20c343e283070fe61b0c3794365866a01847cf878b06ca093412a8829061a35b437991c31f6a1b0c1fa9332aa8b14f4035870b0cea0cd48ed8d6d04aa40bc7ce87c5061e1fcc6b486f30d864a1c2858d750982550e6869541859235c2a9fc4351ae154f61588d70aa770afc6b84f63845654e40c28017095612cc6bd8f631a1954e66b89537835a54ce2598d0c8e0f0d649178706a17f54cc6b390bf023e35941099535886a35caa99c2091aca0fac9ed553180b635daa97c2d51ae137b63868dec8d0f06b46b8444991d61c243858d7b1ade0d2c42e42eb8cf61124298849084df0944187826f080a0baa340c6870d0154b604b8204a98f163c7e28162a5e74bcc4fdc5d30bbe17644fd50498bb2531a710c39b1faa01540ad488f9c42223a821c5a10b4e09826f6c0f720851bfe37f82e09a6734cc0cc8dec94c303b482449cb93962982501c9c7140554ae2d68732aa53060ca93c74f0b65549634e91fe8bcf15b42f35523832a05baa90c04f02c1547e02b8160a843114c24449e18802089c1fd49c7938e278452d522f8e5e1b444614e878c465084070499d824a076a4a3c4af0946354a49fc573264924560aa894691d726749178e8711d624fc743891511d548be35e922e922b46542058914933b48bc35d86bd1339547623d942a922b48bc35e8914aa3703dca41493f880e24fa917d22f11e2546c9d4d1950385179e26793a90bcd50860699420aa37102c48e4dcba32a372aa8cc72b0e5e1a82a8bd1050db5))))) (q (q (q (ReplayFast.packedGroup 6 0x35b48ee87ff8242047c01585330a4e14c46be8d7b1aee3e9c7af469f87fa0c2a05dd5510246048401482ad017635dc34ac6970d3e1cca05dc123024200a4156811f1aca02cc34a90a51a1a1ffc05d82151afa14e4ac747ff81de35bc15d957e867713641f687fe817702ec8528d0d1b0214c4031807b067620aa34ac01d0046007c07086951a1a554c0828d7a8d2b008c00e801f01c2038c091812100520ab405d8d810a62018c08f8d6500f602cc19d86951057406425a80370d3735fc15a8d688d2b008c00e801f01c208246b384af23cd0cee00f818d03121d2c39986852afd02ce0118331003a007c19d86951b0200a4059882b055a1be4070868b1afe1a6c6bb84ad1b9f35ec0828d1d896a3432415c0b32a8a35bc19b95948d370cec059869b1af220ac34a8d80905700ac0148dcf0d3a1b3c1c3882a8d2b1a54059469b81661a6caca8387067602cc0158345067a36046b6869d0da220ae9a495988f570074011810521391a6e266833b01660cc401482ad1b9e451219dc0b30676360434ac3392b39184e7018d7886770cec29d85450b410cee0598331003a008c00f80e120861c0205dc6950d3502ce1988d6b0686360405987031ad60cec6b683411ae602ec1fb802b0046007400b92f501660d0c6c08029003e1b443098d7d0ec615fc78885ab02511d8eabe85830c4d184e6b5833b1ada0d0c6c086d31af21b0c1a08d7301760fdc6b283ed066a35bc01180b3003a37ec6b390731af6030405e810f005618b42f18e030f56202441584d90c2611342cb8aeb1aed02ee6b583351ade007c011833101660d046b9801d01c20cec6b6802906e23ed2059c01d1ad641cc6bd833b1ada0cd46b783411ae60d0c6c080b30662043c014801f0a8e35f405d843108720c2c1d183871ace10cc368862d26c20f24a3e8d6281770d0c6c085411af215146bb844d0a8e35f400e90731af60cec6b683351ade0d046b980c1017602e4087802b002e008c1f692f507ee35942f18e030f4a1eac40484d90d8634746b4824f0ec600dcab08d0ca0e70d0c6c0801f0a76423a830d5591c053c4e2a086cf2415169e1a1859f0cf65642103c1950416043c00191d72ada41aa005cd6b049e35dc02d87c50f7e200400582070b3235f2103c2070b4335ec2a6c4ab1aed002e29883430cf60184248800b0a9a35f410393568a9b06cc6b3820f0f0e03cc6b782d3096235fa24fc34d20a9081e0828f7280df557c03784511aea081c25c8d7a840f01bc22884590a36514a037c54300ca007c9de806f1ad61a446bf88eb098635ec0828f1280df4ef40d98d67040e35ec037854d1afe1a246c08343093d153603782071af6150c0d98d67003e23ac24f8331066a55cc6b7449fa77a19c42a184990b2e16a46b1820b093e35cc06a91dd241a35b42d38d6480df081c6bd81b31ace150c24c85a91ac6082c2d08597277a19c4032801f0182149c2908d811af24494043849f1ae6442c1ac90f1074610c403792f4893f0e9c68c94ae840f06cc6b38543093216a46b1820b0b2e4ef43388065003e04141038d81116e551c6bf8d7311d60e9c070816f06a61e746b6826f9ff634b2103c1b31ace358c105826e803f081c00f8d6b0dea35ec06a93b91a1a06cc6b3849f1afa08b411782291ac635cc6b291d706820e9c03d90730fba15348305073893e35f41168d63277234340d98e75832e359a24fd3b91a1a1bd46bd80d5224635dc00f8d6b040e03740648525093e063486680751ad2006c026849b1aea19c425c9209255e555a24fc6f51af64ee468681b31ace18b429280d5003e35ac0308207093e358c11582251ae635941a0807b20e5127e37a8d7b0a4a4ee468681b31ace03548918d77003e35ac06e94ad044e35cc1a083a7214219c424f91a10b2e35e403f8e74a95b4ee4686801f1ad652b419a9554a95b359437a8d7b0a4a03542cd920ca7731bd4ab550a1803e35ac37a8d7b01aa482410383412141482637a8d7b01aa448c6bb801f1ad6037403f807b017235e46b28459044a089c6b18d73053e03c62cb849881ab03c407a80d4a2471bd49ab47d785aa51ea37ac0dd0192159211ed2150615007e37a91232b3a007c110c0f301de03566b381b31a19007eaa7820701b635c415e82bf056234346bf8d6900ba533c9dc87751afa1d9c00f8d73066e48246bc80d51ac6087c6b38d3d0fae4c0c6b6830d1b02097ca5640d59ae20af400f8d73066e3434a6787750ece0afc6bf93b91afa08841588d692a9e1e5406a956f1b02359c10e91d706c20e941878d771e9635b200fd54f0f2a0884103822b044e08f46b191d71aee03540b58d81003e373a11ec2070456089c1178d6323ae08f46be554f8eda533c37a530386724c0aa67c4c91afe0aec15a8d6f299e35a2110d53d044140566ba8f691aed08866b4959d214a343401b83a301de01b43b68795044235c415f83b91afe358c80a956f2a9e3592110c2210456089c6b395971ac55656aa68d72aaaf555c6bf53b9845e088cab78d66a4eb1fdc3fe5123a3d6068410f8d66a10b448c6bb47d58f0635c43ea93b8856f15946bd40d5856e08846b380d5032a1bd68528d0c856f429468682b700f6359410e8d67032a565215bcd0d1ae60d1484281951ae2359c15b82bf044635bc6bf8d7d01de1c2c299875524ea20a425a84c1098e) (ReplayFast.packedGroup 6 0x19c48928d7720e61ea414d4189817606246b78347069235b46b584490f7a1684338902e8b4311243de80bb031235bc1a48d6b068e35b412a95310176037c85a4449823e359405d81891ade0d2c6b983471ada0fc41a48d6b04aa0adc06f80b3021e00ac81d87a305de072436186c5078f178427b8d7883130f1c6bb81891ad602ec06f802b0552126a1e3c1891ad60f1c686805d023e359405d83551ae60d3c6b683f104420adc03d80b30a621e2c3b3822129064c0c34d43c7823e359405d81891ad60d546b9834f1ada0fc41109483056635a20c4c221056e02ec06f811f1aca01ec01583c71afa14cc0c48d0d094235dc880822108911286110867b08934abcabc4189856e018408f8d6500f602cc3c387fb0f163fec00f84491aee19ec02d8f95001e00141d184912032165c0c68188889302ec06f8123024200ac43f83c9899235fa1e3c02b078e149c2988d7b0d9e35da1e3c29700c2088415b80bb01be047c6b2807b02460484059802b0f161d9c7fd83c71ae60f2468681b31ace21dc3858d7f059a35a443f800a879302ec06f802b079212cc6bb43c78442037c0658351060e35b46bf82552a5e016c68683c71aed0ade05d80df0196047c6b28123024200ac00e8023017e085410482131afa359c6b9910b0366360468683c71aee12bc15b43c7803e0f1c2d48d7f1f12128205dc11f1aca00ac2d086271aee02ec10a8d7d079316a424c40bb8046007400f85a101c211246b391e7079236048548d6f0e1a149c07186151ae602ec6b5811f1aca01ec300836488930f246c087ff08911b3e2d48f5e8c03189c6bb85a100564402224c11f1aca08242d086271aee00ac88080bb1ad6018408f8d6500f602cc011801d003e168407080e30f1620a43c490170c4e35dc3008d790792360430a8d7302460484087802b1f2a47741d18d6d08620fb40e485e109ee1b0c36a86f30e6611242d68d7f0d1a1282313c3c91b02008c00e801f0b42038407186151ae602ec6b5811f1aca02cc33d85310c4d18061e48d810a5a008c00e801f0b42038407186151ae602ec6b58061023e359403d81210166043c3678d770c0206047d384311afa0fb410a900f1c0518063678d770792360429684cd0046007400f85a101c2038c30a8d73017635ac08f8d65024602cc087802b094219c430090e51af91b3e1e48d81017635ac33d86f687931684382801f023e048409186151ae61e9c1e48d790ce2449437b8d7687931b3c36983c90e651e9e2d087028def008c00e801f0b42038407186151ae602ec6b5811f1aca02cc29486278c4e0824aad8d668c4f01ec7ca83a31ec51806030807b042a3e543c483a3202e41821e4c3c91185168605d8d6b0fee16846b682550a3e018408f8d6500f6048c059810f1e2635dc2a1853d0a8a35f43008d791b0208542f186c50f1a1bdc3d388090c4e37142028b9e9e274d5c3fb85a11ada147c06686151ae602ec6b5811f1aca02cc0118537218614e46bb8d811afa19ec10a91dc8fef18546b980bb0c2e1fdc68680ef01da35bc21c8d668fef36040d98d6701e635bc06a8d7b0a6e0b140058d688b4318546b985a11ae20edc85f45a18fee14f429a85a08fef047c6b2807b0166147c05d8d6b00c21e2480b878d10120cec06686151ae6043c00b80291af21bdc18583ed1c0635f42a185391aee35ec2578d0d1ec605cc03a46f79af2360428f807b016601843c688090f1620a4361917b0c4e178c6be85430a7235dc6bd867b089a1bcc2a984d48c4f147c015801709b2135c22584f9090e35d219dc51f021e00a42a285470a8235dc6be8d790bc6380c226833a8c2b02ec6b58061023e359403d81210166043c01484110426185430b87f7202e189c28f85450a8e15043c68d771afa35e440485e31c0611341f886f709b1189e3fb90170c2a185c08f8d650426104405d8d6b00f6048c09080b30052007c7898671224a35dc8398d6d0d3e189c36186d31afa35e429785e32a9141ce10980b3021e00ac12a83f123ba40bc0e485290f7a17846bc903b09ee1b0c17746278d3e1b4436987330bfe16ac3134f138e0a18526fdd5991e2654aa415c5a92b311fde01581210246185408f8d65042601ec05980bb1ad6018430b87890a3e1f0420880290fee35dc2948d790e0a19c48178d6d0da61a7a3fbd1252501185e00e8023003e038c06a80e10a7635ea30ac11f1aca02ec6b5801d0046007c6c0861501c603540708d7b0a6e14e429a8d771afa35e42f185990c2d1bde361869f1ad9185e90792750c2d18566c0811f1aca084c05d8d6b00c201ec05986f71bf61e243c387f70ff620ac2cb86151aee19ec821d389092118562cb811f1aca084c01585a91afa1d5430a911f1af520ae08f8d6500f602cc10980bb1ad601846fd878b105200ac8218d7d105619ec24e8d7690571d54059921d0d8620aa821cdfb0056445c6bb8d71208654dca445043817635ac33d811f1aca01ec059821325b937ee090811f0a6614c42968d7d1aee35e47d394748def360405d8d6b00c2047c01586711bf61d2c41586f70a4e14c46bd8f5f1aed1bde36186711b023594109807b01661e2c41486f70eaa35f4a62801f0c4920ae08f8d650426104405d8d6b024202cc014882a9bf719c46c0811f1aca084c20880bb1ad6048c09080b300521ccc324882b8d3e)) (q (ReplayFast.packedGroup 6 0xb0c0709573020e042c6868d671af606542918d710fba0e9cac342c3801e360403782c31aed06260078d8100de35dc0c482c38a764d5a0c4cd6f0176358c0788d6b03120e9c6b983a302ce07040158017003a008c00f82990176358c00f81c1283a003c6c08d6f02ce06241d180f11ad60e9c6b9833b1afa008c00e80e104420844059807b00be0b0c3c287a3021e007c93f84310da60fb4309433b80460074070802b002e00a493f870708624bd4788876308010b0e05d8d6301e235ac0c483a71ae60e8c6b78167001e36040e0806f1aee00ac00b801d0046007c28f852901c235e493f86d3053310c497a88c2831335bc0b380f11ad601bc6bb80bb1ac60074011801f02da35cc0c4851f0a46426407091e71a1a21446b341899ade08840078d810176358c108807b00de35dc059810f003e411c2cb859f1afa151c312416d82ce08840078d8101e235ac05d8d63042201ec0378d7700be02cc00e80230052007c0c4878510d205b414c87a3100e165c2cf8d6d07da35f419d830b01c21b0c3698d79089a13642f0931a831301bc6bb80bb1ac60074011801f0a3e148c0708d7b020a479c68692e71acd059e110800f1b0203c46b580bb1ac608440378d770166043c00f835906a635cc6b683a707e206240b681c90a5e17848298d7c801f03c46b580bb1ac608440378d77016619ec298800f02ce35bc1108433074e0f246b94167801e037c0378d7701e235ac33d80bb1ac60844087801f068e0d2c6b68d7304aa564c1f883a70b4e165c4338d7d0f7a1e8c2b781c8801f01bc6bb80f11ad619ec05d8d63001e08841b38d6f00b70e9cac4400f80de35dc29880f11ad619ec05d8d63042201ec02f80b30f161e347fd880108660b0c6b784a100b6343400780050922059c80c42c38176358c0788d6b1ae201bc6bb8531042202cc03d805f0f163fec33d82c3251235a2219c06f1aee14c405d8d63042202cc03d80f11ad619ec7ca436780de35dc05d8d63021e0074011801f01c603540708d7b0a7214d46be88651af10d962bf931a81e303c439242998176358c03d82110166017c8a0416d8176358c03d82110166017c3c587c3219103c60378d771ae20af468e406f8176358c02f80b3053201bc0788d6b0d3a1a446c08d7f02da359403d82110faa0a640788d6b05520074011801f01c6035407085371af505b609281270d2903c60b680bb1ac60e9c0788d731ae2082c183c4351acd03c605d8d6302da0e9c6b98d7101e205ae2198d6e81e302ec6b1816d1ae20e9c6b9816b1a1a0a6433880b3021e00ac11083070a8a10d46b38195287e3e3407843078166088403782990ce202ec6b1816d074e35cc1e48d81060e35fc1b282990d1a1a0c6c0816d074600ac00b801d004600a400f870d1af63d7c788843086cb08841b28367001224243ec43c986960d446b78d6d044247720b5c16d0176358c2d08449003e0a6403780bb1ac606cc6b3820b02d61eac6bd80d50ce235c416782c905aa35bc6b48d7f255e0c1c03d8d811aca1a643498fc282d719c41a582a906a235bc6b58d6d04424a3a037c16b1a1a05b405d8d63079201bc2d0cd73074e11268528d6a80df05ac686851f003a008c00f806f01c20d64ac6406f820a01bc6bd85251af90f260b58d0d0366359c05d81971ac505ae05d91eb016a02fc28f82990ce202ec6b180b3021e00ac24c8597079205aa078c0f102d50f1e05d8d63003a008c00f83c6853300ac14c849a878f44340858d7321120e9c6b5429982da0e8c05d8d630166043c00b802901be033428f85430a7a14dc1568d7d1af235ec6b5821900fe03541d38d731ae20a64810818d00ea10d468681951acd0a660158597093905b605d8d630166043c015816d0a3e150c29e85371afa35e46bd821900fe03548238597093a05b42a18d7d0176358c28f82190a6e35ec06a810f016614f46bc807f0fba063402f878b1ff6033400b867100ea34342638d7f0d220a746b5416d8176358c059802b002e007c24c849b0b2e19c41e38d7b02da34340d987ab020a359c03a820b055206348788d6a82db0a646b782210056126c3388499017602cc8f5816d07933e34a1f8d6b0d220f2214cc3c71af60074011801f0532042c42e849f2b190f1e05d8d63078e35f4ac581b31cea01ba1e3c0d50056126c33884990afe165c05d8d630166043c10c8525208e01ec9508d651ad6049434a42efa8b235fa0b6c0bb1ac6043c2cb91eb02d90a6605d8d63021e00ac14c834906960d1c6b58d731ada126424d85970ce249a415bc79b1a590a6605d8d630166043c015801d0046007c070885d2ae6038c0838d7b1a1a359c0ca820b0fba01ec6b28125024e131c43f8d7e83131e943df825502470e9c14c40bb8166043c015811f0242048c6b2807b01760adc0c48d81069a0d641a983571ade35cc6b68d6b04420fc4030844905de35dc4158d7d1bf635e4701852b201d0bbe05d81891b020d5c6b582ef06a635b412a80b3069a35bc14d86771afe0d646b98d71023e35941f882210596520c6b442ef817606246c083571ad6018408f8d6506b235cc1a98d6d07e209541a68d6f04420adc06f807b0166043c01587bd0f7e40ec3d1878705de072429486c3078d112605d81891b020d5c6b583531ada09541a68d6f04420d646b980df023e359409181210166) (q (ReplayFast.packedGroup 6 0x35dc344928280b7016c00f806900d635ac6bb885125ce14a41d18d731af2224c21891d71aca0fb403740b39ace34346b780b31ad602ec6b980c10746359c686805b017e147c00f86250c4603542cb874f0bc215ec8eb8d652a4609843cb879d0f461f0c0e490c907da35b418586d124ba0ec46b840c19a1a065405a80c12b3654f46bf8d690d160ea479f955c81ab147c4498d790a5235dc34e87048177359c68680b31ad6147c05d88931af214a46bb869d21b502ee00f805b23ae359403783ed2a9a10c2059d2e71ae210dc6b940b18ce250fa037c0bf0a3e189469a85970bc210fc429405b86ae0d646b592e71ae5003e0378d77001e359402d852f0a5235f44498d7880b7003c6b280bb1ac602cc087801d0046007c02d8d7d053202c406a8d810312151c07080f11af6479c85681051ace35bc686819508d903c6037854c81ab01bc6bb816d1ad619ec02d8d7d016203c414c80bb1ac602cc00e802302ce082c6b381b31f1e563c68640b1853205b46b5806f1aee02ec6b180b3056e02c415e8d810cf60a7c6b9834b06a235bc6b68f9b205e35ec3e28801241e0bac6bc8f611ae902c606f829902da35ac02d8d7d00de35dc05d8d63021e02c406a82211af635bc1e3834d068e05c46c08d6d0f3a19ec13742bd853205b46b580bb1ac602cc087835906a635cc6b68217074e425215bc29902da35ac02d8d7d001e359405d8d630166043c2fa8d7900fe0adc15e8d8106b235cc10b9082857b0adc0078d6500b635f42fa8d790bc20a640b68d6b00de35dc05d8d63016619ec14f87f91ae61b141a88d6c856f037c14c805b1afa02ec6b1810f016203541108d7b1ade0f1c1a6834702e236046b68797100e0b0a14cc16d1ad6016c6be806f1aee007c2cb829901aa08840788d7b1ade037c1e3834d068e187c6c08d6d0cf634b496382c2853301bc6bb80bb1ac6165c02d8d7d003a008c14c820b1ace06cc68682b71f1e563a15bc0df1bed0a660b68d6b00de35dc14c8d73056e0d2c1a883591ade35b46c0807d04aa4d7215bc597056e0a646b9806f1aee123c0b68d6b001e359405d8d6300be02cc01491dd1f3e35b412783f7238635a48fe830d1fe235ba14cc06f1aee02ec6b1859702da35ac1d38299057a36040c4848f016605b47ca8d6a857b0a640b68d6b00de35dc059867b1f2a0ade02d8d7d001e359400e8023003e01fc6bc853f0bea4c6c070429980b635f40078d65003e037c15b807f053235e215bc16d1ad602ec6b1805f01661e1c3df82b71b020d4c8488d6c856f01bc6bb80b30cf60a720b6c05b1afa05b41a78d6d06ae360403e80b3069235bc11080bb1ac6017c1aa8d73042e1e3440482c30f0e1e6406f810f003e0adc6b382cf2042214ca3d82bd1a190b3e2cb861e8587003c6b2806f1aee17842fa88711af10ade0b6834f1ada01f405983491ade088405d8d6300be0d546b982170f1a20241ab8d8101be016c6be800f1aca01bc6bb82c30b2e0adc7bd8d790bc221c2161c1b31a1a05b41a48d6f044202ec6b183551ae6085c1a78d6d00fa032c02d8d7d001e35940378d770166043c810818d216612bc0e88f651af505b60b682c31a1a01bcaa98d76858701bc6bb84af02d90ade29f94ee853317d430f416d80b635f4078800f1aca01bc6bb80bb1ac6017c059802b003a008c00f8d7b1f1e14e46b380e104160414686819502da165c30f85e10bea35e403f844d0f0a41d44038039006e134c6e78d751ad213e47188d7e82db016c6be800f1aca01bc6bb80bb1ac602cc087902100fe12a46bc8d750bea3d82078c01d0046007c07180d501c214e46bd405b80b603c46b5405b82da35bc0378d770532360433d805b00de35dc05d8d63021e0d1c1a58d6d1ae60e9c15b90de80b702ec6b182c300b60d9a161c06f1aee0a646c0867b0176358c10c859f0166059a14cc16d1ade02ec6b1821900de35dc2cf80b3021e0d3430b8189208e0a641d38d67087235ca0c4c00f1aca00ac014807d00fe35b40c48d78853305b46b7834d0c2e02ec6b1821900de35dc2cf80b3021e40840ca947b059e34320b6c0bb1ac608640378d770b3e02cc087822102da34340d98d6725d235fc1618d8105321f5c8104299805201f403f8d6d1af20a6436994a88587088405d8d63043201bc6bb859f016619ec0b34299801e35940378d770176358c08783ed07ee35cc1d390df2006451a0b6c2210176358c10c806f1aee167c0078d65016600ac01481670cf636040b6807d00fe35b46bc835303131504369830b03b213da0b6c0bb1ac602cc10c8d7100de35dc2cf810f2042411c0ca83a72a6a359a0b3d14f28de1242007c06f1aee02ec6b1805f016601ec10880f11ad60cec6b78189044219c40078d7d0b3e14bc3c688012085003e0b68d7300460cec6b78167003a007c16180e1001e36040788d6b017607040378d771ac600ac00b83650a52148c84c8d7923ce34346b388510746390414c436582da35cc011833b1ade059c00e801f04420b0c07080bb1ac6084403d81c100be02cc087802b002e1e143d183c9074610c41f692f5039204a42f08364879301ec0788d6b0176358c108833b1ade08840c4867101663e520b6c33b1ade03c46b580bb1ac60e9c0b6433b801e36040788d6b0176358c108807b00de35dc059810f003a008c00f834d0c2e) (ReplayFast.packedGroup 6 0x35dc0588d631a1a003c6b580030eda1e548098f832342165c338957510a500160588d63001614b429580048007359c0078d6b0162358c0058d0d032a02d415e810d001a00040048d7701c601b40d580031aea3da44b286710b2e50fc7c68852801f1ed40588d63001634340ca80b51ade0af4071907904c21dd43b380b51ade003400080091aee0af40718f3f1e961a446c093031afd003600083a3001a35ac05f80b11ac60af4071800b1a1a47ac803400d874600246bb80bf0162358c15e80e300163434a9e8d69059e35ec8f3810b1ace065483c82b72056081c3b691d70ece1e540b78597212635fc00695251b01003615e82cf1af6042c6b791e71ace00246bb870b0a6621dc6be957b1ae500260588d63057a002c29185310a5e35ec8f380059b02016c6be4001801202c46b1800b1a1a00140588d6300720b0c15e80390162358c1088d65001200046b5801f001a35bc071800b1a1a003c0598d6d2b061ed2059c247240d00e600480011ad6007c15e80e300161fcc686401f857a003c03e807b1ada359412f9207238610f4a9640018012002c68680b11ac60004002cd71032a0c1a000c0090162358c15e80e30016343400f8d6f00021dcc3ba953f0f661d9c6b383610416103c5304001857a038c0058d0d00da00e4000800480730af40588d630416359c018c2cf23cd001600f8d6f0162358c15e80e3019a002c686805d0f0e406496a87bf000a165c14d848f2109007e7e08008801b02c46b182bd020e359c105810b1af6038c066800b1a1a017480c8003007240846ba84af0b2e45346bb4009857a038c0058d0d00ba02c46b18d73042e00243c387bf0f321e0c3d6876d016603340d58d75003e35ac1d38f9502460a7c338800d095e49a46bb859721a5007e05980b11ac635cc10b800b1a1a017415e80e300121e0c3b681ab1aea007c01880371ad2095c15e80c7018a002c686800f005e114415a957f1aed007e05980b11ac635cc10b800b1a1a017415e80e300121e0c3b681ab1aea003c00f90192b0a359c0c591e68357002c6868039035900260598d730162358c15e80c7001e01f403f8001001235b46bc81ab1ad20964a328d75035a1db480981232a7a35aa0d6c2bd01c6002c686800f003e12ec03691e7036506ae03f8d79000e02cc0588d631ae60af40d58d67035a35ac1d38d150f823e34934955b0b2e552a0d6c2bd1ae602cc0d58d670442479a0d5c00b1a1a01ec6b2807f1af2001c00080b11ac6085c15e80e3001e007c0ca913120f207943b6877303b637bc3f587950f660fb46be88532b02182420f40b38162358c6b98217057a038c063800b1a1a003c1d180b31ad606b403e807f000e35b46bc825f04de35d4a328d690356479c6b38195056d062e0058d0d057a03340c542b782d2401483c426f857a002c686826f1ade042c25d8d7a84df06b403d8d65000e0e8c0588d63042e0af40058d0d001e007c15b91e71ace06540b490630f3a07943e1826e835b0e8c0588d63042e0af4071800b1a1a01743c187870f5a1e640d6829f8162358c10b82bd01c6002c686805d001e007c6bd91e70216359c6b783d51fe63594ab88a608357002c68682bd019a152caa2810d0317556c6bb84c705dd062612b91d0816702c46b18d73042e0af4071800b1a1a4b140058d0d23d602c615e83731ade06ac6b583350016343415e80e3098a35ec8f380b31ace06243d981a1016102ce0c5829f1aee16a46be800b1a1a0af407181091ace068410780b28357003c00f81ab2aa206120d5c2bd0016343426291e726fd062e0c58d77001e007ca9c81868317003c00f818b030e06ac0c683a3057a038c066800b1a1a0b3c6bd91e70216359c0df8d6f07720edc1de83b31ad635cc9d28335041a19c497142bd857a35ec167c00b2b150b0e1058d66857b0a7c7b38d76856f002c25d8d0c81ab12d406a429f801654ca110c00b1a1a06b6a9d84c71afd02d60d680b4836756146b341ad80161324686400baaaa5504a978d7f035a36044758065053e35ec082801f001614dc0708d69089254bc6bf870b066208840d98d670cea093c14d8f9d0f7e0c3c3ec8d6d10ee0d446b941adaa5e35fc4758065053e35ec082801f001614dc070822106b6003c1ab835306b235ac6b68d732a8235a416c87c729060ba41d183a71ac606b40c2426f84de076a005c29f1af60414a978d7f11d606cc6b38065003e35dc15b800b1b0214ec070835706a60d646b58d6d1ae640bc3df87d91a7a55e2005d5411ad2429400542b7820a54bc6bf88eb00ca007c33b86731ad636041ab9054853f54bc2618d7e85334164223426f87da451a103c26f078a08cc1d18d6f0442003c00f954d1ae60a7c14c8d7107720eec1d88d632aca081c90c429f9ae635b40418d65263e0fc444883e3088d0a6613783c50746088400783ed0706451c3f687c30ee240acab283cb1ac509be0ca956284c3560c6b64189896612fc80a41718c8619b206acd7f0a7603c408280d51a1905b63448621116e1b0422e866c82cf0424078c53b0ac9035625f84b31aea35dc344862081834a44a5940bb88a222da05ad5431afd02ce315823a80df042c24f405b9ace34340ca806f00b635bc6b89587016a02fc03492c51ad501be037801f01660d3484d406f801e009400a8027010e23ac6bc8d7f0a52)))) (q (q (ReplayFast.packedGroup 6 0x9c628c82710a2538c62a0927a9c4b1abc31a94a49c070bdc32894069bf701cc16b4dd389ca45126e7d4cb0e5a46026e6c0e9204136962aa87169b3f15cc8c194bf1a663666228858c9b2b0054a4d4d898d5239aa6c0c6410cd935fe2a084ee9407020419349c7938e280c54b812d171535f60c081289af74ef49654d798df645126bbc05920ed35d613a8283005d274e07983610fb608ea4decfad2a3d04be09789bd13a504be096812f16b92ffe60186b117fd0ea61d48a249ae7374ca248df29adb15ec6b64d7197e2173c5f949e78bae4fb24dec9e714d604c44de49e7826604b44f34d6d9ada17e26b7c2bb1cb20c9a19ec341067a3a3a6b6c57b134644e42d843579e7e0ab41ab94509ad71cac398823c96bf3954202840d14f129b6206840916bd1a8e397872b0e62485472c94a90d45292e5368b5f0812292a536c40d080a29b26b4cc111acf10145d04749862a1d245f742bd8c0a154415e4d6580a6164a6b1cc9719a934ce09e814d005d1f5e39f87d687a30e1c1e8460187d61802091c3410245251e3a092fe895b12b44a34d2d89c254325cfc029173d347e29492ac9a3b042c07843dd8e960f72686c3e92a1d34260778e569a0f1d2c7294cf18a823902669c1e728ad17be1f085ee8b4307ec2d045a783ea169a65dc0791b11078e11281e2996b03fca704caf80ca50f20c9c111032530a62bd940097773f648334ba9870e4d821a1c34320612e7e00b939a9613005c7124b018e6e32ba530c385268527c636b86dd0a8a366237fc6ff05bd276e07d914a932f15cc7e390f28f9f03ec3e743498bea0d224c4c0551fa5248610894989213090422348c380a6114c2878486917303a449048a787ee032406593d921b20464a964891912212cc25584a51a9d224644884bf096e3552448cf17098a353243bd2ab1de921c60a9814108d1219e3708fbc90cb0d6c2a5871690a711eca0886670e5a191c2c9913522dd21461fc921125e920de5d485d9177520ae8f787529053151c38147ff8c8246023fdc2ab226501a603483cc8ff30db493747f78fee34043768d068fef1b943738cfe8fe7341468586e31a111fae7308e11032a352a3eec07900ba039496047d78c761bb433f40e1a80213ac07087d58c364e1a3e3c6e5106e495a3e2c6dd0f831b5c1a987048f7b229c38847b58dce0b0a3d9c64126491eae2da811717091ea6180826887e33a3c1f88e948f4f0d5415644f5899e13d4363479b8dce4d2a3c6d4130369115e2b991830b1a015c243802b08ae11442d785b5045a069c0c287f524bd1dd6211838322fd1dce2028b008edb104c58045f38af645e22abc5d916490ebe2ab80e90a0908d63198719046a1b620b5c359045e08040b5843103a634d20b5c54702d60804102811908464f64009876d01061d3c2f990f9226e49741df83af1ca64f94024805505b917ce3a78201084617cc87c86890d020f042da4771977a1014614476da43e442a3b1c19d21d51c960ce90d68e1715d427289890b2502d632180bf02e2493412c8051064602d2383c40f08122c02035c06b26c51bde0ed81e1045217e2007c52d001d1bce00c802902b51b3e014802d26e645d4244413f82a204fc23446a180ae43ea34ec0fb01551a6e9c6903f24ad189e37293b28c430674875900121ad187e100804f03fd185e02a8051040518561518fdc8c270474845460184923f7a2f5c3e3054e10a48f445cb823207722d3c119043a07722d0c0fb0adf013c053454d881a2eba298d3110e65136636e832d0a8249f2269cc9719dd128668f849f0d761ad4678449f9a3e33e432a8d1f13b50c26016830306120d4c446448f8d6e3d22236c3e92381117617c832c889720d43ef925b0cb10f4621192e1023e0f7c1e84449a44619aa21fc4730cad10e623e8592886b51a402a946a873f05441cf44338afa12542da43dd8c96125435043d586f60f747ee43cb850251a21e4c89d29a90f1e015801b02b10f161e2812f0262295a1e2ca93025a2e1a1decb47165e15545844069810e01a41ab92e4877714d428684f28773021c29f9200803f007c6d28d95061e367a1d4cac9025a2ef21b3c345203d0d963028cb4869f32ec64a8cd2869308a49d6433b84523f8a18bc9f113e6173c4fb43078e521cc41e84305a4be4bca177c6490c861b02175c21d04950b3e26791bd0bd50b0e355863511710af6267915f132d06260348188856f042c7b9429f9b9a34ca14dc573299508863a5872904423f1498e426f8b9627aa130c4ed0dad097e20289d684af304c2038b2684431d2c787420788ca133481641b38b7e2e3a0d6d4d306521b8491d41ab880e2d8a0c5d17716564f9c9ad416f8d76197a0b5c22f0c49041e17c86dc81ab493423a80c7805e194418080bf89ca1b7205ac0a5019603fc7d783048167031c984810928ca1462058c5130a3603fc052405b8e5e1c9c1e74039850a3b1a018c1ef2985007e00f8eb9062e39ea00fc31b062639da007c44b23bd003602993d680171bf438285410db90026040809f27e5001626f91448007143c90b4001801235acaa2800b1a1a001400082bd1ade043419c80031b0203546bb40099ae200041a08d73066a05aa002c0310579000e00083371ae60ccc6b683391b020cd46b5954d1e95000615e80310002002c05a82bd021a00146bc8d670012) (ReplayFast.packedGroup 6 0x476e029820487934b843789069079105f60be9262a3af15d439951d1a0e23e9a8e1c0490b2546ae7a090dea30b013c197442d885a10bc9b743b786f60edc0c381170739335e0ab8cd6a2eb1144575516fa2ce163c2c684751a65459e2bb8f411a6611f42ca5071a972163a714c9890b25007635d801c83c304640f04dbd881a2b0268cc383084641c497049ed880a27b267ec40518311bce71086f3030233f266bc1431f4d2ec61ef8a7386e6111a528d16714a210145394b35870e507a00ecbb1166a336c3588cd7003a2e94669840518252ec659a86bd176251ac0aa85cf18f1307e0e88d18803b1d346de837b11d61aa4a35801d07b651a4155916f1c512ec625086bd1762334c60f516f879e341c1e9842b030d45b60a08fa696cb05042c84adb96ca101c56d4cd388460f7c96d4b358d7a2af466983cb081e2cd2669c6bd19a5459e204840d16c93e861bd946b1f42045c1e9515fa13633e27d4c6bd19b53e864fc9468983f101460f4cd399a62af2557caaf081a2e9209fc3e527ba0df47d08277050e44c4309914f12d604fc324814302763ea28a7c613264945362be896aa28f1cc489a514188164d7a7d4c37d1f420f941438fa927ba04640ad5137aa361c42898c37d07ca46ba892c2f9289e3164892512ba89e449637c86fb18ca31849b74e4182aa245472045b18b6e16c424a91a09c8339042c750f386da44647644da9a1e6028c6d4512387ca23e288bc6e520c144361f28d0d11f20a041b6815105c250bc03a510b8df21bec9b749dd93ba451241fc833107e4eca884c57312d544062a594389ddb072c85f4da9a32e163c2bc902e89f7440477684fd09f636a2776ceed0a0236b2880cdaf1df613fc777502fa05e080a879d1970b1e16542bc8577090e43cc029902e90cb219495850f39fba121a878c2dd05b20134884509782aa51aa113c227268d3fce1b990968027004c7f94f9f80263e7a2c8c0130b2136760098d9c9d13004c7444cfd802633f27c4c0131f113df60098f7c99f3004c67c4f1180263c426cfc0131b3d262600989889c83004c7204d75802635d2699c0131a6539de0098e7693e3004c4f84871802621c2070c01301c1214e009885290a3004c42843b980260ee2367c0130d9d184e009861288d3004c234496b802625aa09fc013027d14c600985308013004c00450278026409a006c013001943ae00991d0a1cb004ca32406f802601ba811c0132045437e0099370a1a7004ca8450cd802645b2743c0131d0d425e0099096a193004ca4350bf802650ea85dc01328694136009904ca04b004c81250b58026517a767c0131d9d42ce00993f4a15b004c9f950a980264e5a614c0131851429600993d68527004c1494c6580263192850c01324c942760099310a137004c98749f9802627e284cc013266942560099184a127004c92a508d80264232848c01323b53e3e0098f8e9c53004c714508f80264432845c01321353d6e0098f5a9ebb004c7ae4f4180263d02844c37d07d246ba842d03122c9420e89585fca0f3004c05191bb256240b48128202a0cf09ac83350779caa0cba839c71f087d419e1b69002a0c7028c19650618ed65114389505182164752090c12120a1031e23a847d018d415617c932b020d035600980d508fa4932823d279165540fe81f83f70dd1410e2a387f0a07f139405f86db0c9243e22ead1791b561cb427280bf292617f2017c0131efa175401740c78026121c37481d9018d40ee3999031802642ea476c01311d940be9fd8204a03f004c0409521005e3d0480cc4750b19405e0098151263121e643c8186a02b47cc441467d8c7619f2803c6b1200d404e2f084eea01f17840e350078e721b8c415500588ca152c3da500381460cba800c6e30e213fee959872d22f13fbe1238fee9fe71cc47be8fdf860210027eec057271d28de51b92fd15b53f4e51e840d15c13f0e35c8cea895b12b46ae944d1e553f060a791ab0e62163a6acc2b529e1344e36b86dd06a652521a8c3511ad512b668984ad1ab13e9e009802e8f1b471c3c646c78d8e1c42788d2df1e213e7e820858b13112c365868b170b7e2c3a00ec02b003a51ac71494689e273bdc78284af1a912a865508a9b0c1e2ae2744c0831d112e365c68f1317312bce2028af29f3b33ac2e98c729f3706bc2234f95a3064b3424445f18be214fc9e14f8981063d447c485ca99fb1d3c2da92cb0e6233e6691941a99ef337467e8cf919ee38146634f898e663df62c18581005d3dee22f93ee9af3190c6bc87c49a5334a4a8f866c861f1d4c436884710560c3c3644f658e7247c2738c1070a82459272bc6431ce137b6204840514b1334e2068bb084ab334ca028e56849f09546f64123849e048a7b1c65105ee1b627a5c2f906553c5e0c887dc9a33160c0944123842e0e9c68c81229b3b02146ce4f13975e183c5c74ee1a65a337a363c4fb0d8d3b167928ec50d8a3c726bdcd7b1ef92c965928ecd8ba6155a032c065009253226e1c57b0b6527767c186a693870f144e1813313b91c1e3838a7b080e28fa189cecd1b860c4c7704eb99a0a342c3558cfc9cf732442e88cee9cef034c27585fd0bfe442c39686de9ceb1cb436b4e618456061272bc03501da066c0364e55821615922abc557161d1fce3fb87f29ca70be4a284e418e6215dc2bc89f922cd)) (q (ReplayFast.packedGroup 6 0x5447e08f0e830f0fa40a8c9fb1172425c45c837b0e9a0f9415583d31faa045c1e7842b030e334c1ae815114f23e8411585df114522e64fd931d1b9604fc0a88fcf14f2273c32088b90d7e4e6245cc289248e37146e58af3090222e247cc495170922e63a587ab092a2832351c6a3081e101c53b46a395fa102451d415186da0a0435190032262054488646a3a2620db41f288f905021a8c4999107226222e27cdc6bf24750fa61f491af11f24224140836d065239641a88f9b05ad35be04d836e924711bc619415185020f94891836d1266248c01c88b9090605448834933809e01246b782d691730db489183e502ae22e21dbc74b0e5e0edc84e48b985020ca472c88b882a346bc397873111f20a0456d8151117235bc34882c108c6467444848b9a35e0a0416b8fe900ea24cc0658d6a913312549f84897a0ba445c43943db80f222e21dbc4950d4d08aea34826b06f61d341ed82ab079e0f4c11583b70e6e10442248fa10bbe226432e88969f4351a413b843528d6184c21a837b0e9a0f6c15583cf1f4211a424a924b294246c25a1d2250af625aa508c37b0e9a0f6c15583d303023fe44fc4a0d87ca372c03588ec939f17642ef8a17139e28445a18a0ca4030a1c02b83a09cd746547354ee199ae27e41d04c81805612546404c0386fe335c21c909c95ff0fa484e8ee095e70f9439885790aee23b256acb87080a300a515ca2b15aa101c5ae4a2b88162bca152c2a5145529e657f8a79080e28f257fc409081e2bfa8dbc6e5128d3b86767802911d9340e044850899f733ec3568d02934f269c8ab899a8d470f94140836d226246bc351832887cf0a1c1f34a2b85ea09a235ac6b5145506ce2e781b2992714ec3814c6399263b8262ec5cf0b8631724fecc630b9e27f212ac5e304a9453e0eb914f0bfa1cc49f3514f83ae17fa0eac02b002e4d6484c82f103aa4dba573d3d1236d2b3e5738407080a2b3a56dcaf9050e09dc56d5017881620da6dec22f0b7132b69aa895c990315f45c24b218e620e045c24af987360e840a8909c95b7405c84e839c948708bc11585b694632be456d426f84de302250ec40d146126e620589b88d6b102c521444988921ad425086a905120f9499046b588922c8435a86bd190211246de85c70bbe32b47e38a1c8ccf11ec3334dbd88921ad435e8dbc9f5348041944c818892320259dd00316760cba53ac40d080a29d26a6ca3915b92dae07d832a8f1b0fac3c64ac18c82505a224cd4d00721122236c28908d911266a6914f08921af45b58091158135562ef85d914252dae6a6914f16d6112647584491b8a3f945e4c47906fe335a5b5c6bd24b62b825aacb55080a2f223c6cfc702920914102878d03fd2b865b58ae09a9b1aec253c5d91f51119e23384a71a9a12e46aa44b5a6a6351c25a8ef4a4b315cc80c921d9a66460a90cc5730bf217fc8eb861b1339453e8a78039243a453c1449218a4770a24966521d8d7a49a2568d25b24ca2b82560cfd31582498a514cad1080e10242028a2895a34874568840d145948762078b4d88162912573cb4d08162b9a905c5c70ba6316a8a7c6bb0d7a174c63c4e6b87d20df47c393dd04ee0a1c09d8469229d2be6202840b15f1348e15982c907a52ed623c90a096770274a074b35a082056a577c05100aa08124f6c6412526114457748799f4e433469143b585c20ed416d43e38afe483200ec87907c60074354835d13da2c8635e8bb488930a2422448798d7a21e2560c38f08163f4a333c6a925da19bc0a0866690f31ad459a83e3003a23ac3548b21090211e42058405081a2cec6108ac127fa21e2590c3e31642007262fcf410b192ffe354866e966b0f8c00e86a913db190491d941128290f8e35e801d06ba007492c83e3176a1aa43a6864105564a4c905941490f3108c85643e38d7a007435483e30c8639ac43c840b0d6a2cea43cc01d0d52444432192590e9a0aac949845128290f8e1f185d724b2317c2e18c7287c70e3c1f18405081a496c43c89ff17fe2a4c211836d28d921e61f192590d6a48721f1d259003a23ac354874d0c820aac7de9293239a50b42a2936f069a0f8c43c838313d90f8e354874d05564a4c32088eb07c62cd416c926fa41649525dac6b517692b7656e8407081e2d9c0488a529473102c202840d15f6024451c5269a4b62b84931926581222dae2038b6aa4c7103c52b525b881610147e9809115fd496600e923b19031af46404ce18e9e23ac354864322c644442178e6b264e495487290eb08aa0e0c6894c818d6a33842e68c80a4771aa432082ab1a0e4a5491d5255851609e47d3523b91d61aa4763932705163e9a911c429079919ae08e93f6889323ac354866b0892487e322864719ad48762df8cac90f31d34a16949f10f253528afc47722bd486632086a90cd13e762ec8f9ca423473407846678d52504447586670e5a1c9c714442f8c864a520bbc177085e0f32907c3e1085605dc1e64bfb97f6170c5fe4c6398ee170c6314a8fa4b22a3a906c74f2849482e2288666a413045c0ac805523f9480696b832aa3fb23ac354866f0cd2120486651f388ee199a8f8d41108f64bb433386471a6547be3228d7aa23f447c28b4fbb9f764a528f5c5730b713b867708cb8a3cf068c1e647d58af61f528efd4550db50f261c1842301220f228eec0c92741) (q (ReplayFast.packedGroup 6 0x1d3c22d843528d20d741e5827702da4a0c9de857f1612549a4d5c15706ba0f940b6899f8d8249fa0b6c35d28d209ac1bd9289055628441ea92fb11d63dd47908151136226ac4db899f1e7628d20abc55d02ae0dac0b68a131642327c14382c71aa5327e6e583e5073624fc03592970d812c860ab8dcb14260f945908277050e327c22882c70aba281a590d2890ae6284c6e583e5073601ac2c64a1387ca15746f2493f87360b741bf82ac82db372c0ab855d07ca4a245098495127e05b459082890906353a590c3e5074250dc6a7416da512372c24a893f058e0aec0b683a107360edc0a592f2927f489449f838106fe3b82509c55d14262c847cd848308cd2c862ae83e50d7e120c43b4a139b964a241f29225127e1d2c7e08b2082af15741f28157142639846e284830d82281a730c55d11f20a2424186c11a9d23e66e583e525120e6c17082d70e621cac1bf86c10f4e23e4223814b15fe4a5c22883dc9427372c0ab855d07ca4a2450983a1073a37141438483213a125443b4a139b9615749448a1300aa0e5c13b861312d604ec9794a1387ca0b8416b86bf0d2249d21eed0090b69055e2ae83e525123f040ab83a127ba371413b8e6107ba284a730cf97208a111a1eec3a1050e372c1ce909d092a0e0413b912327ba398415a8db905520f7423390e5220939861ce83810e5e1cac9ee83a10ae63f041db918721ca486473084471a2648ec3814e61a13a0e0473092ae82af3f041f2920106fe0e5c16b815711f31e9c93282ac82af48040ab8dcb213a1cac0a192890ae63f0447c52018286055c6e58fc107ca4a241cd8fe5221209dc509c6c114251bce1bd86f2a1c7438c1ce87310e5616ba871d0090b6d37263a584690d4d01ae900806a9ae7144437a93e8833735cc0cd81951b91354e42590e31a9f354c26484bd0986353a960c649229b21848a68fa6a57f4684940917aa4f749ec3e24f218c9224fa6aec7430f79354e6a984bf096e35726a9cd53098a3c8295ec5132342119a957c72b076e125469a91ea973f2e7c336525ba9ea496a793c1b91fd11ee6a348f87086109ce0488f26807b00f418d90af0f7209ca956c14729ad4aaea248d2aa54f47ec36e52a1a402021c2298c9e94270b7c37f87a724c927d673e83cc8d171a2c16b49f393ea284c2a989f2a5273e0c8ff917aa523139c9b74d579aae34ea947ca250d72286a944cf0f1f82172293fc55d1095499691d8446993f427464f49f58aa215644fa4cd788ea263466b45c9a63a172277cc08709c62bfa33bcc6524c919d60cc8df88ce719cc33a86771df119ce74c86731d4549e685286dca4eb120c44852659f6a1b72931cf3b191a17346754d579d3212bc74e400b80161b626a8cf830d1245ea445cd511116355a36dc6d90db6021c818525b9f220e82923cee51c1a0e9c74f5243a3fe118a42dc85b088d48ee065923a90b7411437a885b0ac948ee06d824aa45f11dc94b521f863e4e128f9c5371ca93c9e4f7840713a109fe872845304fe1222256d2432451119e23384ac9a874afc6a44c039e5e3c9c3628eca940f47cc50384c70972350a503cd4909763bc225ac4b51e251ef637287bc90ef21dc90f92bd1a8d17262e485db0b82281a2e4ca150b923282579caf30b1a163c23a8143180623b26f2d2cf1bc90d9623d855c869f0d941a752258e5e192c3268c9f99ae0e7264ac55118a90d3e64f8ced0c1e0d3a1b2cc9506ca0d3a90fd2a70946350a822c0df20893dd61cd839d00aa3dd2613cac50812309a8f9cf051a8e13047774e019c22382c3868e00a3df433484d925ea36312040a99190a2db20b43a944f7a5d6547423d9285229201442c894fd014a033407f84f71f61459e2ba8fcf08a617fa88cc3831a5a426a886d1cf08d2437a1a3d00320c60d1c11e50eda00648fc958921304b2021402c845321ca42b47a190eca20f101441b50d3aa3a4bac8c0813d029a4332839d07328c542d6975847b29fa0a442c8508985e20ca2121c2432a5908ae31b8f53045648a23e5d15713c60fcc19f87ca9937176499d4b7f8bb2171c64d41b383662dfc2e18b808b97052473985cb1a65416ea8e94fd22ce532a826c6e511ad356e31b86571ab61d924f0c47b2321172e1c482f5080227842e55049a4aa3b1a7e7c575273a263a4dfc5d9137d27662ec89d8960b054c0a090cc93ff00e41428fce90cb219480149c38ab22c121e2c9c3078a27fa811c6e3269531162ac8c449ff338542548d488d3f3cfc16b422b84d6119411544038d3e100a7eac66d2886237c322815322d93f3e194832f1e7e44627d0d1812a3a487c9754e6b881a20da710c5df2091283606f8a0c98071cc460141d580460752656d32f19592e7e32091ee827f465409f47498e761d22367c0250d9d19ae2c5866a962300ac5cf4af98c8a47ca1a8c3f506a12a3e2bb905a8c730c3431c44d989b21b62059c09901652a36a14904c82db15140b64a7986b248ba53bc37b1c41283606990b4904f08544134193806a064a070c57b01c11b3e00c86ce8d0f03cc34340d5930a03524e7d3ff298d24ce99790d280cf4cbc0334853aa3a214a45cd32f20451d1699793588cfb1d1433e429385262be2451c6bf158108ae8318b112059061e7788ef709463c120a8c1511f8208ac735818727aa101c76643e9951e173c2e18a8c8457) (ReplayFast.packedGroup 6 0x3eca1e5c6ab20c10c26327830904ed0ede06580cd0e0909fe37e90310da2034413f43a1a9b653721cecc8f190a322a170c68b05c10e5ea7f83288703344434f430386063ae21bfd28f0d7a1aec50c435d8e622f242c6435589364a048d080df23bd0d0e9ed90cb07f90c4e3f98f0a860733ec35886b719e90ade8328cc885530c0c005428f8342397a144d1e7088d0a06a898cf884ff193c36d8f850e0909de27186dc84af175c50b424f9a6216da0cad3c10bf5056e73d8a26829713ac89e4147839601aa09fc7d5252230a209dc445040101ce6a48e5f032a383a035c4271a7d019664b84d31ac6181465b404997ca1d4a00ac3e5002a4a242cb8049074651a4a35843506f61d3c16282b31f22111c1ea83d30822108c7f48075059a38540c0835d079609dc06280cd11da43ac7da8a1121b6116c93984a100ca01ac6018ecb1d5e3cbc76f8639049d01ae2518ea91e3a0d0c79240659e723ac479983431e55012602480152512372c56d802b00ca09148d48fc1028e47042368d0d059a09ac16282b3088e216c1028d070822504c25081ff27b213849cf913b08ca180c8878bbb110220d432f82570bb25372032cdcb15b6006c015801525123fa492d8075019603241b984470f7210c41008281012204fc0e988a72062002a024c06b002a4a246e58fe5051237147ae872b0e5e0dfc0328049034a0aa42da404980922cd423c866c80d701ac00a92891b960a048d7836d2262448c395872f06fe3e440328447056e0b6496494fb208a1e9c6b79091092a290a035c01506aa0acc162804b27524a24166827702764f741ce87310e561cbc1c0909d1a0e056c7e0807304fe3ed4147806b094240dc86391a10a2e431c592814b24c60c4a147c28f1eee16d2147c4a110b641140dc903702f216bc311828f1a5a120a13fc44712123ddc2da93a32342522a0adc015058a012c92d80751fd6111a09dd289002a0d541668277058a012c9d490371f22184c22383970e4e1d2c250815b1f8201cc09d8ecf034a09fc86384932342417c63290db0cee4f1459283130d4612dc762427f802a0b1402590372512290c2db8f73051e120c13f8270851f10442318b250a7e3194848863909560c4a0adc74b0e4e40dc70a807521960334147849b005611442c6815a851f12840c3828f0a32335ca10428f88ca12845e392a10b6e1f143018f0513e6177c79d8c95051d0e5e00a835500964ea494482770c260e5c1d08ecf034a116c2da43a1802a0d5402593a9251209dc3098397058a3e4422382cd1c2a01d486580cb01920334218813f09420e8424d85b48743116c814818686ab4ea41cd80150742012484e837f0e561cc47c88f8725120adc1db82d9088e1e9c1aa8de7086212546de43b7a7520adc7c3839b002a0e84024909d06fe1cbc3958731206e4a2408182b927be01d46838fc1034a128455885b523723dcc03591a10a2e1b7c7829263096e3b14a1942b7873600541d08049213a3e447c3928905820b4c36083b7088e12541ac8a4308610aa6035866c802b005495692f31c820052147cbdd19d633a4677869b19b90a1e2378471185d055e372912e8287138c87a4015802a0f2c0a14151a47a4b020a1c151002a4a243a7837b086a51a40ab83e506ba09dc0a190fb050e50ac3a790fb19f24b4c0584287a5121d3c1bd835d086a43eca3580b1131a468477c86f28287054400a835d28d209dc944837b086a51ac0ab925f028605b4969865308ea02c20b6c98d2061054600a83e528d20dec9448a11027e0aac01183d514ee3c840a887068297101c9ea4015829626ac0ab83e5002a26340b691a1051e0a1c1d0839d00d6145c028912301610a3e8d085371ed23cc2143d1a111f20a24140828720be02c20b6c157131a052c1f29289092a05b41d0839d070227e20b6d289029600541f2816d00aa0e5c13b914d0d061a5c16f416d85c21a4416b4015829626ac0ab83e523e600540b683a1073a40f41c0806b0a2e11644fc416d82ae26ac0a591f3002a05b41544015802a020404391950386145c147905e855346841b5836d26820aa4144828720be145c37a885c855346841f2839b055201ac88f416d82964a2424b8e5502964a2424b874b13560f947cd836b06e60db49b7934102da0e6c35082c71a9d05b6944813f02ae052c24a874b07ca1cc4397806b292a145c6a7868923b2186c6b6414b9b96052c0ab816d1fca1b0425083e51a8505b61f292890e621cac1c0837d06fe2e141f38aff1a5a0aa414486c1056e0b7c37f87a701b6037c0b642b7a5120e043958731170a0f9c57f82a907ba0adc2d743dd85120f9436084b485530f941d088f9245e0dac360893e82db111c31190e282974a243a589ab02ae0f9409f814b050209dc143816d073a1cc43978381213a2e1418483dd1a82546415487ab24223be495347ab88ce09fc93c87aa87bb4a2409f8281061209ac7cd874b0d52356437083dd0dba48443d5d1cd04e10f7609f8d2d1f361334271815119ee12b4613416d8e960e5c309896b02761eaa0a5d289027e1d2c1f283a107361cc4397838106fe0f745c2814b15fe16bc6968f6d02da0dac1b693df1426119ca8c92791051284e509927910ed05b616b8447055205b2509c36b057620a46e449ab82ae0f946e58af282db08bc218415782ae0f944d5837b2512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x540c84d925f263a17bc1d6801524f603348a58ec915b51b361f08447035244ca1d6d25f0aea0eb44e78194860f190c0b880131d8e0f7c26992f31e1e05eca5e93b70af60c1c2f88d3522f506f69798f0f048a06f2283d2f31e1e26f4a5b41bd87c206f21d6c4230de20c04499435f847e0d7a1abc7f906da27fc12282991f95054664d8fc713b1004e28380151212004c1d6835702a227845a98b55137e10145e18bc517964b449bb4151802605441abc507075a242400a801302e20d5c2328aff0d9a10142ec8bc48d9b2d643a98b4f127e2d421abc171090211e4a81935517760d5a1d6c01317a10546283803d802a024456740138a0e0054484873d002600f40a883ad0d9a1d4c436880500721fe4764923505c602247ea84650de61f547b28b2116ee10145fa47d5906e2c842028bf68de71cf43a9886b1e8e1bcc3ea8405177e3d6491547d59842303c60c8c2b0dda4ada379c837080a3092366c151007a004c39e890900721fe476482e301121d4c43688471f3a1f54336863328663d94a5886cd0de6133c66647d580721f5250cc30b26e6237a1d6c50700260eb44f0c93b0fcb3f5423c848121420bd4194843b0e890eb67ce89090e7a141c009803d0ea621ac3f280150ff23b2404282f5013a2784336872d0e5e191486690ad039e104450c812902ca0eb41bb935e94330db409c843713fd278676480890ff20b8c01c89090e7a1d4c3eac86d100a1194a198f6516421bce62385cf18610f9e09c81fe82a3004c283803d162224ec0a887d50cda0f9c8b38ec903f2465a1f3c013007a141c588893b02a21f5433693732862003404e8f7d0bfe07dc3fc836d278a111c1f592f282a350bc0e98dfd0cda3f748b3848508aa2a3201ec0130a0e05c401e95030c86054447c8bfa82a300f42ba80130a0e05c423c86431d4a540c0a580390ff21d4417b91d71f4e0494946823f032900f62838013004200541f3935e8027004c2838091007a1cf400a89090ea621cc3b5815115a2101420593d317722bd4578920515cd05462838091002a2424570815115cd00f628380130122070c39e81e5002a242432a8b110de646c4568875310da21cc402876b13c21afc6c0846508f215747d3824d007a17649e9403d83562cd42ac8b211b4a00f474649e193c2101420593d314722bf48118af093c320dc0d58b3520462b72379c909002a004c28380910e7a1d4c439876b15ce2b440a883e7880a4f520a8c837209a2cd2009c50702e2190c00983e71d8e286493d89e10de6037c06680dd234a4dcc86c92171f9a080409d81b102a10f9e00980150a0e05c432195031d8e49ec06f800b06020d5c8a08ecc86af12045da418b839e4e42009c9090e7a0054283875310d63d1c0b884650c86540c0098ec71432134c0c5857523622f948cb8fc500520f9c98e83570b6e27245798ae50c0624fc7dc8bae86af102c2028bc727a624fc578418b9d8e190c0b88fad26e60aa406580df06d635e40018453214a50dc026820502a3110c16b401382e2540c0e983d51fba4d54656801303162eec0a88437087a10ec1ab820128260b5a5fdcea517692f968d88bb49793102c5dc4bc7881652325ddc6430f523b1c50c47d58c8e433404e943082971f54a17814b01c242fc17983289773101457e4b3595a6101c5ad41ab83562b6249fc8730ed621b4402893e905b417441687d69643154c2844ad795ae103c5264a1d8ba628724dfc5d916a1141e4dd8ec91a220db401c87f91e7e0b5c1f58d5513763b24688836d00721fe479f82d707d60b8c00a8507164210344df4b21906e3d94572450793763b2401c87f901120054484864302e20be4232914b019a2c845f287c50ea613344368805081a10142838a689643119457987c51772133443688050a0d2c26026848495632ac45274a1d943a4c0257fc5d917b527262ec8baa9377005456d49b98bbe26ec20689b89377272420789ba95e717645ba4adb8bb22b6a572c5d9174d2b6ea388ab1881e103456c4a2f945e291a53bc40f2039290e8a08b249433190c79f83570542002a4dfc5df137d284e21b90989423103457249f98aa22a1a4fac4e52566041c3e2854701ba420a4f9c2f909b1274e19b89d293d35404029845c93c349ec37980df04ca002a4eec4e525661f141db853b04e124fe420934b099a24fa12bc5cf04ad26ae04b809d04c3442c130493f8dc245ea2b7c3970ade032c18549098d52458c22448f985ee1362476d0290f7109a639982691e81229e7a290690b65217632489dc90b7137c9b7483f907e48a23dcc25d2241177630b937a84df09bc2ee85c313d113de4f084f68f57327463847a78d524444224470780a650c20c3cef71de23fe40c346ff8aa63112379c2a901be49ea36fc2a3054e0aa2351c5590aa62a02350d0e12052194a34fd501009e117234dc63322e11a5e4fa83fc84c31b6c042903104c23e9a348cdfb26dd1a2e2a387c48d072fec2df85cf181119de8d0916b277a47d48e24639a4ce13943e245d7aa361c4a28bd3db03fd134e8d090cf0dad125e88586d68907288c51286e5144d066e0cd92ab1a2d11b688e85c887cf4f6c459909f2226263c81880dd24f509fe328827e87cb475428d427fa06209fc04286da87bb4dec81780a901923f8a1eac1d30b0213b42ff43d3a76a33b21cec39d1efe) (ReplayFast.packedGroup 6 0x41744358f4710da20d444a8961116a31c457a82f904d631646eb8659046a31bc208944f18c2442a45ad05d10e61dac43688470e6e22d24eacc4b112a31ca4e6c26b082208d432c4985a6be17645728af28e6b06b4521878d0bb21cd21c8c39121591cd639a934e919717640d547659396102c4ea4185a7b606141c583fc872b17645ef40d5882251ca063c575130a45e437480c703b23dcc07f80d487230c043a2431d8c063fea063c575018e3eba0d6c6bb002a06b41ca831d0e7a273218ec765063a0e5431b87531eaa21b443588350722356a1cac1ad16b50c760d6831d158e20da18ec31d072a06b45ad89e1081a232c5338acb0e7a1d4c439876b14760d6c21d8a190e2528ee17c82771e961344050826b26aa3d543198a5c93c306b453e8b5a8ecb1d940d6840d152e173455c49cd881a299a3b2c1ad16a11c8652d840916dd0c7650881ad802a06b418e87210eca417443987371ea6119488b840d175644742e18b928ecb06b418e905d10e6445c39085d3081a2e1a390c737035a3d4c232905d063a21cc88b863710d6295c53183770eca15a42c681ad063a417443991170ba62a4a0d6c015035a20dc20681ad0bb22aca18ec01514520fb418e872120ba21b441a92290c6e21cc3b58847139a3f4a390c1ad14a90c76207831c861f41744368835081620dc31b922915c21cdc187431d835a0c741f6801520ba21cc3b5886d108e20d43908a3b147a18dc91489cd8dca4e5489b94b08e43417443688350e6e102c35ac83714ae18dc914830f8dca0c3a18ec01520ba21ac7a387370d6a278420984071476469c51e41ad802a2b6c1ca8721131a0c7420685d920ba21b441a8bab1c9e06b44e682f904d62e9c13b865f0c92119452e87310e560e2c714431d8bb20c72390c721081a4d7a390c5d90e411756272810720aa1cb42ea4a5d85f2458473891cb18c928be2ba8a2da56645e4370926093c32d3451648398c122a621cac01513c220e41ca86b715a50e564f088390a9a09ac82b8a83081a28bc5438a8114ba10142068a69289e1b841ca8a8a95a710345434a5d94ba1cf42a6826b1eaa103431b8a8494bb103452e4a83881a2a0a4f0c83916aa20e45ba8b4f0e7a291c2a6826b0ea621b44358835103e103c7a3922915a620dc5ac86491eaa278438f82f9020e513c5bc84cd16fa1b8492282351d7e2dcc208835b09da3d2c02888b896b320e42a6826b169e1cf43a9886d106a46cc5bb4b558d6e2d5241cc6bb176a10342a6826b08de05bc41c887316b21d4a5dacbb517721adc5654bb98a9a09ac5da8a670e7a2e7c3a94bb58d761534135905d173f21b441a8b3588de197a3d4c3890f512abe00d8adc88db11b4a1845e78c1e179a2c4c4730b11275e32490de939b4174439876b108618d406b8e430946386a4ddc9cd0816275a2a6c013002a153445dc5d9155d15362ec88bb002a153455c48bb8bb222ec206831c917726ec59a85d9002a2dd45d58e4f0d3e20dc31b86e511751b1e4368873108e1dac3634b5b8bb22eba5aac01516f12cd659a8b53802a4d7a5a8cbaf0b9e2e2a59ac40d0bb2538a4eac5d313a906ae9e981aa827f009c09f47a98ca21ea2152c64d05490f8e01583e28e93165c3a442778c9e09da590c57720312c663988f88960b48240ae4aff809e407a152c389054900be467802e8bab40fc2ea4ad781be35e2520c0cd1ced04be0f2812e90a3020c42849b9802a26e2519cad7081610345194a119422102c99e4a119422290253ec40d080a29f257ac4d108ba50bc040809d14723194738872f2062073c8be4af3880a2fca572d05d10da22542028bfc8d3f0be4a8089e90d3e005c00d919115ba1cbc928917c95bb041c73884ee912b20d444a4ad18112454a567d3e70c4928e617c905507fe51042a08eec94331b84a2041ad89a20d6c17c905d10e61dac39b8bab105606b43738ba6942f1b9436349e1948e236e2048b5a912b11cc839469788e6197a2b7c3391631141e0a291da88db013c2b743ddaa0605c42178310860f174c1ce41bf8e5a2c142c941bd8e9e1a5a009c30706da0c1c1ee8013037e4bcc78781bd07c20ae421d91e887bb0f7418343ad8bb2177c50b4311890211e48f743078026141c18383ad06520cbc4f08085013a3f5423c90a108da4c742b9831088db17bc0a48245139e07fa1d6c013037f06fc44a931d08da460c2408479028247ba0dfc3e1029209148059413037d0c1e283830700260eb44dd46cd87c21b323eac5d92629141e183801311b60ca428392f30faa51b2283c8db00260054979832f1a223c3c283817b173d236e1838013143250cc9798b2501224f540de83e128da0b9ca098ff511b5286600a8a1c93ff005c0a9902e93b72f2441b49bf8706108c378889d0d2d207635f881c937b45347d38731092a16e21d6c32f1a220ca44de8e59075926f6197842307be111c4ed85a1288524fe95191a2926715cc8c19071078e48340ac47d58852108c50c46f388464f12366c6cd05ad0eb61ef82d685d703ec17541b587be0b5ca4281b4860f458c0b883ad05a60c1c009864308f2540c240909b24be4c74379814929ad1bce1d683dd802a0db456d43ad9d8e004c321830702e211e424095032136497c98e85ef075a1bcc7e290a1029215e415187a911f20f72379c0130c860c1c0b884790902)) (q (ReplayFast.packedGroup 6 0x428a569c661037d2b2e2289254958f13ac8ef4ab988ee11fc84d4ab38b024e7c9f185f8953313b41ca8234952f3d449ff4a939a4a4bc2103c7c7040e3fda419c57314c2367a1f2c3e50ab910ae21581830799113e32781cf206235d404e845c86831aac8d986e728e6113c419883506823d1c42b8fb90e221c4c3069466950f10344e249bf9e3e1d3c4df4a83870e508a53dc3c7151d29b60fb832a94cf0e548b549db870a276a531c1531fba164a52dce7d0329295e20a841728cd118e324849509c611d42314a438ada446a51ecb21214211f40a9859493770e1c08b89ba9477154c9d74a219bda2db42068a7a8ee71dcc571840716d91dce2058772828b09140a24a0f87064582504cbad1c7e2e22501cc5708e632424ffc55d13ce12843608f3493cf3cec64a8cea93c304f40a68d331aea426c70149db84ea380a4eac5750329273e0b98c1e82a3177c0a849bb85564bea4c2c4df23bd18561c2861492c30e0c88648f9a2161b62461cf59106d22d617b82348aff15fc6be48998e9e0f8c9d1857d1f4d20a617a94c0827f038409f90b28f5702744ff4745a78a39641e746a590523562121c14904851a2e5368a9e8cb711d444684e3248518e62118d868c2302145014517a6720e4423a84e30a25125e24494268917027c75b43f58ca223e21f3c1cf08010e5634586d686ab138c7d3430f839e1b6a12fc9610e5a1842060c0150181095e62e87aa846b3d0c017422784ae4d920dbc0a31d9228f49fc40c18d7603020cdc649130905b60e783e681e30814100813927b1031e26f853b0a2503060d6823513ce0304051839510da20d4063823f048e03c4232847508fa26340b68445247e400c179826b26de196c92484df0c6614ec36b416d906a495c0d682350182028c41b8be902da080c222923f200609ac12c840523ee3e9c0e78c2482db04ac0b640f1835a031c11a80c1205a03c495840c7846a06b44f380c1072a21b441a950b244246ec110812b0282031c23284750b16495c7d3816d20620bdc7b1923f2396418c36e85411a3a3dc422080751f3e096c3408f931e2505b605188372182112a063c1ad13ce08d406091bb02820884910839510da40b406384e31f4e0bdc51d40c7a56240b429a84cd237604ac05182012442211c06381cb217e48fc80182e304d60fcc2258836818f4ac481685351caa159491f900301964042060c1ad018e279c11a865502da024421e8443265e0304396864f226a0e42060c43d265e11141238245047e22d44c280c119e2138c1fd91470e8905b60d680c7048a279c0b69183263905b611a81ad018e0e54436883502da119492b89e708fa11d40e18245047e05040fa90090b16276c81886e90e6a4c749d18d850e960d520b6c9e70b2a031c0d681fb046a147428d80f18a6a42c2063c1ad046a279c11092210caa05b47e38573036e066c06380f108ea4d541c88f210a2e1094213822709a61cd42db42278e4e40c4113936881e33f1c8c3825f028240c44e680f11e424d54271889881e30c3c1db80f0833708d44f381ad036e0e54436883510d605b432a85731f8e488424b84650cae18cc31a819b0e963c84689928d09ca143c1fa820104524f6c2d9419b86123f1c1aa86c10c721a9410281ff11863fa40e093db0dae066c3708a21141e122c50446a5844205046b9884b00ea03247f18fb6892f279c88e816c861f1b0495e425f93aa01d20dbc1ad01220c3a0b6c1ad046a279c110922102da06dc0488b21072108860a993b0836f06b411a8655061e0c2412f820503fe471c4dd8649092e230c8a286dd15d636e411087290d4a06dc98e42218c92088468949bb835a097c0ff820513ce0c3c1ca886d106a19543a8849708ca230c95a8d130f8a03749ff449784be16544f343f59fc608047db88c3092d097e4f381ad0292097a187c39513b62b9c11a830f291a1b944f042278282054c818800b06020fd47a0903a82db26ec4f381ad244208d40a4900b028a07fc11380991486273c04881cf02da2612521c1ad046a279c0a481ff20b205144e78091039e10940b6800a939f06b44f3814903fe089c4e7426f880a2bea12fc25f04dd145e865851693cf06b44f3824513f50e5682e87530e7a0e5251ec247047e028c1b68ec9247e0bcc9b784df205a484c85d888d1db5279e0d682351486028c10089e720b228ee1b6923e93cf06b411a8a430146279a51cca391e95286687393f72291279e1b68ec9088e0fac9fc49e190da20d492b846510e61dac42389e31fce1c424eac1051fb5273644686d906023e9a4c2d10b116905160a293b081831b7418080c11e7e144c7fe82d703622732004c72f1ce619443278009215a3d3c4c249cd9fd2146a4c2c6510c9e1cbc1fd80090daa146a4b0c4e5165522d636c86d728ba216a39ac62320a653ca308c4e5256636ac0e9914f20850eb662c8c64862f279c18b4235846a494c0d687d51f8e0eb211ac5d9035a08d482e886d106a21ac39b8735130a27343088d5b116a2f32308d05d10d63d1c4368835035a27544b0861121f927564e681ad0caa36a42ef81492999273658a81ac930b3d1c5ed8bab19fa0ddc4b08d5b19cd25861b6922d15ea0be44e6836d15ea0be47a5916120aa0a0c13a83ff071643940fc8590846b1cd49af89850bb2417443681ad13aa08d42e98c2e846b) (q (ReplayFast.packedGroup 6 0x6f417f82471d12462400e80ab1b76497c3b240ab815615242d2858f13f502ae0f285a90b46163c055824905760ae425a424982ee0b046f241779dce3c346d98ed706ce3a0a055c015060a0c5a039c3831ce601c41ef8cd3002a1bc417f830129ca4b8421180ab088e09240bb854d058a45ec36b82951ffa016c039804b056a3e3c6a742c58a9a00741ef84470d3a087400a86e116b20edc3828d9d0496147c0c6938316021d4c4358f47058a0b1c7718ed31b5e3c1410d8337059a1f746a342c7860a0b1c508430589f63ff43328eff09fa36ca163ca771502182453f42c59e063bf46d8875709fa2c2c2078a8a84e301944f38f02849301c41ef83831ce6334c37882ff29ca092436b80731f1e146407d827084932d641db827081570054a7280ab1525056e6288c551f72315a055c0ab06e601c41ef83831ce61bc417f94e502b64f9c8458ff30a8609c42a682c5058e12d20adc01d07be4b842118f09058e0aec2a683cd02b641a2055c07107be4b84211860301560abc1e6918b0bf241a20adc07107be334c0ad4177802a5394549415b80e62042055c60306e601c41ef8cd30de20bfca7280730dae2d64138854d002a2a4a039c72d0e4e17e468c407187be334c37894e525c2108c1f686d519e2224c2978071015611140ad8073015601c41ef83831ce64b84211817680e700541d182bb0572458c124801d0a9a3c347738e5f1a92277410d842101da41a43e180732056383a124d30d0492127c78642498eaa127c773415b87463b947858e811cba08341a2841d0fda1efc96c8e9f0576458c784801d093d02ae038852f25c20e0c44983df0de20bfca728423088e409452d91890b92092474484df09d602ac2a680651d023c0c76a8db106360ef2038c52f25c20e0c44986f119e21b541ef94e5084601c4a3684470b9207dc92f815b1396369c18287551d023b5418d8db0860b3a1476c831b1b6901c697081cb039e0e0c73986f107be0bfc1808373088a3fcc813853d09d23e9c03882bb05a606f4283887680e34b840e786f106020e0c73981cb1fe613a47d3853d05fe0dcc81386d5060a0f7c03884b48a5f1bc418094e525c214bc0e790e50b4e11141638aef222220822d3c6f10a5e1b541c1842328da0c1618285c88a5f4b841c1889307be334c00a86f105fe53942118b93088e27b452d913323120ad415994750b92092474484eb0b4e14bc00e8a9294b71bc436a838305fe4b84834925d0bee13ac52d82491d112e4e1ef83831ce64b8421182af02ef06f41e6817720d213ac7f94639848e4dba0dec423070606f431c466ba762027c335851a96a311247a44a9395264ca21c0c0390ff2399c1b6828506ae0e020a8c15126bd2976117909094af1b8456f41438c863a9c17c814326aa2972307c56d0c1e446a4f4c64300420be40b889f3017e27a2356c36d050a2d42247c6ad20f61b9c388848f14ae3afa5c3c4491cd92df6224939496f309f40094b1b8eaa2c6a5bbc08709da34cc8c8476d852209f47d342278e4e1cbca06940a82b7089c0ad42418eda2bb2118c24104612dce19a92d88e0f01643834961aa2a25825b7c8710b250ade15b8c6319552dae0cb81991a6d2d6e2ca8f0e956f185c410c259002a0a52408c9f513b91c268be872f020d13d631b8f4d09ea2084411880d1022195c38493a693271ae423788d7246e197a42cd0f515ae47ea1e5c6e3079520f6136801516ad0b9e4e882e713dd1f8e00a8bad156e2dac00a8bad0ae61634232918302560a6c66e907116423f145ad8bdd10b220f43f1840b21aa419c597485993263e9c00a8bad10b2264c6ba90631f860bdc92b8ce896d700545d68b6b23052d6e00a8bad23062d6c5b5c141156f103455b4b5b8e9e00545d68573230641c4590899302b23e9c2058b2f1aea485483146898d1247fa596c543277a3e4c7ab42b798c60ada583cde31bb5296e10f8a5a9387270c2a885531659270e4e18b0696b314ec382466f88f619ba5aad4d913a12d362a68a2086271bf430e8065062514be7738ed71a923bdc7848db31c1e378419b852f04363c5a56fc01d1e91226603a81b12385222e17a91a4907315f49f885b90a7e188a257c4af15bd16863038838895f222c25784bb1e310f0e3968ea51e810a9e5b58fa8827f00e43a787f91cce2d5409f817b0c2a17ac3ba8fe10616190c2178e5709a6014c24290a50afa0e542dc413f96aa0db41428e67007243cc15182a70b420d7ca17809d027e0f8c44c90cd078633e22d0c28521e60a9c15192f31cce1fe41b682850e9e0f745a6830b0de60c4468c84470b4246425aace670ff202845aa86150bd61dd45ac830a96ab0a1487982a3054e2d549794b598c86457c72b4b559cce0284142836d20061d3c95c83dd169a0562541c74f15052d468018012969f0b8c9a24b4d8ff20f44185457f870e15fa58ac0711f4e2be423b8afb859a19b2579d475294e28142894ae581222842571c6df24460aa2559c643001527b602893069067190c41986bf282d20ce14d842a903b434c009470390663f8232dc4e1156510ae321847b21a6237c1458f410b22196c699430986123e9c92a847f02e10dae3a686bf0c823ef41558bd30a8a20741b58ff30e0610ac4f69110903b0aac320874d0d7e2ea45e9926f10392b8632192b293e314f44f84adb8dce) (ReplayFast.packedGroup 6 0xf4e25f84c909663a5c75080bb1d310f462598e9721de3a620f4c1e503d2389c08c854e878713e42ae43bd9126389a019c0331d2e04141d3c4bf1a750dce1fb8e8e8067041469d8033021312cc74c403392ca03342288f9302163a4419c81051a7603fc6cb803300f2042472681a106e643bc6fc83a70a5a3a6c285855c874f082c071907486e7041469d81091c9a06842cb810b1d220ce402e80ff1b2e01e407180c91d3e18ac299820f21ba4eec0f281e90bc2229c71342078c6e028c8cf854b040d0dae1ef836a86cf091403a434f87723e3c9094317850a004a189c01d10f90c260e885830dd10c1612f809085fb3f7433640b5865e0ca404e88b4805f4aa405a8643017e0c0423f802e82473a147518e1102463ba2163d3551ad50b16142943085774f847d442b98aee15e46ba42af8aea2c8483888b8852b0bd41808090832b00545db819505290aa68b082f92882415413b83ff0a823dc4428428f85f2510482a8541076e3dc47d4419585720aa461182af032a0bc41b483ff14da340415c82af032a0da467182a918460bc491f8c510aaa0ffc0e98ccb01be032c2b183fb0e5e1cc406d8015088e341431192050c0e0cac67f81f924f6164c6f483eb143e320a0cac2b91a020aa461182af032a03740e583ff19c61bd417c85590e020abc1548c230572072c1ff82f9051e3cfc67183fd0e622f8c68287f31d663c541d38e1f045a45dc79b86071995065615c82a918460abc0ca8cff22c20be4397800a832b0aec68282b91a020aa461182af134a338c7028ccb12ba074c3988fef032a45dc30c936e85770ae468082a918460abc1478be3099a41548238cff1996133c62892130a96338c15d8d0505831d0c3038bd485770abc868849e857334041548c23055e0a3c5f18411084a34143a182b919e60aec67f87f7234e220444288470ed6338c16082e3296218cc2ac8d890e210b063fc82ae85770be455942b98552308c21282af134a0ae417c800b0e5e10042278015052a2eda15ccd011a0a0a3c5f18743082200545db8377055e33fc3fb8637234e3aac44082e3108e218c4f1856906da0ae4628923f05290ae62668015176e0aa4611840d099e2b0c5958cca8567469c442876b1d5619742eb87bc8553101415442af967a102c154428f85520a3c2028c22851f0f7c01b828f0e9e00545db92e10626074c14a428f851e0aa600a8bb6851f1bc414782f5006e0f441c192e1084626941ef83cf0fe61bf41b6844705523b2415a90eb05663c3477984c11a950aa60fb8295881a2b0a147c037163d0a0607690dc84e31d1c39f8bee8493103455f41b58bea2c4a0bbc77d081637d20b5c019293905166db808102d504fe2f0861c825300dc04840ab815604a42e440ab8156540c1ef8015027d04a60558e571cce014c4ed950302523e9c23c8f0e825302ac01c9503055205cc1c3802b0156395c733805306da0a144ed950307be3eb42ae83c313c209c409489cf0f9e34440da40ab8c86540c01b81770b921d3c2178249015649542be81451a250926a8181770b9210bc00c802d23de4bca0bbc6432a060f7c01b817706d61b7c124920f04f20e14a0482fd051e0e14a0482fd11be09e4321950305020a545ac8271055310ac78742718c3a09c214ac61d22f626147b08271802609c2140c2fd05022b1a147cff30d210a066788a671e1d09260bb83df2a060dac321803715c61b7c154817308522b5c9f086cd051243945ad41778c86540c1ef80370bd618541b582a8828b00dca81830907be17241b591a101564954872907f07be1724055855d059a21da055c3dd25e501ce7d3909b15d101c608985e3104d019636084a11bc100de1c18e7319a61bc4180842300e600dc03286a9052a17240a290ad15f21282032c073006e4b840e781e500e20f7c1c18e7319a61bc417f830108460194a3684470b9207dc3a785190a362d64875917b0d8205da032c073006e01c41c180150de20c04211806527061d3c2228009050219ac3994065806e01cc03883831ce6334c37882ff0846172412280090dae2d6428b8f0e806f4b8403981cf29d20e0c739807107be334c00a81c10de20c04a72842301562ec4223835b0492019401b8b010ea621b4439881f0ed60a3c15d805b0dae1b84389834f1b460f4a147c61d1dce3c241a78b8d1056102c58d4037a9ca0e0c73986f10602334c1ef807100e653a497081cf084602ac5d88447049207949c19189037a528c15d82af1a923b9c72f8e83006e0834147906a80cb0e0c21186f125c25394739830105fe334c1ef807100e653a40e780ab1762111c12482b90c8645ec1ca8b5913ce3c1478182bb00ca4e0c0de42b98706108c37892e129ca39cc1808cd307be01c403994e9039e02ac5d882490572019430e89fe8573108c1ef8447002a0e0ca729383231206f4a5182bb055e3524741828f16a909262ae86a9049244442504249803a485c102805720620e54140827081574b8403981cf03ca0f7c1c18e7319a6108c12281f70b9206f43a780ab04920a5667084a08493157414a824903120ad41598a068493279c77182491b5d0a5615d89e71e0902ae2ae801d07be01cc12281bd25c207dc0f2842301563b8c6d78f05056a0aec124ce7f29863b4a055c015070601cc12285c929ca1bc4211830107be01c497081f503ee)))) (q (q (ReplayFast.packedGroup 6 0x82e01981a900ea01342528e9683e7017c6ea81f3006106c6266813700be375401d81030066039c10781ef0c5643fc01884f907ba3a5c25281b11d3106ce019853d0ac906c629e855e826f3a6c087cd3b07b634ec01985350abe142c075c4bf1d2d02f629b810880db39bc18d8e9100da3a8401891f309623a62036c03100be375401d810305a6157469d84f901ca4aea018c06d00623a7416681a2806300c475084c31d3900c60368e6f00be375409b81131c4e020c0888df9021e3a74075803b020600cc16981b11d2206a418d90af1c9a1dfc3178e2f00621d9c05e820f1d2a0d8c74f8db7041501b669d805f1baa043c74e80eb0076040c036876f0ef247940d98e9a826f043c74e834b026d0fc6229875f1edd0f4621e8e94869712ac0ba8e98826f043c74e80eb00be375401d81031d3613f4047877b0f021e4c40b8137098a34ec25584c30b9a3a647508f7905a602ec748820b8e1a3a8a087c10f1d3906ce01981752aee355a0bbc05f2306466a0bac45300be3e0c8d0817502ee460c69d804d07ba122474e86bf0347130c75041759f06165c8d08453010e017c6ea810300663a7c0d98e2704160d2c27c850b0a1e013474e8d9700ea00ec0f580eb2306023c244877b20921e640ba81a28367114c7c1803307a206ccabb8e9c8367152c02f81b323062c221e8cf830b2e468429e8453010e017c27c850b0a1e3a746cb80eb0a4a0f446fc81b3023e460c026904909110f4603c805f1baa040c0198111043240849e683310f2e3a243bc8deb1c990d2e69d81770416142c0d9420b9f06268c7b741778066131474e850b261504d602f8dd503de00ec0818df90222082c09a834b0f2604dc0bb84f90b7618f20bbcdf9026a00cc0bb434b826a017c6ea80330ef637ac27c8177a1d24c2ca25413580be375408881ef0076040c8a187971f1a1e440bb813483cf017c6ea81e70226040c1e890d71a760f7474b42938066409c29a805f1baa1e9485e82931d2242341a583f0852708240818292869b040c1a682931d210f76229804d109d0f4602f8dd504121d8c74e82dd1c3212fc1e88e9e85bb082402f8dd5022637e416e8d3b032612fc3d28e97038e17847b042dd8466017c0dc8df91baa044c08190a71d2e435c3c787952956248474c85972acd0a4e079823681c7017c6ea8103006600c44e98d9704760c3400180e30f5907a627c84fd090a014c6cb41c9802a05620d9c19d1d3906be0d98a08820b0cc49b7405f80be3a5c1d38105035e3a7401992f3034a3dcc86393b6835f017c087c4b71d2d017e0828f0f00be3a640878139896634ea087c05f00ae00cc03a81a50b6e017c74c81af018700cc7b9405f80ae041482f8451090a13e40f48e2700be030c014810f0236045c6fc81390c82218478741398422114408191a1093a126c9de90cf257e3a6c2cb80df0a3e3a7c49085e30f2e1e8c40381c909ae0fb4185923881870054a8f405f820a015c2288485131a041402b905f08a200cc02f813910f634ec0618d770cc63a848208f930a6e131c74e40c3806604e443d810500ae417c061866105b9030e02b905f208219a434680bb09a63a8c18387f280bf041402b905f08a20a4c24281e91c4e01ec0818fa702be2b2c36780bb1d460f747c881a505a639345968df91d22431c74f805f0672030c74e43dd9596093432a8d3b07ba47cc1ed43dd9a7639bc27c8e910f6e365c28883db898a3a720f4c10500ae417c0418119219a114424281e903f24124a8841e980ae417c00a8d28820b041474e81e91d320f741ed8df88843165c2cd84990a863a7a1edc05f006612dc26184c51d2e3a8469d858b059a0b4c05d88991f2239bc7488ea30292393407b852706721c34317820b07b6365c8a584f90a1e1da403f8e9a87bb041474e8033096e131474b8d3b0b16069444c41e9820a06be2558e9c834724846fc41058aba2c840828e97223a3d7c0cfc4a51d31041608285110b16067c0d781a51c9a431c6fc8d9700663a642ce84b11d420b341698e6f065e3a447b9831b1d3e3dac3158b16833f00cc0cf410580660414853819f9a7612cc7b38e98820b163439487310ae63854ab48970820706340818e4d020a3a740f48d3b0cea067c6ea81a320121d3c9798573141a42c20f4c1051d3a06340f48e151ba907a60828e9d031a429c095859525e50416082818d1fd234ec08281031c9a00cc0f4819f1ba907a60c681fb0496087c33a4105820a3a5c0c68033036206762628d3a820b365c075818d0066140425184bb09723a6469d8ea1059a01d41698e6f00363a4418d8e13116e1dfc7518767067241f2081c103033a3752081c1a11a760634019887a81c73a6c03f8686806700cc74e80cd098a12dc25584c31a763a5c74c8ea1020603e4080845101763a446cb8e4d09323a8c386862f0b2e0ce40718e9f020a083c43f84210b4a017c6fc40e380663a742628d3b02063a442558e9909863a8425b8e9701763a8c19c8527019a114424c85970202393431780f91b2e01e438680e3019243bc6fc805f032e082c3b483dd21ba13f46ea81e91d3504160198e9d096e3a5c2628d3b009a12ac74c84510202040c0828446884300cc74e852500f2038c3b493bb09f213f42f08f6f1d350f760f7900d2285041606480cb018a4d5484d8430806700cc75181051a76) (ReplayFast.packedGroup 6 0xc607383c31d39003e075800f041e010c74e862d020603d40188d9700da3a5c019805d09f2452c0f282390f621e6402980a90102180c11980471d36017c6ea845103d2121c8b581ff00de37e48a1859700722812037c1e3023e4d54850876d11150176021806d1d2e003c74e862d00de01740318d3b1d32130c75082d301763a44751870d130d01be00780431d3a18b407a80471d3614ac107807f00be3754081806f03e24372037c0430062365c0368e9700a60204007860300be00cc198806f1bf203ac0388ea3067202f474840eb80863a74073c4ab1d3101c622890cf01761514575874b0d264dbc2d285310e6654a40bf8f9526aa096c1c6406f8086003c74e862d01ea083c02f8dd5020601bc74880bd1d4601c43cc87b10f7501c602f8dd5022201b474b800f020601c205ec34508763a52037c05f1baa04440368e97001e010c74e862d01ea011c74d852b041e01fc081856f1d4601bc2ad88150f3201c68a183a50b2e45d474c406f80be3754088806d1d2e003c0218e9d0c5a03d410781030e1e3a8411d80bb0f623a643cc83a480db04dc021c0431d2e12fc69d84a5218e3a62021c06d008601bc69d80711c4e020c11280bc81c7020c019833126de14ec7518345067e0dcc74a40bd80ba011c74d800f0a56083c03f8103006618ac05e8105050101c669d805f1baa011c74d8255001d01be02180471d36003c295805f1baa18ac03780e300e2389a071d0a7009a003c30180470106089408f80e31d3214dc22889651ed23e4c7d389970b4a32bc96186ce81c7003c3158043008e3a6c295820f00fe040c019806309623a8416682d31cde3a4407980e321ba3a5419c90c31d4501be2cb859912ca3a62036c1351b2e14442ae404380be37540f281ef196a365a007c233008e3a6c74f800f0a5214842968e991d3a3a8c02f803307a634ec0218e97097a3a8434488b70b52006c0dc8074808703ac853400f9d3e08cc0368ea307a634ec0078e9d006204246cb400f80da3a8c1e98d3b00de003c74a820d1d3e08cc0238e9b00fe017c01980431d2e429c0dc822d21de367474c8e8f067a018c258878b1d421d9c16682d31cde34f4748406f9d3e08cc02f80f501ce03cc74e8d971d220204037822d1e4d01b602f8dd501da365c0f780e700863a5c0078e95068a083474f80471d3601fc0368d3b00ba12cc3c38e99032643bc6fc406d81da365c02f8dd503de039c0218e97001e3a541a2820d1d3e08cc0238e9b00fe00cc0268075037243bc74c806309621e147508779059a01b46fa40ed80863a5c74f82330066043c69d810901d9043e01984c509663a7474c851121d103b674e85392171010e00784bf1a7612f4750823305a6111a007c0ed1d2e0e9c02f8dd501da3a5c2c38e9f008e3a6c0818033001e3a8c68d8db71b2e020c27f8e230226389a007c05f1baa03b474b80431d3e08bc019810f0a7242447478233008e3a6c19f800f211e020c0408e2703fa223c6cb888909fe3e2a007c0471d363a3c3628e9700663a4409282cd1cde47243e88809001e13e42af41259d2e12f475040ed9d3e043c119805f01da34ec85381b921de3a6409284b11d41049611780330a7242447478047059a0b4c7378e91024a3a8c1ac8c93220643e2092c251008e3a6c02f8dd500661b1470b90b91b2d03b674f822f0066043c29c90911d1e011c74d807f00be375408180ed09660f4c74c8ea312ca43bc19f859726ce37e2087ce9d033a3a7c74e80311b2e08cc084c05f096e12ac7f48e971d3203ae87781b88063017c6ea81ef0061011e02f81091b2e043c023819f01d63a5c28783f081d705dc0f2819f08b214f40758e27024a3a7c10a805f1baa044c0848d970206435c3c787a1038e17840ba84ee82ef04246cb810f008e00cc0bb80a6833f3a64087805f094a3a5c1ee834b1d39049609281091b2e05de2878e9702eb143409bc4b71d3904960848d97026e3a5c0929413074d049609b8e970212365c0928047074d049609b8e970be214fc02f8dd501d6389c08981091b2e040c01980a703ca435c3c787a1024a39340ba84f3162237f42f081c70422084c25f8df91d2a34ec87b90b6824b017c6ea80eb1c4e044c08190d70f2608243108e9d024a08b416e41758d860794713805f006607fc1dc82f31d1e07141e841378a7e03ac0848d9700be00cc0bb914b1bee07fa075c0eb1d3a12dc1a58e9681d704246cb84cd0a1a03ac0f28d11026d03ae0d885f7006604246cb81750a1a067c9c38d11196a03ac69d419f8362017c8cb80330212365c2868dd5204e067c65a92d71d2e15342c38a94833f06c401981091b2e05d474f850d0a6a021c26681f71e863934107819f09e204dc3618331008e504c7d3830d05e609347b18e8f05da328c1a6419f88a611640cf41b18212365c286853524fa3dbc0cfc19f1d2d05d628685f5045206d41dd802b0036193c7f180a920a64592084c1091c9a06c474f83bd021239340d88e9f00be37540f780310226082416e822d024a1e4c39281e71d2e1ebc7b087a3201d04963d882928213049469d8109024a34ec25f81751d2d04960f981b303e6017c6ea803103ca07ac713821d1eee116429e8f831f2604946f78dc303b9049622c853d1f2646847c180870052005c09381250b664b047d141f380be067c74b83dd03e5)) (q (ReplayFast.packedGroup 6 0xdc78f41e9aa3a42d20f3d51d23e107761f08774838f09d415241c593922ef2002c6f9000906e63a589bc836b192413f41b3806e0f220d8c28501f506a600e905c8347101406b41779756068c41b8bad027203045d28643033a0a14087935e82df0aa41474139975a068c41b819d29ca035c0bb8ba7175e00e45d28139081205bc5274177803a0674338873902ed068e5d681a3174a1b0c0ce8449112e2eba0d1c19d00722e9c0ce87f905c63d945d6419f8f563d020cecbad03270544558417781ae1d4c4358f4710e61dac5d5830d120e242c5d38baf1f723a2c373821b082a20aca338e4282eb02ac41b416f82de2b64094840701ad05be00e905d10d63d1c4368847106a1cdc486822b106e03d4324819317324d7c3d5816f171e3cf4370888d1ec646aa0b7c57308c6275a09ccbad003a2dd45d7873720ba04e44368837106a207c07a817501ae1024527816f033905d65d68b8f0e762dd409c8175106d04e65d5801d02721b945d74175975a00745c7873b0ea621ac7a38bab0b7e00c407a817501ae2ebc0bb8b99171a15b42f4875a82df2dd45d68fc70fc23894237816f106e2e9c135817507be0aac879419d975a174c0184193975a2eac0bb935e82ff13946e99101242505de18680f501ae0074483890b175e05fc5d38649145e05da0bfc01d20ba21cc3b5848e82ef2ebc00e80f501ae2dd42048a4f20ba21b441a86490e9a475c1c3857514c224341ef836d08de0d7c32f89ab218105d65d680f50355059e2ba9191249a1c2c0fc86e8827318dc36187530d8e018a093c0df09dd048e2a680fb06da13441f5832905ea048c20881271e7e0b6409c8449060e3d248874139a1a61b02093c54d01820db43088126824715341b6832905ea03ec06086110246049e01c916f0741048e1f5836d088e153476480a106520bd417880fb09a206343088f3f22de0b6416b86c11eee04e406182c72132049c0918d7b1e1d048e39987510b2e1bf41838122827300ac3228b1481f70db430884d125c21bc4669842307be0bd42238ec903ee03ec10e813904961dd4787413981f607dc10e824b0dfa45bc2a6855d13ce1fcc7834137811e27a209ac245152e07fa06bcc1b01ae00545b1840d14e21ab40d540d7802a304c5b180d718361aec09a89eb1c9e04dc0958245237646d209bcc1d20ba102c4368af720ce112a09ac5df1835035e60d80151826030435d8bf308de2d8c49a8c1d0e6e41742e9840b1ea6035c436887300622bdc60b8c15106a1dac3a6865f04d60aac60c88d707be1b84879870310b9049637386b11d7d047e08f94791575047e35786b31579044e2a98e2508de20ec28440e781ce2bb2088c40b13a1042608489c4821f46040094109802a10340814105a8fe49b2081c9d913bd03d601b80c081db07647e740eb8c8a19b2074cc6507f5039e41e8be081cb2c848e840e3a4b229ea061c32f0652028417a8fa6817b1b9410340bb8dca0aca058d05906550296885944e81270a144f4408f8c86041c13e82912a0a13b47d3407185e210941ff406f87064b84378842303b2075c17a806f117221e423b865a80df0a440508ec880db43441824063906e11247a9405f8aea0c245179135206101768a480a523a602c2026c4112515011e027811903f20562021c245014608041f5836d053248fa020c73922da19fa01dc09d065500d66a28d4a806331d40198031018231b2018cc7500622c3c18b8031161e00545c090d11cf100ce63a8031161e00d4a72803317f900d6638801d0746256c4af8c7318ee41745be86e510e6368c56f876b04360cdc388852501ee1e243f7841d0067101400a8b80806300549df40118e7209c2007c0111d3a003c0ce401180663d9c008400f80623a740d18011006a11440078e4d0066013403a81a91bf2108402f8dd50222011c74d80311d3a148403f810301760b341698ea31cde3a4419c80f70e1a40848948219042e3a3c74f8e950a86424a01ace97026e00c68638011801e393474c8011041604e474c40119d3237e42ce80110062017c6ea8df90222011c74d8e99089a14a4031800f1c9a01fc01a8797100e1de468f84d50bc21b0c0208e9f0bc6389c02181e503ee365c01d808f01d2024c3b08e91061a093417288e31d1d010e0078e4d043a086402f8dd50222011c74d852900fe040c0ef84a5095612c474b8e9d1d420b4c65a80e31d2237346cb40419d32011c74d844d0a5237e40188043092200d43cb880709aa1b0c02086710df9010674c80471d3611342948df90062010c24880350f2e201c26a863b0d86347c3ce87c30022017c6ea811100c601fc751867324721bbc33c86e30dda3a841668e6f00821d84126825300ba389c10885e510c61f9c03684110de60eac5f6406d9d2a0fbc20f405d80c6011c74d807f00be3754088844d00821d84126800f1c9a088c294880709aa1b0c68f85e10066014c74a8217083e0fb49fd81df002e0d9a029c3f7278900d66fc805f1baa003c72681030069010e02f8dd5001e393408187fd1f1a00d6a6f83d08023010c02f8dd51a7600d40188df90222011c74d8e99089a14a4031800f1c9a01fc0818d5702ce3a8c0618e9f04320e9400887970f3e0934403880109aa124436192390dde408407780e51d22365c19088e2808737e474c800f1c9a167c74f90c51aad) (q (ReplayFast.packedGroup 6 0x49ec22c84668303460c0a0808302a640c47e3802327b615cc0c086dd112616c20c0d18303ea008c82c8e6882f70fe48ac414584ba0fd2071d06f065d0196016865100c90206042827080cb0bdc138405b9f4e4d54a684053849a3e9a011c053004607ec04080650e9e15cc02d87b911da116c2c983df0d82038a02dc02305060aac040874f00b6060411e8a8280b7016c040898d2211016e2b98081239e1d3c011825d00a607ec2438593025609644c48f85018a157c0e489150289014e0408fe1297e15cc34a89e480474474011805303f643846ca8d9e8047014c0bd8573223a163c23e802280a715cc0c1859300a6016c15583df21e1014e8ac893b00b6020492f86850ae629840c1806500a6442412d86f30e9e0b441e7425b830615cc6b2832e80a71d3c0c0857f00a60f5a02dc18303f60204032874f0ae6096c547925f0ca648541318329088210ec02d425b830607ec04080650e9e15cc92f86a10b25089e7918f35097635820c1c08124be060c3a78227288e08f621b83d6844f02040c1925f00ca03ec72c82270651008e49d80810e9e15cc2da952708a24ef42b9925f221a21c40114183927607ec040874f0ae6060488e80572052121c7d3921520c600540c141fb87be15cc14281fb0902164c111c04f1d9107ee040925f0c8a0a1449d91ef030246240328227050a191c0c3c6f30651060e011815881c712840c34081a23a038c1c383850e5e01943a78573030607ec0408fa706221144a5f8fe906da0f7c223835121ee0efc21483291dd61a9416f41fb8306038c1c383850e9e15cc0fd8fa708a216d41e083b31cd107ee1118385070e07ec6ca4223870a0e0c03282c483f715cc4c680e483070e141c180650e0d038e0328383070a038c0c18573014210e402a943083071c1c071838306f615cc1408592828b021c040836d07be184427d826b12a6255c4a5871d11f9038e071909b088a48b2071c38507060dec03280271b3e11140a280e3247635ac15341458ae6163c221844506be0e141c180650e9e15cc0fd912d065608f406f8145030642543f841838ae616ba0a2c5731b3101963a78573002a01943978385070e460c14782930306021c8528fa709da116427481451f22406c12d85b9044620e212dc3b310ed051614b828f00ca0e141c38183002a460c0438fa708b252fc0ac857309da096c39782010646025c36c82990e9e43dc0a285b88533019414b857303060a3c1c28387010e3e9c22c84ed04b600548c194bf02b2080419282990766111a14cc065052e15cc0c1828f070a0e1c0438fa708b213b412d8015230652fc0ac8201064a44cc1d88446852f15cc1478065070e00548c183850306021c7d38459297e0564276825b09d21cbc14b86d905e60f7c14c832f012e0d7c9b74299864204ea14bc6d322b1060e00a80650e5e0e141c39183051e0a4c3a785730dae1b740428fa7052e0c4422894bd08ae492c2da815903060f046ce809706de1cbc36b86dd063e151c1c187f1225a111a14bc28f00ca0e141c3872f0dba02147d393f1092612543e0429385221b740428fa724b20f1c23a902c8523021c1aa428fa306015c02a804f051e146c28e84df20ed0a3e00a80650706460c140c05502a62d32138c6d91afe1b7212dc38707060cec8278fe280cb096c3a7857300ca05ec8cb93c92705019600a8f2124be190c12d803704e201940c083df06da3b248c48fe90d820ed2032c1810e9e348c1ef8a83056a12840328e0f1a92064411c4271a4be193c138827f86da48b46ba427184b61d3c2b9893b20763594764425b8e9e005492f86510c9e096c1b68573245a34cc81d815304e1096e92f8f21023206043218597061a0bbc250825b044e0e8c21b843d1dae383c72f8e3901e649dc3ce876706c20ccc19c8ec10da23c32113c43b044d09c691683c7131246140ac425b87be4622011c023002a0574499825987be26ea0d0cb6b0341008e0148023005634cc7d690ab04b23b1c1f14259802e008c0148ab90cc633e212bc829012109563a58c8084a70c543a48cb6849b096c12c92511f5508662cb8aa10c120862125cc6507f9068669581a11be508ee21f871f0b1108e6081822f880a0832090c40102420ffa109c213290107ae4098840826b04d400a81af03d6482c11782390026102c1428b0c847343442058b0c845f005409a81af081a0fa20f5c0c1026a095c31b8015035e27f42058b87080a2c3413580fb0d0504d62e3813480bb2c8427b847b029a468c02e4135826a030400a931d0bb205dc64c896d0816103458b8a9b1f8a15e42bb876d03ed04d600a931d07c207ac1178239026a3f12117c6f1084608bc048900b064251b2117d19707c246b468c41eba63a0f8400a814904721bc4211822f03d60b8c52a874d1a9a3d9493442399c9e170c525422fa63a0524117854d07c21124378831f0512334c14b8b7f21fa20b43ea422fa63a0524590905b045e108c1c182af0b9508be00a844916be393c5b48a51112e170c3454229802a071210ec01502ed08663028aac842f190c36c8ab3076e0aea10ac837089248a2109c029004645bc85542118e7e156456d420d93de082e2ec80d6841300743a942078d7211bc51d41fd84d603ea0fbcdcf002507ce209936c826f540c09b40e99ce603a20f8c6c316f907be01b89be83d7) (ReplayFast.packedGroup 6 0x1ec03c81610056046408e8d8b1c76437c1908323130217bc2a681b51ade0bcc42d416180ee01ec03c8fa7214a05840f08d8b049f38ec190919d1c5a1c3471a41e1a40e0784a2d8b771a5a111c90f846c847b01ec03c807d0de2366c715926b008e0db42f7423580f601e403e802902d605841f0802303f61bc46cd8e2b016246741a4945b1ca107ee17b82f5036507e60fa865500a2007403e81f90c9a05ac13383e10d823b020fcc4610e4e1cbc03b807b00fa3e9c08c92e107be38ac36a874482c707d4028801d02c607e4319865904d615341ef807b00fe01e47198dad02322bfa0b1c07b00fe01e403e816b07c238cc6d68ebb06420bd42f7816283f307d432a8051003a01fc0fc83df0d823bfa0fcc74d03f20f84a4b41f98e9a01ec03f8e3320822c644b086f683eb014400e807700f601fc03c843507b20deca34946b04f609ac8d98659130218cc3a6873303ea38cc6d681f9163107d63a690411ef63e9a0bac65500a201ec03c807d11ce03d44688405119a10d41ec946928d620846cd8e2b24d607e47f6406f802a21b40fa81fb02ea21b40fa8405046a08f401b840b11ce260c01b881f100a01dc03d807f00f2454c8b9894d00de25e211ec40504790936868892b22b6035a11ac235047b02ac49c4235806e26b20fdc84700a201f47b2916910ce26020fac015121e101449b803713322684028807f00fa39940d441c980fe01e47eb41b58dce1b8c4d641b3a20e24e20d1c1d1036a073401682611531064e0da8106830739c40c0c2f9075901460c1807f00f601444c8897b0326259c8a88825110e26d40d18181113e07244a081f512e6077449387430eae1b847e88411036651044d491bd135d07d64c881930b76259a0e4c4050305068e028899112f6181c4da4193936a060444f8fc11236064c02889910302227c7e0891b12f601ec03f9173080a2504412888710462114303807d1f8e25cc4d782fb08163ee436586e111de2604a2789a8830326442e88967030217144b94181802a060448d4193881a23120c0c40d118a009c0d94051802a246c0c080511352064c4628991136a0244a7489270e8626bc0e989b500f601fc03c807d0dca068c75689550822028c82383ff19e2363a028c0151236064c462807703920f540e9840b11de0be457a917d197601449aa41c9802a060448d41b3881623ba0d1c07f00f201f44059152832710340c1c01512350606202894082cf1cb42bc85750aee019456e87ab1f4d051600a8b70816b02d45778234824304840a281670182102c0c0416782ce03040d4886d106a102c186854d04d6005410a80f51451059e00a8183018206a44368835003a051420781930aea068c07a81670d3628b20d1c0c1035221b441a840b003a1cdc35a41938182102c0bb8183035221ac7a3840f061a293451481b3256e00dc46141838182102c0a28181861a425c0a5c5d903250516207830d01820054205819d029604a40a2414b8b9e2922090c0150182103c186812102524c5a090c015024105162e78a2a82430c34573410d8a26147404f8290820b4f6c09040b1834605da03ac085010e03440699516804f460c2b980b114c6050408281b5021a01d42218201004e09d419190950db9009e0588105004615cc531858d004e05040da810d00ea110c89392351fde052c26c80651e7e2fec3609192821b008c01380b102aa15cc531858d020a05040da92350e960434a3f8f9f029501d60a281051f8e02c42b98a6300ea16340a081b509a60604011829b0701060624f86c11a8505160118fc7018244fc01380b10ae6298c2c68105028206d491a829b16f22fea086c0230ae61d2c79081450719041601385730b1a3f1c0588a6300ea05540118105164251fc23c84510e96267a082c023004e48d405885730b1a05540a08a631f4e04344c49215068e1fe4082410d8e961bf42b980b114c605040118027246a3e9c2c68fc700ea04342d69009213e449c37a8180821b1d2c37e85730162298c0a08027246a3e9c2c68fc700ea043406e823f0dea3e4c8938181a1c209f400987f313ce054e6af84b31e5904362b980b114c6050401392351f4e04347e79267014642fc071410d804e008c08690451f26093a086c74b0dfa15cc0588a630282008c01392351f4e16347e380750b2e054c2db8f6b0b6204347c941538dfa15cc0588a630282008c01392351f4e3fbc2c68fc700ea165c7c08f730fe20436909851f21c24ff413e801306da0d5c3f989e7057e110c7238d5f1c3e3c547598d0910d1009e2b9858d028202c45318fc700463fbc54680272132016c8658427283239ca013c5730b1a3f1c53180750282009c23c8451170a1cac3a5834304961b042db85391095039605183e5256101d67c8807501f2080206fc10b07c902c61b6918301be07d40fc80230162111a06fd18303f20db4195918303f20db40a9815503ea05040418ec901c635d415882c90596341c06f81cb05e203948c181f91d92020c0a08d7505960b24249810d08ea49fa086c083230605040fc8ec91aea124c06682cb05920f9423340e5828215cc9b7810d01ca157206fc023071a0c2c06580db01be15947f186771095054e8c1815503ea07e40a08153010640c40c0844101c60cac1978f4b04fe0a4c17982b105920b2c2ae810d1a0e03847f180dd0f8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4010806e81771cfc05d41db812e02745078383085a45f473881cf206102fe05f817683671b940d941c9aa1605820dad18108f60a2c13c8b6524a906ce4248883123106a601c87f9169e06520cec1810c9239c20c8c3891fbd048e2e98122831f1dcc0488a9282ff2bec88840b5848e032446790bf012e038c05a417d802a28c20bac2191542168454f4169819e034c3124049822201220b2d119168504962ac803082071b9c355863507460444020907b024a415c56f887316e6210c3b587bf1c36390c29180f70205058e30394b482bb1cc41ba921b0b2504765728ae68223044400e905d0fa9044608e8023003a41740ae85d90222190499880150355057600e82090e7241742ec8ce482471764018411d803a4174887411199be0484598400180020d02084c00128cd040e0008628820300043c140c780023fc205fc5591e5102e6a698194816f00545d140af9822023e00a8d6680ff0a1440e407d99aa176465f4079a3c213c203bcac9158a1b94566406d802a040c0368a0100ee01e42ba840d080a2714106807b9b1a24fc595407980da288c03b89f7144a28545059205144d01de00a810300ee01e4543407780ee0dfa03cc077143601b42418a25144e288c00a80bd01222d54173883e80ef01b408490d104e501b600a8103045e00540818a8700da286c00a810300420442036ca270002289400a81031142226c205840d080a27444e2820d05f22bd462c826b00be06541a08a1480bf0be48954051873201540ac8119078e10dc14290991451001e26f80c70dad000600380510002017c4cd80c1035226ca02fc00700a2000402f905d1365017e00a891300a2242414288e8800f014400080070d7a1d4a003c0510e6e001c00a891e800f014439b873d1252101402887391302334c02887371289000643688470002001c028899b134e03d449e802f880a08a2003c01510da201448988e900fe01e420688c121a225444c585510a090006000886d000e017c02880c110d63d1c40287e900ee01fc03c802f124a26644d0873d00f624dc17c808f00da104451c80a312fe454c4a4406d8eb23a2c036407b80f601f41bc408f917a0054206890e80db1b84a698980805f001c436805f10d63d1c4028077002a01b4370802f106e23d448f81f311ee050c0e488fa805f01b4017800710da017c402807f00f2101404790d1049a00844c191531299023e6c992030dc221cc3b5805100ee050c4f48107011e38c43d3840d0e22154c457406f85f2050c10b406d805e001c436805f0fd201b4037402f80a2001c00a886d00be21ac7a3872f0c8619044d681b313023a2c20883fd0d5a399c1428123008e00ba037c01500f601f441b88f5123e394c1bc88f680db21b4402807f00f210140369153015e103403740afa1a209348b2894c80df22fc72988aa80db260c72980d680bf01440608847100a01fc03c807d0d96268400a891f132a454c4ac90d1081a2322003c86d000e211c03e807f0d960054479840b123d001e00388e7002a405a017c013005e4bac4b1402f80fe01ec40f915112f220dc0d9840d00da22fa003c07b00a20304436881f00fe001c4728643005e0054009810f119a2354202840d22a22344452806d11b100be436881f00f601fc01788d911e645cc470402f90d63d1c4368805005e234c8ad88e0805f190c0288ae1017e1b841a991fb00da00bc9c088f2800f102c00a886d103e201403d807f00f2103c20388a911ee06748a988fb04be247c8b9890480030144037812110da211c0379157103e01ec03f81750002001c01b94e912f245444b1802712de260a003c86d106a01bc0fa884722ae014400e881f100a01dc03d807f00f206cc0038405015e009c4a2892f01ae37c48a9893100be24aa057c40500a224b4034c5cf01ad001e436884700de455c41a81f50366001c48080510b9e05da003c86d106a01bc0fa8051003a21ac7a388730ed6207c402807b00fe01e4013891f120605dc6f891532726241447d817f13010006436883500de211c8ab817503ea06d41ef886d00de211c8ab8175023a20d40fa805100f6001c11c8001015e01a405c83210646040405b854c820301ec03f8e332272382205cc07b00fa38ac89c8dfe816f08e4000850d0a1e026c05080af00ee07ec67885911c02270417986d509be0a4494a817c815f014403f807d1bb23774190832319e215342868b0680d305940c8806905d63fa469740699fd23482000c07b00f200046c591391b0606440c78d0f1b220404a3b945a800f21b4037884722ae05d441a81f5074621cc3b580af000e02dc05c8079031a057489c80691b0605a43ce876706da0d846d0406986da0574028801d00fe01f42f781df03b6160c03481f903c21c347688eb51126058a0fcc07f00fa467407f8ebb036617e417985391d0d01a60ed802903be160c4ce8051003a01fc03e80691d763bfc78083230d0252a42a686d113e901a60ed81df0b06267489c8051003a01f444981631d823b0c34083b729ee01a20b1c051064633c40b141e180a201fc03e87111d7a3bec37083231126058e2a68ffb0365057603d807f00f201f47198e2b1b1633c4127411d90da01bc08e80550445047641a81f5108e455c0b181f9046a0f7c0ae811d036b00dc488415d82ba058601185c8823b01dc11e8cf100a2) (ReplayFast.packedGroup 6 0x21b462d82e3108e497431994b081e731f4018860718f611246d140df88fa428205fc023017e33742e38c98817f170409a8ca8811f06c463c8023194e170466d4043811e33bc64885bb196e0774021408f802a2f02021c40d00862b3203ec6850d1e1cca02ec6b90179012e42388350c6e285c92b4041825e29ac0988a44807b18ec08888730ed60e8c7b286e32002401c128804101ee00f2024cb3916822ccc0818b44807b0ba43e44013802600f406f828500b900f600980490096037c03e803d2a063d0416694111a66163a01ec449009200f400980df059a0fac0f3855d017e3c1203ec01304f2037a024c01301be0a14024805d807a26e2024c0df009254744198049007a037c82d805c8093004c06f80490cca01f404740bf802a02fc20686a313f22ad2047c4490aba004c00a80df050a0fac78280bf0816270a03ec55d01be004c024866508f2023ca81807d050a0fac92a8859096a06ec7c1407daa0611e49aa95030cca11e4331827907d63d0425a873309a63e4c34c853d22f5012602485770b1901262ae808f0026037c0249187027a353c44882790d7e4a0a024c03d2346037c3d3855d002a1874024813500fa089a047c0130516037a03ec0f3095d01260ba840d171900f606f803d0092004c142878c807b037c01e8049002600540878e210cca4c9c24084792a0643240a0808f0bba074403e410f8d5a037a01ec0df0d5a01243c6801526a2043c00a8449009200f439e84050ea6102c439876b01220474578904d15f9043e00a92688093037c42980490d7e042623d951d037e001c0da84e30f8903ce6a892928093037c00a90d10122232a009c0df00260124091810f0cde547456940f1823a06ac934936b1a99012606f80150092190c08780f10ba63912078c643021e004ca8181431439012606f81f70091011e02780472131012606f89091d8e174c02488730ed60e7400a80f1024a1c42078d04b0389037e07880df0182102c2ec8b2681e303c40608015117503c606080f1008644fa078c0c101e2176466f40f18182129c2ae80c101e2176466d40f186da030418686ff227e07940c6824507d6111c72d8ed3082203cc43e8f49041e1bac11b87db06c1037e00a81fa8173175409b40b78dca20da057c1db08b9024e2088a56811f09e47a092850b2246340c5925480fb190c13891fb024e2162005c0150016082200bc36d002a07240db80a3048a03c4a36400b8016005c202820a802f005c005807d12ee5454060407d802e0054005807d012602bc047836d016e112482e886d106a02e406086f108460f7c07d838328da17243a78fbb05e206f4135828302c206240af8215245231a483c8895188102e6005807d016e112482e886b1e8e02bc047801701263304661931319720adc01385cf18cd02de057808f06da005c005807d012603d417c8cc1197248fc61f80b720ba21cc3b5879b198902de07a8cc10d623312047c017002a002c04780f50e2902be00b800b015e002c66980c1002e02dc661844917ae25d403e830d198a41744358f4710e61dac39b91a703e24dd49c6841b0832042205bc093224a002c66980c1002e005438a40af802a334c0608714811f024404940178016024c00a81510016024c356840b0bb22c72005c08f002e331c00a8ba10016310c66885530d7211bc13580b7012601f43e38ccf15ea4f3a047c00b1886005c663846f016e00545d084051822334435c8553040e264ca75835b01123d2c66786e500f9005e00a80b70016310c0498d690042333c6688cbd0aaa0a1401c8e6703520654044884d108e204c42b8509200211945ff400b99a2002c663809321a202da005c00b106a023c60880af0d7202e423286570cbe18cc135801713e62c8a05cc0af011e304404982191646028c95880df1e9502be0478c11012601f4667801f8d7207e200bc26d003d002e35c80af10ae024c00b800b014602da00fc0151741002e05c821b012601f44be919f0a32333c0059249003e0bfc059936e803f01f404980b90436467c66792490a32002c22e8b230caa25f404f871306b602cc074801f26de1cbc36086fb0db1002e04980cb04460a5432883892646002a111cfb7048e073c93882048437119403e854b1ec24dd438887b5199e1b848a281948173024c43280b6816708fc843409f8dc21b9c05c40178126215c03e821b0032005c00d848b15de027c30b80590a9602cc0e591490a361c4481386e10dce517405c421b8126220442b865500fa25f410d8091104209dc1c893550822100474581cf032a1b6c37087590e86334c5ec421b80fa25f404980a3017a333c17c8f4b04ee0d6c9aa871322fa1b841874219802a4f1a10bc3eb0701024e00a8093081a08265d081fb8bb205da049caab03f608641048a33035a2a8c10b8093154d085e51981fb155201f452f873d11620c3436181f10dca11246d18b510ea6086c20c88730ed604249ba41fb8432082401b8aa71556085c0fd807c843310148404217822221ac7a3886d108e0e0c10b8aa301ea01f455391ed19a62a9210bc11110da211c2068b9b01ea1bc403e883705c6189c0e2420994de10345b041fb946604444358f4710da211c1c191ed00722a942068b9c83f302f404841f585e64f8419541f3851a0e7a0f0c37d22ba100420881c118d5077e095907880df)) (q (ReplayFast.packedGroup 6 0x15341358b34803300f4022826b127600b401e803300321ca439880c10e5a0cb404e8f41054609a200cc03d002e00cc016802f018215d4394803f0032014a022c0c1022221b441a801d166a00a201fc085057100be2ba85770e5a02040b3402d8066005c01e8655005a1534013802f01820db407d85c9048a1634121814928da43840ff85072902014c09793d8805f00f449d802d818200a4135801d173e0442014c033002e00f401786b70182044443688350fbe011484b804b005200b4029826b0cbe48a4627821508ca253c3a6815d007d014e1b68161030e51b2016c02900960114060811110da20d401786b70066005c01e85770aea15e41b6802d01f618440cf402d84d635d4914894e805303040198045007a014c3948575003300b40148025003205841ef827500e609147e580fb03c5014e01980170caa43842c6404b807a03044ed8033008a00f400b807502ce03d4060865506da05841ef835f048a16347e582430a0e52040978fe2808b0304088886d106a00bc35b80170a9a09ac9148045080a103453480f51509011600a80170a9a09ac060811110da20d4523821501ea236a01fcb6f0e6500be00b802f007e06b42a6801d022209ac4368835245203d4629403f8066005c01e80271876170c625402f802e00bc5fc4033818200cc088886d103220d400e8045007e08ec239843f0d2e04ac38c839328d6018a01fc03f002e00f402580fb1ae1012e00b801d022221b441a8033008a09ac91485cf18910116019803f01ea01a201fc033002a0fb42e680b0806700cc00b8c35007e2fc42028144807f30e40818c310e6e0444437803d070606cc6198a0f0126513a019c11110da211c0858033007e0114643863729d2002c71e82e30de101160858033008a53a40054045821600cc01f838307da04444368847103e20d400e803d061a014c0258969191618dc92b84cf1c7a011423582e30f9610042b8885e80970444439876b10da0074081804b19a631fa029c10b0066014c01fc383007a5454088886d103e20d400e917d015e043c0e0811d04d6002c26685ed0cb100ce090801502160794088886b1e8e21cc3b5886d100a007401e830d15aa00cc2aa934b1b4a1b8419c8127171623fc5ae873726ee182c41b9145099a454c28183af007e02343bb8101082e18341894127822221cc3b5801d002a2b5401e810b00664d2c6d283390dc2155409081e510da20141868405180e4ddc6009145099a454c70e8502824300545c1801515aa040c918410b802a391400e8017022221b441a854d04d648a400a80f515220852029c11110da007400b94ed08e220d4914892329d9005e091803d02420304088886d003a005c23281fd29d901060859002802f00f409080c1024e048400b80c1022221b400e803d0082400c91f826b05e2077c2254041807a048406095150082005c088886d003a04d4135844b02562a3c8c88593229215e40508052826b00f409080c12a2a0cbc19480a105ea317a093c12706421bc2093c51b20a21472085d06305ea037c958810b01c9037e23a80de82430104060803d002e101409080c1022221b42e98041002e211c41a801d007a3004603873704563922090c02302690106020803d050603044ed801d022221b400b826b29da1194225812b106a03d432c86330242028c0fa90788243030400e811110da005ca76847108ca112c0958405081a39244568590808300f4060836d200604840b08040824300f41b6832905e6400c0608d6f01ea01d42f7936f000a030400b838f16be29d40818a7c8093073c0e98a188083005c1c780c1003a00f402483c5138e101444b89c101ea0102024c017009203be20694e28093005c060811110da0074225826b080a00f42e7840d01f629aa020c0410419005e00a80c1022221b441a801d007a19541b6922d0092028c801826b042a197c07a8465249a005a024c015007a030400e8111139221b441a8049106e085444b826b01f61c82024c0c1002a00f400e8111139204e41b683df10ea20bc4358f4701ea1c8408180490822111c11980ef055619243fd918b145a087c00587350c62181c95b870d1da903be5b3840914a50126088886b1e8e007456f8fd91dba1b84093403d8242030400a803d0092334ca464049802a00f4060811110da01240908b49108e40cc9d982e30de25232024c121007a00545a080f5291900f609080c10caa03bc01e804902a2334c57e403d8242030400e811110e61dac077803d02961c4409b86e5167e334c0a1403d82420304088886d106a007432a8671236600f4024414b826e10140a54151880a04da0a5c1210182156406b8cd3165103be09b80f5029603bc202855901ad052e09080c10206050e2028b0281df030408888730ed6007438886e102421c5c19c80f5026e09bc06083df024204444398803003a0e8c3a682ab0c92003c353829d091a1efc3ec836101de132c23284710aae17642e3911d162d04de00a814a8263263c005412f83a2068c7d34127863a002a092cbeb17ce48145e740bf802a2ecc12480bf19ba049401385cd18f5049665485c119b904762278106821f074c17c83ff18b2290463240f38146002c05981d300e23fbc893936f087a137482340bf966e00549e5408f8b0a023c1c180bf006231f437280f3001631ec08885c30de2) (q (ReplayFast.packedGroup 6 0x52d4032819503f61734370810b228a1eac84a40018002017601e800b011e05dc05c805d008900f6047806f028600f40bb805d80e6061a01ec06f0286023c01c80bf008a00f402e81bc807b01140378143011e00e405f801f013601bc0a1808f031205dc01e914f016a076405e814b24ce1d2c2bd90bf0bf2180c070874302220e0c0b28a6103ee028406190eb0a3503860478039063202fa05ec177007202fc04787410c120c6205ad14f0f9a27540d7403d82ee00f401c80bf011e13344f18845110a251c0a580b513464b84301938d022102d626e84e1031207ba04dc06f028600f40478039017e06240ca86b90136011405e83cb037a22147dc81770c061824954814b24ce15ec4d185f903ae133427090bf095a09ac061409b89ca17540de902d200a484a01ec08f0dc21b9c01e8dd3032901be0c484f901da01bc0de817701361b8401e94d31ec60bcc8a284ed09d602d4070936f029608fc0e6861f03fe3e9c0a085bb021502d62758fef112602d2076c143007202fc04781950dce07ea000c143007202fc000803d03f501be0a1806f013700e40fd80be80df1b84a27803c8073071401c81e90136023c0378195008a18ec373814302ce052c2f3800b035222147dc860301da16f408540ed850a03b48b591fd099a154c7fb41a9908619f20b3c0450352059c00541a9850a06540a1857b04121334595817703620db473387f903523cfc688884705b6215c35493768413490442688131cce2b440bb41e9837a05dc9af80272699059e0b3817681370714047818902ee059c005935f29fa07a404d8d3302df176c036407382ee01cc30186070c12002c2f9814a80e707140bb807304220822039c17704164d340138073081205ba105c1c502ee02fc2ac86b9031206fc0e4803702221d0c2b3809f060228f2090c407024108264518194831f00540c741ed80e602e4204804502df0004090416782de02e402286430bc2062486880650b9a042c0b38bfb0b1905be039816f0812048205cc0b9030f1734085416f800201140b781b1022105be303938d1102211c0d440b9a40a050c30385590b82052c01181110e860b0418c86a9172e2b0405f4001838a0be4000808f013e00dc08887430172002c06a8649020e13340f688810eae181c0bb40d586da134413582f90ff202fc0ca80d502dd00060c482f9061a061c01080bf18b22bd40bb805f011e09ac000819483db023c40f80b9001645540a581ed004e042c78d817683db207c40281890172002c17c807302ee45cc0e081ed22fa0ffc03891530e5e109c0a18e7123964dba05cc5d5017107ee35c855311ae215c402846f132609ac1b68d03065d007617c84d11ce22bd400e8aaf072d044e333810f8d7202fa05cc20908ba24ec08784d105f202e4738801c817307ec04480b9017e19240898194841301d4087820904d602e405f81fb22ca1b844c9420980ea0be4397864f080207646ba41fda96246fc8d341fb83fa07ea076c02b01d9081e09b80c10c12251c8db815b0dc2513c02241fd881a04ba0fdc015028507e636084a11e5d07de2c092a483df07640f7409b89c2541c23a916b01363dcc9cf41f587160f9a0f8c63705c638f203dc04508de0af4005857500f507be0eb8d75217e030a092c0390329004e0098124817f004c05f40438026010a04fc013013d06a600981a8831f004c0c74077802601da036c01300d9079e009825283c7004c3b840e78026039a0efc01304810656009819482b7004c0ad41db80261f8a0e8c0131405072600987728387004c46e41bf80262a4a0dec013144106ee00993ea836f004c4f341b580263f0a0d6c013075106ae00987f28347004c61640d9802603620cfc013267d062e00989568313004c48e41878026245a0bec013118d05d600989b082e7004c4db4161802632ca0aec013181905460098ca08297004c5ca4149802630da0a2c013179d050e0098b7a8273004c61e41378026315209ac013189904be0098a88824f004c5644123802628fa090c01316d904460098b568217004c5c4410380262d1a080c013165d03d60098b4a81e3004c47840eb802633aa065c0131a1503060098c56816f004c65b40b1802633ba057c01317dd02ae0098c908127004c602408f80262f02046c01315d902060098bea80ff004c566407380262962034c0131539018e0098a6480a7004c54a404b80263232022c013008a012c67485cd1912009c2e08cb08097004c56280151cd5011600a801325ed00fe0098be717d61b945f7403d80262f0405b81c48067124c26d93f0805f11dc075402d9e86002a00bc5750015004e091802d002e004c356802e8027005c0168123002a004ca8a83df036200dc21186f125c20e0c0f7917f113a20741e68279243e05cc83490c90512464200bc123002600cc0168123002e008c01b808f19b2170c6524033802e005451b802d024600be0948012805b005c017802d02f900be0178033022221cc3b5802d01560dac00a80f0806700b40e1402f8026048a016c123002600b40918023002a005c058802f080a170c5c8402f805a048c01180170b86302a016c3df024601fc14287f90156396487940298c92544c06580db05fe23e200ec371217e31940eb83fe80331ccc73881072786041c17c92f8802f005c01480c1003a044443688350032) (ReplayFast.packedGroup 6 0x5e0098091002e064400c820103fe187c85693551f4e1004016811702da297403680f9086e0a7a00cc23f0c71005e08281870371004e009810b002e028c09d922d01e5005e01080bf0032011431b80130216005c03892e11fde025c18a801f082200c40e681b90c0605a42b48731020a03b46df840100b60b8c0f98eab00020ddc01f4031803e004c08580711fde025c0438c650a7e04c4787401f80320114009810b002e4cbc1fe87310372002c02f84cd0c064bbc0ca40198026042c17c870907fe021c0ce81808027006400f80450062004c00c801701d600e49708080807304dc2678607004202fc31b874300f61c8c1ba924507fa209420888871fa100c60098019007205d405940138032004c0518039027648b40594013802e006401080bf007601143728013026a133c31f89e302a22124013880d10360a1c0188d27280609ac0958393231e0002009c0450dca008405f86370c0e48140208139004e05242b5801305c6145438d804d0289004e30383ff080210441ba83831b7e1d0c0094041a40a15b43a082071102211c4319305296100ee00c801f85f245f403a83ff0e5e060a00cc017004202fc04181c10396073c00c80eb06da007c09a8041008a0be457a805d1e96316404f803b1aea39c436e81830f9e0bec22c81d301d2111c0a88eeb07d602d2020c637059e1b94267819f2756010a00fc01906da005c0758021017e00e4020923f008a00c417181b508e2055a00cc021017e005c0e08019002a000402480450c6e0274051801f05ea530421d80e2803f008405f80170382006400a80010092011431b809d010628f400f86070102012c3a183770ad63efc8fc409d808a181c009874306ee01ec90286e5271a0bec4408139103e009c8fc814880f704dc267911b017a15ac0b080270095012600c80170c0e072c0e082f900924154a2084cd0dc245cc41288870eae00440ca8c5901490126041805d0305006601080bf0032012441188450de200dc0f8404980320704041801722e60124266811d0089006600b86070382020c00c802700f604e41038f991f9101ee3788295147900660e08017004202fc00c8039008a173400f804a80330e0c303814923f2208c4128845110e056c3a6807b008a192400c407b826e086431391bf0eb90126267917322aa4de40a88043804e00c200bc07b0092010c04e80b102e601c47f78097016e017c00b85bb0155017e0388fef012e017c0dc800b250e40e49c583b90a7e192c1008c65159e0ffc395951906421a9c15f8446812f03840a1800a80f7012402180c10452008405f807b008a18dc26792e1015e00540008377012e009c05581d10ad64e9c407880d10365184693409783b202dc0f38a4280f7012404e82f901720ffa024c09d02e6072c02482f90c9202947388097217e0caa024c10b0382010c06080cb0162008405f80450092009c03d80b68093030405581d103ad010e0b980a30072005405980df040a010c013950b0b91010e05180430091037e0b980390166073c04e80b1048a10f4123844500da095c91f90030b8a0fe407280b70e9643aa059c0a3002a449c10180711fde04ec122843d069e43b407183fd07ca0e2c06f93f6813b0084059810b013a03040518039224e080c00a81ab0dfa091421e844502ca0ff48f19002813b02cc0858195004202fc27c80cb045207d402281ab013a0b0c266820d03a102ce059804503eb008405f8039018206540588173019608a418181f510ae20d46eb826b15e907d617c81f50e223694370835b0076421201cc2f9014648fc21d8038816702c401086c3016603040d586fd02ca02ac02181bb8ba201b20b2c195004e2bcc0dd81f881670084267809d8d8602fc0ca8635019608a40d583031fed0086010810b044601c47f7814302d202cc29f81b90e62041407683fd0eda016c21d809d065d02ce111810b00e23fbc0a1816926de092c6328df701661cc4397838b07120ffc30f832303724294336414382860594743402180421fe404282850fc9008609280210ce206ac022863b21a20a140d887f91cce0db41718089167606dc36486a9109a089c409929c8453032c2aa80b0844f04dc09a81450582030210ac55d036e085477d422382160734016800b010e1cb422f805b0eda0bf20e6c10b039901064c6804104ea28f210fc0dd019a034c4f841f183e20112091c40b081a048a10dc07f110e1d640de86e1289e01da10cc1370dca0302096c08f025a01fa10acf030bc638d2108c531292d083e1088365017e1ae400a81c503d2009c107421186ca02fc0da86b90b820582107c01503de07120efc1df01e9083600b81b88417103403f4209881603d20fdc40b020107de00a81be83df103409341e98816040a0ecc19f0162181405b41d78ad613d20e9c5e10c45002e2fd800a839b17f400541b98bfe002a0d7c4dd001506a6272800a833b13ac005418983ae002a0c3c4ed001505fe273800a82cf138400541658c32002a0a1c61b001504460ec800a8217074c00541058b02002a076c583001503862bd800a817b1d0430740b9a47a067203cc53500f102d63788104814b48f4052409b8e9610ca037c64302fd019623481b880bb020c227403daa26273201cd32f147100060e2808f007202fc01e800b00ba050c00081bd02ee02e43038555008a)))) (q (q (ReplayFast.packedGroup 6 0x40138017017e001435c81ee800b0054002802100220b2c164806d0032009ca5d844303410046010806d0022176c0ed4011800a447402c8021002e00442ae81b7090e3c1412a86c080434474002801904ea460c09e90e508ca0a0c1b68015004e09ac00b80bf245a45bc32f883510ae00040de840d032604bca71812700ee4d2a00cc015001100160028027002a000400c81ef003f1564077400580320054002840b02ee15640e24019802a15cc2c68019003e1444764800880330064010801507d63c140048017223a084c2b9907106da250c19486c124b209944b54019802a00640de8017004200540118019004a29ec036800900020db47648329086e110c1c98fe90142011c17a8dd100ce4a6a012ca7b00da3a3416a8d39037a1b040048ec9038e10dc22180a1008e392c033929e8033005400c4023802a005c05f80110ae63c1473f80250052009c07386c103861d2c0158ee30046077a015cf0508223faca4788991d7a00ac17786d908760b82015c0451aba068a014c015037a0096782802100da005400b80bf0ae6001c53d86c1004a377c2c98439025a06b423287c7008a3c8403a9354804b001c00a816b004a056402b804f0a39009600b86c10ae6046c08c8f2100fa43cc999402384da0482010c015003f00240008027002e02fc00f840d08de04ba00fc017017e00240de80010d3e103402281270f8e01fa00cc0270011005e8c1829b223a005c0a0801908f219940db8365003e3c1421b923324a9007e4759254802f007c0368019002e11e40288025041e008c2618020804723ac08b8f5b1609005e00c8023003e3e9402a855d036e00540b58159078e046401491111e424afc03782cb002d00a699981bc804b1994028855d036e3c12011c2850031007e2b9801900aa3f1c14d813d223a11e413c828524aa42947c280ad01e2020c0629503031605f40ba8561037201140458553099e370200cc023003e00947d0847b0ffe46040178171032a1c9ca13804523d6180c0148fb1099a0062014cf7301fe399c0c74025804a01b400a80230022085c0df4025803e009400a8023031a0f1c2b9907102b204645098015004606f2012c55d036e0082011c00702aa009c0e440219c1606640cb8d471f22396a00fc01f000e007c08b80110ae6008c0a6911d08f20084a818fa726aa1ea418087b305422aca010c011003e008c0a68021004a191c01440258022007c011911d08f205e40a681a50042045c2b9802501064d5478887b30b5616b44cb84f100f215040d581b702a50096008801f0046447423c814d029e008408b8029004a016c0df4029a23a11e490e808502fa103c1cb80f08047045c9ed90cb213e34fc06d816b02b212040b891990805008608b80112a3a434c8c0909f219a013c37a9336803f008488e847b0902008c1cd801f1f8e06f200fc0112012045c9ed909f02b2032400f4023802240240d38dc7213e032400a801f2229008688e847b09020044459811708f24334010909f1f8e0d740de40218e5600448048573019208940bc8211003f009c92740098012072200cd2ef00fe103404740179dde351c2548ef48023005401181c9004600260df80078006102c10e8011000e00245a98013025217143c6806c8013004c0488009002a01cc04740118006102c008806d002a176c0bb40119f8e000c2058b52801f102c0014007802a052a002c1010ab2040a001c013164a004c04880370202000c3c6816e8007004c0818091006e023408080f10226001c001855901ea181c0e78743001e02fc0b18567032a1b843248029000a00f400c8220801f228c084400980062d4c00981fb16a6004c104801316a607a40098b5326fa001c3038013012200dc0e581c10042489c4128887081617447dc808d00da065463583eb048a066c2088a72800f042c00b4003a5c2004c048801f0322005c0108003019a0024016820103fe187c9278005032a0ab4008803107fa100421d8437006a001c0b690a9206200cc23b86c1156e0b62003c0052196001c393821f072a16da003c06d2196184c002819501ba001c399802b0282190c53c84971fd2003a01ac013012200140108751000e05047874007a0623e9c81d8455000d00c600281950026008439883750e561cbc9aa821f000e0e54232847708ea128405f86350b5e03647ff402d8026008400480dd25c2024400f8191002e07941f6843d048a111422183fd030a1cc4395872f043e1b5c37c8547055a16e40ec8e0d1daa3b9471b9247022a0cdc8364009819a004c04884df09d214d429e924f087a0e447ee90351121000e0098091003e005c01080190402187c004919d0006026407c901308b2114c448400f8fd6003c01a867b2532381a001c191000602a4125838b0219002600980210122007c00c861f0402005c016813f03a60324213822d015200241c8809b0f8900b60098091003e008400c81ff0c3e08040168099006210dc10a80168063004c0108091003e006410081ff0c3e00b407e80c903220ff4223872f07161fd43e280650b920ff40ff80c9040203f422387f50c0100b600980210122007c9b780a9049631940a3838b26aa2c840af82311e1d008603a8090802f005c04380c5019e03440698e870399005e0098091003e005c0ce81cd0372151c73a401fa8ba10041ff872f29f1) (q (ReplayFast.packedGroup 4 0xb8c035800107121cbc97081d501b6004c0dc800b0286133430181e7065e003433680bf07e62114206888500fe01dc3ab401b80360da4844401b803e006c1b6872f005e0074398832907f206e49c5800a80370db400d801f0e620054009803100424dbc053817f004e0c9a010c4d1008a000401180bf06521cc400982e307f206e400584cd23ba0fcc002840d109a049ca71812f004207aa018c01f0e6200bc0b3817b037100be1c5873126aa030c05090bf065a06bc013c3f90371008e397866d07120e2c39887f91cce0fe400681b8803f0054000801303de000401387d3008a004c00f8023017e10340158013000a014c66980630e8606cc4068e628047008c016c40d0057538c2e08068804703843d9401f808a004c0ca863b0e7e008c3598195008a007c8004029832a18ec39f80230dca0fb40d986b9101a20c405d87d7245240043898e1b00c20cd4a7380f70a461f6406387bf08363452013c0010026082a012c2f907f60e241c5944120aa15041ff8075004a009c0c4802901420a42014c0a70036404a013c2f907f60e2ca2090550a820ffc05294911ee206a47d4402585f20fec1c583ff20aa032404a9491030e4d52011c85710aa211c7a381fc8043014c239812e803300540004017800e07da008c149026604ba002c019002a) (ReplayFast.packedGroup 3 0x402282e3036203ec05f826b107e103408f400b808a004c186807f29c6002c00d800d017d006e1c18cd30051002e009802b0026538c03b804500360b8c3fc8045002601dc00d82e3000a014c031807f017e18dc00586070ad607849c6901503d9002e022801300fe05f4005826b017e043c2ac8a348037004c03f80630e8605f400d8845110a1d5c303800b04d60a1405f86b9107d006e3139345024a02fa006c01300ee01fc0be804500360034034401b8de20b8c97081c107060bec4a3800b022222043b68847020a473c9a28194801b00140ee81bb00a5002e00d818901920374125873106da109c1ff82f9008a))) (q (ReplayFast.packedGroup 2 0x513c32486f901120094083841118ca133410d91cb1026454c008401d802610341b680130006002c007807f05f2027c00680630e860cac268802504d6104474940138246003e00780130037101404985cd01ad003e1c7800f0391000e00a81c503c610342058003024d003666986f1006e06ac1868003002a) (q (ReplayFast.packedGroup 1 0x17040ae4007802a005c0008007000600140164003802a002400c801b00260034007840d00c601fc3a1800300160be400e94e302fa0e3c1b680d50656) (ReplayFast.packedGroup 0 0x7002a07240018007002a0014000840501ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34097 : (runProg 6 (evenMask 217) (s34097,get4 s34097 0) p34097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s34097 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4866 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5547,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),(R Z7238 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z901 84),(R Z5005 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1758,(R Z5780 u120 120),Z1758,Z1758⟩,⟨Z2640,(R Z7528 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z365 71),Z4275,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1067,(R Z5233 u124 124),Z1067,Z1067⟩,⟨Z1937,(R (R Z5866 u120 120) u124 124),Z1937,Z1937⟩,⟨(R Z2874 u120 120),(R Z7758 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z535,(R Z4655 u112 112),Z535,Z535⟩,⟨(R u121 Z1271 121),(R Z5375 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z6900,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z739 71),(R Z4897 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1579,(R Z5578 u120 120),Z1579,Z1579⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7297 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩⟩,⟨⟨Z292,(R Z4044 u124 124),Z292,Z292⟩,⟨(R u84 Z944 84),(R Z5029 u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1817,(R (R Z5800 u112 112) u124 124),Z1817,Z1817⟩,⟨Z2660,(R Z7595 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z427 65),(R Z4342 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1105,(R Z5289 u120 120),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z6754 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z7810,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4691 u127 127),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5395 u124 124),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2226,(R Z6982 u28 28),Z2226,Z2226⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z790 96),(R Z4936 u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5728,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 Z2535 121),Z7377,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4111 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1006 84),(R Z5048 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u36 Z1834 36),Z5823,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z7650 u28 28),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z473,(R Z4415 u124 124),Z473,Z473⟩,⟨(R u7 Z1146 7),(R Z5307 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6832,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3030 57)⟩,⟨⟨Z599,Z4747,Z599,Z599⟩,⟨Z1379,(R (R Z5417 u124 124) u127 127),Z1379,Z1379⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7022,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z851 65),(R Z4959 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z5759 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,(R Z7452 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z333 71),(R Z4227 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1022 84),(R Z5205 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1902,(R (R Z5844 u112 112) u120 120),Z1902,Z1902⟩,⟨Z2825,Z7725,Z2825,Z2825⟩⟩,⟨⟨Z491,(R Z4564 u112 112),Z491,Z491⟩,⟨(R (R Z1203 u20 20) u32 32),Z5332,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6881,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3319⟩,⟨⟨Z650,(R Z4798 u127 127),Z650,Z650⟩,⟨(R u96 Z1426 96),(R Z5497 u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2295,(R Z7135 u28 28),Z2295,Z2295⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z707 7),Z4878,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5552 u112 112),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2407,(R Z7251 u28 28),Z2407,Z2407⟩⟩,⟨⟨Z247,Z3898,Z247,Z247⟩,⟨(R u84 Z905 84),(R Z5010 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1762 u100 100),(R Z5784 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2645,Z7547,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z369 71),(R Z4286 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1074,(R Z5266 u124 124),Z1074,Z1074⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5871 u124 124) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2884,(R Z7766 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z544,(R (R Z4662 u112 112) u120 120),Z544,Z544⟩,⟨(R u121 Z1279 121),(R Z5380 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6920,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z746 71),Z4921,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 Z1584 96),(R (R Z5584 u120 120) u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u44 Z2459 44),Z7325,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z296,Z4059,Z296,Z296⟩,⟨(R u84 Z950 84),(R Z5033 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1822 36),(R Z5805 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2666,Z7610,Z2666,Z2666⟩⟩,⟨⟨Z436,(R Z4367 u127 127),Z436,Z436⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5293 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),Z6759,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7824,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z577,(R Z4715 u124 124),Z577,Z577⟩,⟨Z1361,(R Z5399 u112 112),Z1361,Z1361⟩,⟨Z2233,(R Z6993 u28 28),Z2233,Z2233⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z801 96),Z4942,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u1 Z1663 1),(R Z5734 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z7404,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4119 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1010 84),(R (R Z5054 u120 120) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5827 u127 127),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7668,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z479,Z4531,Z479,Z479⟩,⟨(R u71 Z1161 71),(R (R Z5311 u120 120) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,(R Z6846 u28 28),Z2024,Z2024⟩,(R u57 Z3034 57)⟩,⟨⟨Z625,Z4768,Z625,Z625⟩,⟨Z1386,(R Z5428 u120 120),Z1386,Z1386⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7051,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z859,Z4968,Z859,Z859⟩,⟨(R u36 Z1714 36),Z5764,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7468,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4243 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1038,(R Z5215 u112 112),Z1038,Z1038⟩,⟨Z1909,(R (R Z5848 u112 112) u124 124),Z1909,Z1909⟩,⟨Z2833,(R Z7740 u28 28),Z2833,Z2833⟩⟩,⟨⟨Z514,(R Z4585 u127 127),Z514,Z514⟩,⟨(R u96 Z1210 96),Z5336,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,Z6887,Z2083,Z2083⟩,Z3328⟩,⟨⟨Z654,Z4817,Z654,Z654⟩,⟨(R u84 Z1434 84),(R Z5505 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7164,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z716 7),(R Z4885 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5564 u124 124),Z1553,Z1553⟩,⟨Z2415,(R Z7256 u28 28),Z2415,Z2415⟩⟩,⟨⟨Z270,Z3996,Z270,Z270⟩,⟨Z909,Z5017,Z909,Z909⟩,⟨Z1791,(R (R Z5788 u124 124) u127 127),Z1791,Z1791⟩,⟨Z2649,(R Z7578 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z389 1),Z4299,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1078 30),Z5273,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1963,Z6724,Z1963,Z1963⟩,⟨(R (R Z2899 u54 54) u64 64),Z7777,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4667 u112 112) u124 124),Z548,Z548⟩,⟨(R u30 Z1293 30),Z5384,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6936 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3413⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z754,Z4927,Z754,Z754⟩,⟨(R Z1605 u127 127),Z5712,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7355 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4089,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z998 84),(R Z5037 u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5812 u124 124),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2671,Z7625,Z2671,Z2671⟩⟩,⟨⟨Z456,Z4391,Z456,Z456⟩,⟨Z1129,(R (R Z5297 u112 112) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z6772,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z7834,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z584,(R (R Z4724 u120 120) u124 124),Z584,Z584⟩,⟨Z1369,(R Z5405 u120 120),Z1369,Z1369⟩,⟨(R Z2237 u108 108),(R Z6998 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z817 1),Z4946,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R Z5745 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),(R Z7424 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4199,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1014 84),Z5194,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1883,(R (R Z5835 u120 120) u124 124),Z1883,Z1883⟩,⟨Z2758,(R Z7691 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z483,(R Z4543 u120 120),Z483,Z483⟩,⟨(R u71 Z1169 71),(R Z5320 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2041 36),Z6860,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨Z632,(R Z4782 u124 124),Z632,Z632⟩,⟨Z1390,(R Z5466 u112 112),Z1390,Z1390⟩,⟨(R u44 Z2255 44),Z7077,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3525⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3861,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z887 u20 20),(R Z4972 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1726 36),(R Z5770 u112 112),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2613,Z7494,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),(R Z4248 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1051,Z5224,Z1051,Z1051⟩,⟨Z1920,(R Z5854 u120 120),Z1920,Z1920⟩,⟨Z2839,(R Z7746 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z519,(R Z4614 u124 124),Z519,Z519⟩,⟨(R u96 Z1222 96),Z5363,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2102 57),(R Z6891 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3353⟩,⟨⟨(R u30 Z664 30),Z4849,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1461,Z5532,Z1461,Z1461⟩,⟨Z2332,Z7197,Z2332,Z2332⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z723 7),(R Z4891 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1571,(R (R Z5569 u112 112) u120 120),Z1571,Z1571⟩,⟨Z2438,Z7278,Z2438,Z2438⟩⟩,⟨⟨Z288,Z4036,Z288,Z288⟩,⟨(R Z938 u20 20),Z5021,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1813 u100 100),(R Z5796 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2656,(R Z7590 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z418 65),(R Z4306 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1087 30),(R Z5283 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6749,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2939 57),Z7800,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u44 Z555 44),Z4679,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1328,(R Z5390 u112 112),Z1328,Z1328⟩,⟨(R u44 Z2194 44),Z6964,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z780,Z4932,Z780,Z780⟩,⟨(R u96 Z1640 96),(R Z5716 u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 Z2516 57),(R Z7360 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4095 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1002 84),(R (R Z5041 u112 112) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1830 36),(R Z5817 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2678 36),Z7641,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z467,Z4407,Z467,Z467⟩,⟨(R u7 Z1139 7),Z5303,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z6801,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z7848,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z595 u108 108),Z4734,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1375,(R Z5411 u127 127),Z1375,Z1375⟩,⟨Z2241,Z7016,Z2241,Z2241⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z843 65),(R Z4950 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5754 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7446 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z4223,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1018 84),(R Z5201 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1897,(R Z5839 u112 112),Z1897,Z1897⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7696 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z487,(R Z4551 u127 127),Z487,Z487⟩,⟨(R u71 Z1175 71),(R Z5326 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2047 36),Z6867,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z644,(R Z4792 u112 112),Z644,Z644⟩,⟨(R u96 Z1421 96),(R Z5486 u124 124),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z7108 u28 28),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z894 84),(R Z4976 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,(R Z5776 u120 120),Z1746,Z1746⟩,⟨Z2630,Z7515,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z361 71),Z4260,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1058,Z5229,Z1058,Z1058⟩,⟨Z1924,(R (R Z5860 u120 120) u124 124),Z1924,Z1924⟩,⟨Z2863,(R Z7753 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z526,Z4635,Z526,Z526⟩,⟨(R u57 Z1248 57),(R Z5370 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z6895,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373⟩,⟨⟨Z683,Z4860,Z683,Z683⟩,⟨Z1490,(R Z5539 u120 120),Z1490,Z1490⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7217 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z4867 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1499 u125 125),(R Z5548 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,Z7241,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z902 84),Z5007,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1759 u100 100),(R Z5781 u124 124),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2642,(R Z7529 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z366 71),Z4279,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1070,(R Z5234 u127 127),Z1070,Z1070⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5867 u120 120) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7760 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z538,(R Z4659 u112 112),Z538,Z538⟩,⟨(R u121 Z1274 121),Z5377,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z6907 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z740 71),(R Z4899 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 Z1580 96),(R Z5579 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7300,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨Z293,(R Z4048 u127 127),Z293,Z293⟩,⟨(R u84 Z945 84),Z5030,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1819 36),(R (R Z5801 u112 112) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2661,(R Z7596 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z428 65),(R Z4344 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1108,(R Z5290 u124 124),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z6755,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),Z7815,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z573,(R Z4703 u124 124),Z573,Z573⟩,⟨Z1341,(R Z5396 u127 127),Z1341,Z1341⟩,⟨Z2228,Z6985,Z2228,Z2228⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z795,Z4937,Z795,Z795⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5730 u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 Z2538 121),Z7378,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4114 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1007 84),(R Z5049 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5824,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2719,(R Z7651 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z476,(R Z4416 u124 124),Z476,Z476⟩,⟨(R u7 Z1148 7),(R Z5308 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R Z6840 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3031 57)⟩,⟨⟨Z609,(R Z4748 u120 120),Z609,Z609⟩,⟨Z1381,Z5420,Z1381,Z1381⟩,⟨(R u44 Z2248 44),Z7029,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z853 65),(R Z4963 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,(R Z5760 u127 127),Z1706,Z1706⟩,⟨Z2596,Z7454,Z2596,Z2596⟩⟩,⟨⟨Z334,(R Z4228 u112 112),Z334,Z334⟩,⟨Z1023,(R Z5206 u124 124),Z1023,Z1023⟩,⟨Z1903,(R (R Z5845 u112 112) u124 124),Z1903,Z1903⟩,⟨Z2826,(R Z7736 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z492,Z4575,Z492,Z492⟩,⟨(R Z1205 u20 20),(R Z5333 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6884,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3321⟩,⟨⟨Z651,Z4803,Z651,Z651⟩,⟨(R u84 Z1428 84),(R Z5501 u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2310,(R Z7136 u28 28),Z2310,Z2310⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z710 7),(R Z4881 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5553,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2409,(R Z7252 u28 28),Z2409,Z2409⟩⟩,⟨⟨Z267,Z3931,Z267,Z267⟩,⟨(R u84 Z906 84),(R Z5011 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1764 u100 100),(R Z5785 u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2646,Z7550,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z370 71),(R Z4287 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1075,(R Z5267 u127 127),Z1075,Z1075⟩,⟨Z1951,(R (R (R Z5872 u120 120) u124 124) u127 127),Z1951,Z1951⟩,⟨Z2885,(R Z7767 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z545,(R (R Z4663 u112 112) u120 120),Z545,Z545⟩,⟨(R u121 Z1280 121),(R Z5381 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R Z6922 u28 28),Z2171,Z2171⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z748 71),Z4922,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 Z1585 96),(R (R Z5585 u120 120) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u44 Z2461 44),(R Z7333 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨Z297,Z4067,Z297,Z297⟩,⟨(R u84 Z952 84),(R Z5034 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5806 u127 127),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2667,Z7612,Z2667,Z2667⟩⟩,⟨⟨Z440,Z4379,Z440,Z440⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5294 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z6762,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7825,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z578,(R Z4716 u124 124),Z578,Z578⟩,⟨(R Z1363 u28 28),(R (R Z5400 u112 112) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2234,(R Z6994 u28 28),Z2234,Z2234⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z806 u112 112),Z4943,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u1 Z1666 1),(R (R Z5735 u112 112) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z7406,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4120 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1011 84),(R (R Z5055 u120 120) u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u36 Z1841 36),(R Z5830 u124 124),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7671,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z480,Z4532,Z480,Z480⟩,⟨(R u71 Z1163 71),(R (R Z5312 u124 124) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z6847 u28 28),Z2030,Z2030⟩,(R u121 Z3058 121)⟩,⟨⟨Z628,Z4774,Z628,Z628⟩,⟨Z1387,(R Z5430 u127 127),Z1387,Z1387⟩,⟨(R u44 Z2252 44),(R Z7058 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z864,Z4969,Z864,Z864⟩,⟨Z1718,(R Z5766 u124 124),Z1718,Z1718⟩,⟨(R Z2610 u122 122),Z7469,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4244 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1044,(R Z5219 u120 120),Z1044,Z1044⟩,⟨Z1911,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1911,Z1911⟩,⟨Z2834,(R Z7741 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z515,(R Z4594 u112 112),Z515,Z515⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5337 u120 120),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u57 Z2089 57),Z6888,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3335⟩,⟨⟨Z657,(R Z4819 u112 112),Z657,Z657⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R Z5506 u120 120) u124 124),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7181,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z719 7),(R (R Z4886 u112 112) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1566,(R Z5566 u112 112),Z1566,Z1566⟩,⟨Z2423,Z7267,Z2423,Z2423⟩⟩,⟨⟨Z272,(R Z4022 u112 112),Z272,Z272⟩,⟨Z910,(R Z5018 u120 120),Z910,Z910⟩,⟨Z1802,Z5790,Z1802,Z1802⟩,⟨Z2651,Z7581,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z392 1),(R Z4303 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1079,(R Z5275 u124 124),Z1079,Z1079⟩,⟨(R (R Z1971 u110 110) u118 118),Z6741,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7780,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4668 u112 112) u124 124),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u30 Z1305 30),(R Z5387 u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6939,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z758,Z4929,Z758,Z758⟩,⟨(R u96 Z1637 96),Z5713,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2507,(R Z7356 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z305 7),Z4092,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z999 84),(R Z5038 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5814 u120 120) u124 124),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u36 Z2672 36),Z7626,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z459,Z4392,Z459,Z459⟩,⟨(R u7 Z1132 7),Z5299,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z6783 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7835,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z589,(R (R Z4727 u120 120) u127 127),Z589,Z589⟩,⟨Z1370,(R Z5406 u124 124),Z1370,Z1370⟩,⟨(R Z2238 u108 108),(R Z6999 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z819 1),Z4947,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1692 65),(R Z5747 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,Z7427,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z326 71),Z4211,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1015 84),Z5197,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1893,(R (R Z5836 u120 120) u127 127),Z1893,Z1893⟩,⟨Z2761,(R Z7692 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z484,(R Z4544 u120 120),Z484,Z484⟩,⟨(R u71 Z1171 71),Z5323,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2042 36),Z6861,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z635,Z4785,Z635,Z635⟩,⟨Z1391,(R Z5471 u124 124),Z1391,Z1391⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7080,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3528⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3862,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z889,Z4973,Z889,Z889⟩,⟨Z1729,(R (R Z5771 u112 112) u120 120),Z1729,Z1729⟩,⟨Z2619,(R Z7502 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z342 7),(R Z4251 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1053,Z5225,Z1053,Z1053⟩,⟨Z1921,(R Z5855 u124 124),Z1921,Z1921⟩,⟨Z2848,(R Z7747 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z522,(R Z4615 u124 124),Z522,Z522⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5365,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u121 Z2112 121),Z6892,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3355⟩,⟨⟨(R u30 Z669 30),(R Z4852 u112 112),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1473 u61 61),(R Z5535 u112 112),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2334,Z7200,Z2334,Z2334⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z725 7),(R Z4892 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1572,(R (R Z5570 u112 112) u124 124),Z1572,Z1572⟩,⟨Z2440,Z7284,Z2440,Z2440⟩⟩,⟨⟨Z289,(R Z4041 u124 124),Z289,Z289⟩,⟨(R Z940 u20 20),(R Z5022 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1814 u100 100),(R Z5797 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2657,(R Z7591 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z421 65),(R Z4307 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1088,(R Z5284 u127 127),Z1088,Z1088⟩,⟨(R (R Z1975 u110 110) u118 118),Z6750,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),Z7801,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z557,(R Z4683 u120 120),Z557,Z557⟩,⟨(R (R Z1336 u94 94) u122 122),Z5391,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u44 Z2196 44),(R Z6972 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z783 u32 32),Z4933,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5722 u120 120),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 Z2518 57),(R Z7361 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4096 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1003 84),Z5042,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u36 Z1831 36),(R (R Z5820 u112 112) u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2680 36),(R Z7646 u28 28),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z469,Z4408,Z469,Z469⟩,⟨(R u7 Z1141 7),(R Z5304 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R Z6808 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z596 u108 108),Z4735,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1376,(R Z5413 u124 124),Z1376,Z1376⟩,⟨(R u44 Z2243 44),Z7017,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R u65 Z845 65),(R Z4951 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5755,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u58 58),(R Z7448 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z4224,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1019 84),Z5202,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1898,(R (R Z5840 u112 112) u120 120),Z1898,Z1898⟩,⟨(R (R Z2769 u118 118) u125 125),Z7698,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z488,(R Z4561 u112 112),Z488,Z488⟩,⟨Z1182,Z5329,Z1182,Z1182⟩,⟨Z2054,Z6875,Z2054,Z2054⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z646,Z4795,Z646,Z646⟩,⟨(R u84 Z1422 84),(R (R Z5491 u112 112) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z7118 u28 28),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z895,(R Z4977 u124 124),Z895,Z895⟩,⟨Z1755,(R Z5777 u124 124),Z1755,Z1755⟩,⟨Z2632,Z7520,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),Z4271,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1060,Z5230,Z1060,Z1060⟩,⟨Z1925,(R (R Z5861 u120 120) u127 127),Z1925,Z1925⟩,⟨Z2864,(R Z7754 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z529,(R Z4643 u124 124),Z529,Z529⟩,⟨(R u121 Z1265 121),(R Z5371 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),Z6896,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3375⟩,⟨⟨Z689,(R Z4861 u112 112),Z689,Z689⟩,⟨(R (R Z1495 u94 94) u125 125),Z5542,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7220,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z4869 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5549 u124 124),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2402,Z7243,Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3884,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z903 84),Z5008,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1760 u100 100),(R Z5782 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2643,(R Z7530 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z367 71),Z4283,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1072,(R Z5261 u112 112),Z1072,Z1072⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5868 u124 124) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7761 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z540,(R Z4660 u112 112),Z540,Z540⟩,⟨(R u121 Z1276 121),Z5378,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z6910,Z2136,Z2136⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z742 71),(R (R Z4901 u120 120) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1581 96),(R Z5581 u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7313,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩⟩,⟨⟨Z294,Z4055,Z294,Z294⟩,⟨(R u84 Z947 84),Z5031,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5803,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2663,Z7598,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z430 65),Z4347,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1114,(R Z5291 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z6756,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7817,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z574,(R Z4704 u124 124),Z574,Z574⟩,⟨Z1355,(R Z5397 u112 112),Z1355,Z1355⟩,⟨Z2230,Z6990,Z2230,Z2230⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z796 96),Z4938,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5732 u112 112),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u121 Z2541 121),Z7381,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4115 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1008 84),(R Z5052 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5825 u120 120),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2735,Z7665,Z2735,Z2735⟩⟩,⟨⟨Z477,(R Z4419 u127 127),Z477,Z477⟩,⟨(R u7 Z1149 7),(R Z5309 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z6841 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z620,(R Z4749 u124 124),Z620,Z620⟩,⟨Z1384,(R Z5424 u112 112),Z1384,Z1384⟩,⟨(R u44 Z2249 44),(R Z7043 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z854 65),(R Z4964 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R Z5761 u112 112),Z1712,Z1712⟩,⟨Z2602,Z7461,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z335 7),Z4231,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1030,(R Z5207 u127 127),Z1030,Z1030⟩,⟨Z1905,(R (R Z5846 u112 112) u127 127),Z1905,Z1905⟩,⟨Z2827,(R Z7738 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z493,(R Z4582 u124 124),Z493,Z493⟩,⟨(R Z1206 u32 32),Z5334,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6885,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3323⟩,⟨⟨Z652,(R Z4811 u124 124),Z652,Z652⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5502 u127 127),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2313,Z7140,Z2313,Z2313⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z713 7),(R Z4883 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5557 u124 124),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2411,(R Z7254 u28 28),Z2411,Z2411⟩⟩,⟨⟨Z268,(R Z3947 u112 112),Z268,Z268⟩,⟨Z907,Z5012,Z907,Z907⟩,⟨Z1765,(R (R Z5786 u120 120) u124 124),Z1765,Z1765⟩,⟨Z2647,Z7559,Z2647,Z2647⟩⟩,⟨⟨Z386,(R Z4288 u112 112),Z386,Z386⟩,⟨Z1076,Z5268,Z1076,Z1076⟩,⟨Z1954,Z6713,Z1954,Z1954⟩,⟨Z2888,(R Z7768 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z546,(R (R Z4664 u112 112) u120 120),Z546,Z546⟩,⟨Z1282,Z5382,Z1282,Z1282⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6925,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z749 71),Z4923,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1590,(R (R Z5586 u124 124) u127 127),Z1590,Z1590⟩,⟨Z2463,(R Z7343 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z298,Z4068,Z298,Z298⟩,⟨Z969,(R Z5035 u127 127),Z969,Z969⟩,⟨(R u36 Z1824 36),(R Z5808 u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2668,Z7613,Z2668,Z2668⟩⟩,⟨⟨Z452,Z4383,Z452,Z452⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5295 u112 112) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),Z6763,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z7826,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z580,(R Z4719 u127 127),Z580,Z580⟩,⟨(R Z1364 u28 28),(R (R Z5401 u112 112) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2235,(R Z6995 u28 28),Z2235,Z2235⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z811,Z4944,Z811,Z811⟩,⟨(R u1 Z1672 1),(R (R Z5736 u112 112) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z7413 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4191,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1012 84),(R (R Z5056 u124 124) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1871,(R Z5831 u127 127),Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),Z7680,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z481,Z4539,Z481,Z481⟩,⟨(R u71 Z1165 71),Z5313,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2035 36),Z6856,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u121 Z3059 121)⟩,⟨⟨Z629,Z4775,Z629,Z629⟩,⟨Z1388,(R Z5457 u112 112),Z1388,Z1388⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7072 u28 28),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3522⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3859,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z882,Z4970,Z882,Z882⟩,⟨(R u36 Z1723 36),(R Z5768 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7472,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4246 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1046,(R Z5220 u124 124),Z1046,Z1046⟩,⟨Z1914,(R (R (R Z5851 u112 112) u120 120) u127 127),Z1914,Z1914⟩,⟨Z2836,(R Z7742 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z517,(R Z4596 u112 112),Z517,Z517⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5338 u124 124),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u57 Z2095 57),Z6889,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3351⟩,⟨⟨(R u30 Z660 30),(R Z4823 u120 120),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1447,(R (R Z5507 u120 120) u127 127),Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7192 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z720 7),(R (R Z4887 u112 112) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1568,(R Z5567 u112 112),Z1568,Z1568⟩,⟨Z2426,Z7273,Z2426,Z2426⟩⟩,⟨⟨Z285,(R Z4024 u112 112),Z285,Z285⟩,⟨Z915,(R Z5019 u124 124),Z915,Z915⟩,⟨Z1805,(R Z5793 u120 120),Z1805,Z1805⟩,⟨Z2652,(R Z7588 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z398 1),(R Z4304 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1081 30),(R Z5276 u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z1972 u110 110),Z6743,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7790,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z551,(R (R Z4671 u112 112) u127 127),Z551,Z551⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5388 u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6957,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z771,(R Z4930 u112 112),Z771,Z771⟩,⟨(R u96 Z1638 96),(R Z5714 u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 Z2509 57),(R Z7357 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4093 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1000 84),(R (R Z5039 u112 112) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u36 Z1828 36),(R (R Z5815 u120 120) u127 127),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2674 36),(R Z7633 u28 28),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z461,(R Z4396 u112 112),Z461,Z461⟩,⟨(R u7 Z1135 7),(R Z5300 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z6786,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z7846,Z3018,Z3018⟩⟩,⟨⟨Z593,(R (R Z4731 u124 124) u127 127),Z593,Z593⟩,⟨Z1372,(R Z5409 u120 120),Z1372,Z1372⟩,⟨(R Z2239 u108 108),(R Z7000 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z823 1),Z4948,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R (R Z5750 u120 120) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z7437,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z327 71),Z4215,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1016 84),Z5198,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1894,(R (R Z5837 u124 124) u127 127),Z1894,Z1894⟩,⟨Z2764,(R Z7694 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z485,(R Z4547 u124 124),Z485,Z485⟩,⟨(R u71 Z1172 71),(R Z5324 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,Z6864,Z2044,Z2044⟩,Z3231⟩,⟨⟨Z637,Z4789,Z637,Z637⟩,⟨Z1392,(R Z5479 u124 124),Z1392,Z1392⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z7097 u28 28),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3545⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3863,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z891 84),Z4974,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1743,(R (R Z5772 u112 112) u124 124),Z1743,Z1743⟩,⟨Z2620,Z7505,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z343 7),Z4255,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1054,Z5227,Z1054,Z1054⟩,⟨Z1922,(R Z5856 u127 127),Z1922,Z1922⟩,⟨Z2850,(R Z7749 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z523,Z4625,Z523,Z523⟩,⟨Z1235,(R Z5366 u112 112),Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z6893,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3357⟩,⟨⟨Z679,(R Z4856 u120 120),Z679,Z679⟩,⟨Z1484,Z5537,Z1484,Z1484⟩,⟨Z2336,Z7208,Z2336,Z2336⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z733 71),(R Z4895 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1574 u32 32),(R (R Z5571 u112 112) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7285,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩⟩,⟨⟨Z290,(R Z4042 u124 124),Z290,Z290⟩,⟨(R Z942 u20 20),(R Z5027 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1815 u100 100),(R Z5798 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2658,(R Z7592 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),(R Z4308 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1099 u54 54),(R Z5285 u112 112),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6751,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),Z7806,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u44 Z559 44),(R Z4684 u120 120),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5392,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u44 Z2198 44),Z6975,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z784 u32 32),(R Z4934 u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5723 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 Z2524 57),Z7369,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4099,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1004 84),(R Z5044 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z5821 u112 112) u124 124),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u36 Z2683 36),(R Z7647 u28 28),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z470,(R Z4411 u120 120),Z470,Z470⟩,⟨(R u7 Z1143 7),(R Z5305 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z6811,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z597 u108 108),Z4737,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1377,(R (R Z5415 u120 120) u124 124),Z1377,Z1377⟩,⟨(R u44 (R u36 Z2244 36) 44),Z7019,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),Z4955,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),Z5757,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7450 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4225 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1020 84),Z5203,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1899,(R (R Z5841 u112 112) u124 124),Z1899,Z1899⟩,⟨(R (R Z2770 u118 118) u125 125),Z7713,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z489,(R Z4562 u112 112),Z489,Z489⟩,⟨Z1186,Z5330,Z1186,Z1186⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6876,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z647,(R Z4796 u120 120),Z647,Z647⟩,⟨Z1423,(R (R Z5492 u112 112) u124 124),Z1423,Z1423⟩,⟨(R u44 Z2261 44),(R Z7131 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z897,(R Z4978 u127 127),Z897,Z897⟩,⟨Z1756,(R Z5778 u127 127),Z1756,Z1756⟩,⟨Z2634,(R Z7522 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z363 71),Z4272,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1062,Z5231,Z1062,Z1062⟩,⟨Z1928,(R (R Z5862 u124 124) u127 127),Z1928,Z1928⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7756 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z531,(R Z4644 u124 124),Z531,Z531⟩,⟨(R u121 Z1268 121),(R Z5372 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6898,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3376⟩,⟨⟨(R Z699 u94 94),Z4864,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5544 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7222,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z705,(R Z4874 u124 124),Z705,Z705⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5550 u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2404,(R Z7250 u28 28),Z2404,Z2404⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z904 84),(R Z5009 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1761 u100 100),(R Z5783 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2644,Z7532,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z368 71),(R Z4285 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1073,(R Z5265 u120 120),Z1073,Z1073⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5869 u120 120) u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2877 u127 127),(R Z7762 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z541,(R (R Z4661 u112 112) u120 120),Z541,Z541⟩,⟨(R u121 Z1277 121),(R Z5379 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2151 44),Z6912,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3752,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z745 71),(R (R Z4903 u124 124) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1582 96),(R Z5582 u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2453 u127 127),(R Z7322 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z295,Z4056,Z295,Z295⟩,⟨(R u84 Z948 84),Z5032,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1821 36),(R Z5804 u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2665,Z7605,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),(R Z4363 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1123 u94 94),(R Z5292 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),Z6757,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z7821,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z575,(R Z4711 u120 120),Z575,Z575⟩,⟨Z1358,(R Z5398 u112 112),Z1358,Z1358⟩,⟨Z2232,(R Z6992 u28 28),Z2232,Z2232⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z798 96),Z4941,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5733 u112 112),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u121 Z2542 121),Z7391,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4116 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1009 84),(R Z5053 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u36 Z1837 36),(R Z5826 u124 124),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7667,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z478,(R Z4420 u127 127),Z478,Z478⟩,⟨(R u71 Z1158 71),(R (R Z5310 u120 120) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z6843 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z621,(R Z4750 u127 127),Z621,Z621⟩,⟨Z1385,Z5427,Z1385,Z1385⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7048,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3839,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z856 65),(R Z4965 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1713 36),Z5762,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7463,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4239,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1032,Z5208,Z1032,Z1032⟩,⟨Z1908,(R (R Z5847 u112 112) u120 120),Z1908,Z1908⟩,⟨Z2830,(R Z7739 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z503,(R Z4583 u124 124),Z503,Z503⟩,⟨(R (R Z1207 u20 20) u32 32),Z5335,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6886,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3326⟩,⟨⟨Z653,Z4816,Z653,Z653⟩,⟨(R u96 Z1432 96),(R Z5504 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7153,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3674,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z714 7),(R Z4884 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5563 u120 120),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2413,(R Z7255 u28 28),Z2413,Z2413⟩⟩,⟨⟨Z269,Z3984,Z269,Z269⟩,⟨Z908,(R Z5014 u112 112),Z908,Z908⟩,⟨(R u36 Z1773 36),(R (R Z5787 u120 120) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2648,(R Z7568 u28 28),Z2648,Z2648⟩⟩,⟨⟨Z387,Z4291,Z387,Z387⟩,⟨Z1077,(R Z5270 u112 112),Z1077,Z1077⟩,⟨Z1957,(R Z6721 u28 28),Z1957,Z1957⟩,⟨Z2897,Z7776,Z2897,Z2897⟩⟩,⟨⟨Z547,(R (R Z4666 u112 112) u124 124),Z547,Z547⟩,⟨Z1288,(R Z5383 u112 112),Z1288,Z1288⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6931,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z751 71),Z4926,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1591,(R Z5710 u112 112),Z1591,Z1591⟩,⟨(R u44 Z2472 44),Z7346,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u7 Z302 7),Z4079,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z997 84),(R Z5036 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1825 36),(R Z5810 u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2669 36),Z7616,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z453,Z4387,Z453,Z453⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5296 u112 112) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z6769 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z7832,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z583,(R (R Z4723 u120 120) u124 124),Z583,Z583⟩,⟨Z1368,(R (R Z5402 u112 112) u127 127),Z1368,Z1368⟩,⟨(R Z2236 u108 108),(R Z6996 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z814 1),(R Z4945 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1680,Z5743,Z1680,Z1680⟩,⟨(R u121 Z2550 121),Z7416,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4192,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1013 84),Z5193,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1879,(R Z5833 u124 124),Z1879,Z1879⟩,⟨Z2757,(R Z7688 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z482,Z4540,Z482,Z482⟩,⟨(R u71 Z1167 71),Z5316,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2036 36),Z6858,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u121 Z3060 121)⟩,⟨⟨Z631,(R Z4777 u112 112),Z631,Z631⟩,⟨Z1389,(R Z5462 u124 124),Z1389,Z1389⟩,⟨(R u44 Z2254 44),Z7075,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3524⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3860,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z885 u20 20),Z4971,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1724 36),(R Z5769 u112 112),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7491 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4247 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1049,(R Z5221 u127 127),Z1049,Z1049⟩,⟨Z1919,(R (R (R Z5852 u112 112) u124 124) u127 127),Z1919,Z1919⟩,⟨Z2838,(R Z7743 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z518,Z4607,Z518,Z518⟩,⟨(R u84 Z1220 84),(R Z5339 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2097 57),Z6890,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3352⟩,⟨⟨Z663,(R Z4824 u124 124),Z663,Z663⟩,⟨(R u30 Z1450 30),(R (R Z5508 u124 124) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2321 u61 61),Z7195,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z722 7),(R (R Z4888 u112 112) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1569,(R Z5568 u112 112),Z1569,Z1569⟩,⟨Z2427,Z7276,Z2427,Z2427⟩⟩,⟨⟨Z287,Z4028,Z287,Z287⟩,⟨Z917,(R Z5020 u127 127),Z917,Z917⟩,⟨Z1808,(R Z5794 u124 124),Z1808,Z1808⟩,⟨Z2655,(R Z7589 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z415 65),(R Z4305 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1082,(R Z5278 u112 112),Z1082,Z1082⟩,⟨(R Z1973 u118 118),Z6746,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7798,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4672 u112 112) u127 127),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1322,(R Z5389 u127 127),Z1322,Z1322⟩,⟨Z2189,(R Z6961 u28 28),Z2189,Z2189⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z779 u32 32),Z4931,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5715 u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u57 Z2512 57),(R Z7359 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4094 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1001 84),(R (R Z5040 u112 112) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R Z5816 u124 124) u127 127),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2677,Z7636,Z2677,Z2677⟩⟩,⟨⟨Z462,Z4399,Z462,Z462⟩,⟨(R u7 Z1137 7),(R Z5301 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z6791,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),Z7847,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4732 u124 124) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1373,(R Z5410 u124 124),Z1373,Z1373⟩,⟨(R Z2240 u108 108),Z7002,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z840 65),(R Z4949 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R (R Z5752 u124 124) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7439,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z4216,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1017 84),Z5200,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1895,(R Z5838 u112 112),Z1895,Z1895⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7695 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z486,(R Z4548 u124 124),Z486,Z486⟩,⟨(R u71 Z1174 71),(R Z5325 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2045,Z6866,Z2045,Z2045⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z641,Z4790,Z641,Z641⟩,⟨Z1393,Z5482,Z1393,Z1393⟩,⟨(R u44 Z2258 44),Z7102,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3546⟩⟩,⟨⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R u84 Z892 84),Z4975,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1744,(R (R Z5773 u112 112) u127 127),Z1744,Z1744⟩,⟨Z2623,Z7510,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z344 7),Z4259,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1056,(R Z5228 u112 112),Z1056,Z1056⟩,⟨Z1923,(R Z5858 u124 124),Z1923,Z1923⟩,⟨Z2851,(R Z7752 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z525,Z4628,Z525,Z525⟩,⟨(R u57 Z1239 57),Z5368,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z6894,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3372⟩,⟨⟨Z680,(R Z4857 u124 124),Z680,Z680⟩,⟨Z1487,Z5538,Z1487,Z1487⟩,⟨Z2339,Z7210,Z2339,Z2339⟩,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z736 71),(R Z4896 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1577 u32 32),(R Z5574 u120 120),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2449 u112 112),Z7286,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z291,(R Z4043 u124 124),Z291,Z291⟩,⟨Z943,(R Z5028 u127 127),Z943,Z943⟩,⟨(R Z1816 u100 100),(R (R Z5799 u112 112) u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2659,(R Z7594 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z424 65),(R Z4311 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1103,Z5286,Z1103,Z1103⟩,⟨Z1977,Z6753,Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z7809,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4688 u124 124),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5393,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2207,Z6980,Z2207,Z2207⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z787 96),(R Z4935 u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u96 Z1649 96),Z5726,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 Z2525 57),Z7370,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4107,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1005 84),(R Z5045 u124 124),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5822 u112 112) u127 127),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u84 Z2696 84),(R Z7649 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z472,(R Z4412 u120 120),Z472,Z472⟩,⟨(R u7 Z1145 7),(R Z5306 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z6822,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z598 u108 108),(R Z4744 u112 112),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1378,(R (R Z5416 u120 120) u127 127),Z1378,Z1378⟩,⟨(R u44 Z2245 44),Z7020,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3831,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),Z4958,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5758 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7451 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4226 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1021 84),Z5204,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1900,(R (R Z5842 u112 112) u127 127),Z1900,Z1900⟩,⟨(R Z2771 u125 125),Z7716,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z490,(R Z4563 u112 112),Z490,Z490⟩,⟨Z1198,Z5331,Z1198,Z1198⟩,⟨(R (R Z2078 u100 100) u112 112),Z6877,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3317⟩,⟨⟨Z649,(R Z4797 u124 124),Z649,Z649⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z5493 u112 112) u127 127),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z7132 u28 28),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z899,Z5003,Z899,Z899⟩,⟨Z1757,Z5779,Z1757,Z1757⟩,⟨Z2635,(R Z7526 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z364 71),Z4273,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1064,(R Z5232 u120 120),Z1064,Z1064⟩,⟨Z1931,(R Z5864 u124 124),Z1931,Z1931⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7757 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z532,(R Z4651 u112 112),Z532,Z532⟩,⟨(R u121 Z1270 121),Z5373,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6899,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3378⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4865 u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5546,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7228 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34097 ok34097)
