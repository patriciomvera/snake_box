import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s35437 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 90117) (lf 90117)) (node (lf 121506840682645) (lf 954862085505450036) (lf 121506840682645) (lf 121506840682645)) (node (lf 1414164371814563866) (lf 134700107169812) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 128658095751330) (lf 5903633724897170210836) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 684626317392527492) (lf 102263910252602) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1368103) (lf 102260621770810) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 1103490771363348516) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023603) (lf 828750297735561248) (lf 2023603) (lf 2023603))) (node (node (lf 792721505079361672) (lf 7896017195049270280216) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 95119232770189) (lf 123153758814272) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464460) (lf 1130512371275055172) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3195149) (lf 999906875724660804) (lf 3195149) (lf 3195149))) (node (node (lf 963870386017198214) (lf 954848890963263516) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339638579237) (lf 128651317149802) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577650887) (lf 765686708812726280) (lf 16577650887) (lf 16577650887)) (lf 3178809))) (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 6375596059) (lf 837769592960401462) (lf 6375596059) (lf 6375596059)) (node (lf 12684992669) (lf 1103489670912180246) (lf 12684992669) (lf 12684992669)) (node (lf 1630361895557480490) (lf 7231844334202947633172) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017446539126980612) (lf 6845628427) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879637129) (lf 1008908577555562554) (lf 11879637129) (lf 11879637129)) (node (lf 56630687948871) (lf 1130514568285077542) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523800631) (lf 7231952430489609371686) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 954846689523925016) (lf 14161207443) (lf 14161207443)) (node (lf 4228259887) (lf 123153356161096) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1130525565817438282) (lf 16040714443) (lf 16040714443)) (lf 3211543)) (node (node (lf 101715094462613) (lf 837764093523214380) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 1130500272620437512) (lf 1499191) (lf 1499191)) (node (lf 15034138776) (lf 8191246156226359771144) (lf 15034138776) (lf 15034138776)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 123705863905425) (lf 7822338321638029361206) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819316918) (lf 1103490770692259866) (lf 12819316918) (lf 12819316918)) (node (lf 1957999) (lf 6789194535126662774806) (lf 1957999) (lf 1957999))) (node (node (lf 385031) (lf 116557561659476) (lf 385031) (lf 385031)) (node (lf 1400875) (lf 128649974579264) (lf 1400875) (lf 1400875)) (node (lf 1477224663142137864) (lf 1130504673351368752) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1941693) (lf 8781505956480817807402) (lf 1941693) (lf 1941693))) (node (node (lf 99516071190675) (lf 963853891194765336) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 116556286345300) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 5534689829625983565832) (lf 6107619411) (lf 6107619411)) (lf 3211553)) (node (node (lf 32437673631771) (lf 918828888023990316) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015642742935) (lf 1130484879725854732) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 8191020978444014092300) (lf 69825498701915) (lf 69825498701915)) (lf 3375437))) (node (node (node (lf 188423) (lf 94567329103916) (lf 188423) (lf 188423)) (node (lf 12013854883) (lf 1053942375477198902) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 1103492970118201376) (lf 4765294659) (lf 4765294659)) (node (lf 15973843120) (lf 7231844337501482516506) (lf 15973843120) (lf 15973843120))) (node (node (lf 1140957193) (lf 128652189565034) (lf 1140957193) (lf 1140957193)) (node (lf 8633913991695816810634) (lf 116556286296128) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1053955576194228362) (lf 1130512370469748792) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 3227907) (lf 855785089639366712) (lf 3227907) (lf 3227907))) (node (node (lf 47830433718291) (lf 8633913981795782049820) (lf 47830433718291) (lf 47830433718291)) (node (lf 1466419) (lf 1053965465221333082) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 6789095448238279049224) (lf 14295916741) (lf 14295916741)) (lf 3309867)) (node (node (lf 18143888236565) (lf 98960878862388) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524279136281) (lf 1130525561656688652) (lf 66524279136281) (lf 66524279136281)) (node (lf 14967029966) (lf 7305631306099873546252) (lf 14967029966) (lf 14967029966)) (lf 3408215)))) (node (node (node (node (lf 155659) (lf 3539301) (lf 155659) (lf 155659)) (node (lf 6936696433977169445004) (lf 98964502954036) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015911276699) (lf 1130488178931875862) (lf 105015911276699) (lf 105015911276699)) (node (lf 195719848296484) (lf 7305586274501646270484) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 614411) (lf 1053944576715079738) (lf 614411) (lf 614411)) (node (lf 10847144907794593103878) (lf 918836584605384762) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 137999715794980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859763) (lf 7305793446681575456800) (lf 1859763) (lf 1859763))) (node (node (lf 3422724115) (lf 6863008534118911098904) (lf 3422724115) (lf 3422724115)) (node (lf 97318390243469) (lf 8456536128) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1130525565414785092) (lf 5436465227) (lf 5436465227)) (node (lf 3326221) (lf 999910174259544138) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 85769960849436) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363446580124630417428) (lf 1103464381204840456) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804653068487) (lf 7010591485112017682440) (lf 135804653068487) (lf 135804653068487)) (lf 3440955))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 1318945) (lf 837769594705231926) (lf 1318945) (lf 1318945)) (node (lf 69823350956091) (lf 134700241387542) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407411765419) (lf 6789167512429386874900) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293049477) (lf 9060679744) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368201) (lf 102263037837370) (lf 1368201) (lf 1368201)) (node (lf 98531217821735768159698950) (lf 1130534359494672422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577650871) (lf 8191183122324250886182) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 83569729339416) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 8265096220299510841420) (lf 7449468971) (lf 7449468971)) (node (lf 1071978770998051014) (lf 138004682096720) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3326231)) (node (node (lf 10805780631) (lf 8633913990591875072044) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930775) (lf 1130507969201946632) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558297154224275482) (lf 5682263784414951669772) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 810731505138958360) (lf 4630814725) (lf 4630814725)) (node (lf 123156108116112) (lf 918834387998048310) (lf 123156108116112) (lf 123156108116112)) (node (lf 35738356228145) (lf 1130525562596212762) (lf 35738356228145) (lf 35738356228145)) (node (lf 69826438324303) (lf 7231979443291280621590) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81605370723245044590002182) (lf 9060532314) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 963882476215304256) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 1130512369932877872) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523735103) (lf 891806190077001770) (lf 8523735103) (lf 8523735103))) (node (node (lf 117108525703317) (lf 83570937593880) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215908654132681342992) (lf 116556286443604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586579) (lf 6789068426640514777096) (lf 6107586579) (lf 6107586579)) (lf 3178789)) (node (node (lf 50031738740763) (lf 94566053888044) (lf 50031738740763) (lf 50031738740763)) (node (lf 7010591510958326464662) (lf 1130493675819008012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909938767) (lf 675616915288408076) (lf 52232909938767) (lf 52232909938767)) (lf 3211601))) (node (node (node (lf 1237127) (lf 98965375615028) (lf 1237127) (lf 1237127)) (node (lf 8338730055520019054755) (lf 1053942376819408950) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1130525562998865952) (lf 13624713411) (lf 13624713411)) (node (lf 811091) (lf 7305739400187512029210) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 9329164408) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 117654455763008) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 1103503966845255736) (lf 44535388921925) (lf 44535388921925)) (node (lf 3318163) (lf 891813886658396216) (lf 3318163) (lf 3318163))) (node (node (lf 84022336846697872777953286) (lf 954848888547180572) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 8456552538) (lf 3959873587) (lf 3959873587)) (node (lf 14295802005) (lf 7231844327605877866504) (lf 14295802005) (lf 14295802005)) (lf 3178801)) (node (node (lf 1279039888305635348) (lf 98962086821940) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 66524816023577) (lf 1130491477332590612) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510223393) (lf 7231889365801174908940) (lf 6510223393) (lf 6510223393)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3506535) (lf 548883) (lf 548883)) (node (lf 8117414155484147122316) (lf 1053941276905127988) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150619963546) (lf 1130493676490096662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13208400242012121219110) (lf 6789095454835348815892) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1663115) (lf 102263910547514) (lf 1663115) (lf 1663115)) (node (lf 12282290339) (lf 918836587021303866) (lf 12282290339) (lf 12282290339)) (node (lf 954875284410613892) (lf 1130500274633703462) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007221) (lf 765702101975515172) (lf 2007221) (lf 2007221))) (node (node (lf 5570256915) (lf 819738703521300504) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 128650914381888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 134703462613062) (lf 5302214727) (lf 5302214727)) (lf 3260687)) (node (node (lf 31337759301641) (lf 7896017206044386557996) (lf 31337759301641) (lf 31337759301641)) (node (lf 103915996995733) (lf 1130491476527284232) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 7231979435594699227144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211583))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 87045020344130017658339344) (lf 963870381587300406) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 69823216705583) (lf 1130491477735243802) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224444023324234301610) (lf 828743700665794580) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7526974222789667537028) (lf 8456241163) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416491657) (lf 1053944574500454458) (lf 12416491657) (lf 12416491657)) (node (lf 117661570228358) (lf 1130511270018580522) (lf 117661570228358) (lf 117661570228358)) (node (lf 2056379) (lf 7305793449980110340134) (lf 2056379) (lf 2056379))) (node (node (lf 29139004497941) (lf 83570937364504) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 112158239834188) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 5903588682303826657288) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244315)) (node (node (lf 88520954912905) (lf 918828887084367916) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107957927) (lf 1103492968507588616) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 6272559594774731063308) (lf 15101305037) (lf 15101305037)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 810733704162213916) (lf 13221568645) (lf 13221568645)) (node (lf 2885984291) (lf 963870383869182006) (lf 2885984291) (lf 2885984291)) (node (lf 4362592305) (lf 1130494776672829472) (lf 4362592305) (lf 4362592305)) (node (lf 13503584176538181550126) (lf 7453367393773962166294) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695889) (lf 8456454151) (lf 1695889) (lf 1695889)) (node (lf 90068884532267570048622602) (lf 112158239719488) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 138000521101360) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1040481) (lf 828759093828583472) (lf 1040481) (lf 1040481))) (node (node (lf 117110136348821) (lf 810733699129049116) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369129474381430800) (lf 117656200626262) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430134467) (lf 6272568599774962565128) (lf 14430134467) (lf 14430134467)) (lf 3227943)) (node (node (lf 85232590957989897477251082) (lf 819754092523339828) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361651826838) (lf 1130500272888872972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658228184424664121374) (lf 7231817308207136849932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342673))) (node (node (node (lf 40133852209157) (lf 100059853537291) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528894275619) (lf 963872580610555962) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 1130496975964553252) (lf 14161600707) (lf 14161600707)) (node (lf 2023669) (lf 7453376403172240179226) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 702645112806801432) (lf 5436088337) (lf 5436088337)) (node (lf 1351106279510458404) (lf 123151745499200) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495237412451287052) (lf 1103490773108179006) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3514795) (lf 882809985938522174) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279781031942) (lf 85768618377244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 123153356193888) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248672326) (lf 6493992579054663139336) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3375413)) (node (node (lf 88521223397525) (lf 1053941275965259828) (lf 88521223397525) (lf 88521223397525)) (node (lf 101717107974297) (lf 1130500273425743892) (lf 101717107974297) (lf 101717107974297)) (node (lf 1859683) (lf 792710505600253964) (lf 1859683) (lf 1859683)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 4228128799) (lf 7822257256844736544822) (lf 4228128799) (lf 4228128799)) (node (lf 12685107373) (lf 1130500273559961622) (lf 12685107373) (lf 12685107373)) (node (lf 58830516477995) (lf 6272613642368306118676) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 42333143932933) (lf 123154631229504) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416508069) (lf 963872580879171642) (lf 12416508069) (lf 12416508069)) (node (lf 116561924366468) (lf 1103489671985922086) (lf 116561924366468) (lf 116561924366468)) (node (lf 8121147479) (lf 7305793448880598712356) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 837753101628162072) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488437388) (lf 116556286296136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 1130534361642156102) (lf 7449731143) (lf 7449731143)) (lf 3178773)) (node (node (lf 31338296188937) (lf 819749694476828716) (lf 31338296188937) (lf 31338296188937)) (node (lf 9002857885867424759956) (lf 1130494775062216712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239449) (lf 8781505937789120135176) (lf 15101239449) (lf 15101239449)) (lf 3326271))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 87046201075363972785569808) (lf 100062403756086) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 96114251527134608588390430) (lf 1130500273828397082) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15906726061) (lf 6789095455934860443670) (lf 15906726061) (lf 15906726061))) (node (node (lf 253969) (lf 112159514902604) (lf 253969) (lf 253969)) (node (lf 1515697) (lf 102263038083130) (lf 1515697) (lf 1515697)) (node (lf 44535120453641) (lf 138000118448170) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007277) (lf 7231952432688632627242) (lf 2007277) (lf 2007277))) (node (node (lf 46732801187861) (lf 918817894920978456) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 1053954471044661324) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632368042000) (lf 6789032397843495747592) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3440925)) (node (node (lf 12416458905) (lf 94564845617196) (lf 12416458905) (lf 12416458905)) (node (lf 135802102669479) (lf 1103503963624030216) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832738461) (lf 7231790286609372577804) (lf 14832738461) (lf 14832738461)) (lf 3162443))) (node (node (node (lf 11074183301) (lf 85771236081692) (lf 11074183301) (lf 11074183301)) (node (lf 11476967587) (lf 1008906380142968886) (lf 11476967587) (lf 11476967587)) (node (lf 4362543137) (lf 1130504672277626912) (lf 4362543137) (lf 4362543137)) (node (lf 131407344681134) (lf 6272613645666841002010) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1695879) (lf 8053882891) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 1008922871206674496) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206375243971) (lf 1103486374658949176) (lf 129206375243971) (lf 129206375243971)) (node (lf 794689) (lf 882802289357127728) (lf 794689) (lf 794689))) (node (node (lf 7822230218758660702340) (lf 819740902141902876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 117656200724566) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647172) (lf 7305586267904576503816) (lf 186922681647172) (lf 186922681647172)) (lf 3162411)) (node (node (lf 102265051635850) (lf 819754096684089396) (lf 102265051635850) (lf 102265051635850)) (node (lf 31339772813337) (lf 1130512367516958732) (lf 31339772813337) (lf 31339772813337)) (node (lf 123160269340878) (lf 6493974566855176880140) (lf 123160269340878) (lf 123160269340878)) (lf 3473749))) (node (node (node (lf 9740205143286557491204) (lf 1053942377691824182) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148056227) (lf 102261427011642) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 1130504672546062372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2007219) (lf 7305658338692754096160) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 6862999526919656341528) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511147) (lf 123152013983808) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886822541) (lf 138001460625470) (lf 130305886822541) (lf 130305886822541)) (node (lf 3260681) (lf 8781541996272953114686) (lf 3260681) (lf 3260681))) (node (node (lf 118209782145171) (lf 85770363207708) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388627) (lf 128650914381924) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 747672310303211528) (lf 14430134471) (lf 14430134471)) (lf 3506485)) (node (node (lf 86322065875085) (lf 98964100153396) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 1103489670777962516) (lf 1531963) (lf 1531963)) (node (lf 6778806307) (lf 7453313345080875483148) (lf 6778806307) (lf 6778806307)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 103914654638221) (lf 963869284357554228) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414162721943142426) (lf 137998642053140) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 195719848542276) (lf 6272568606372032331796) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 106507) (lf 1008908580441292858) (lf 106507) (lf 106507)) (node (lf 56628540137507) (lf 1053944574500208698) (lf 56628540137507) (lf 56628540137507)) (node (lf 55531042054213) (lf 1130512369127571492) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056403) (lf 7231979448788838760480) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 810731502521712664) (lf 1204243) (lf 1204243)) (node (lf 103915460059277) (lf 6845923392) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 134703328395332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3244301) (lf 909835981749305414) (lf 3244301) (lf 3244301))) (node (node (lf 963870385950048390) (lf 8634040082585348653084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339638464533) (lf 1103458883646619656) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430036119) (lf 7231916385199915925512) (lf 14430036119) (lf 14430036119)) (lf 3277113))) (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 4228112407) (lf 837769593094619190) (lf 4228112407) (lf 4228112407)) (node (lf 851282596235411612) (lf 1103490770423824406) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 130307900137643) (lf 7305631310497920057364) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 81000834017453136196747268) (lf 128649974513671) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450151) (lf 102261427224634) (lf 1450151) (lf 1450151)) (node (lf 98530627489893313900199942) (lf 134701315129382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798679) (lf 7305739406784581795878) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 963853888912883736) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 8053882952) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1130534361910591562) (lf 14966972615) (lf 14966972615)) (lf 3227927)) (node (node (lf 10268893333) (lf 7527109346167288709164) (lf 10268893333) (lf 10268893333)) (node (lf 31339772796967) (lf 1103483072902791176) (lf 31339772796967) (lf 31339772796967)) (node (lf 15034122392) (lf 909801896888844296) (lf 15034122392) (lf 15034122392)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 88521156264080) (lf 7896125297933001785398) (lf 88521156264080) (lf 88521156264080)) (node (lf 12819316910) (lf 1130512368456482842) (lf 12819316910) (lf 12819316910)) (node (lf 69826438324327) (lf 7010591492808599076886) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385055) (lf 117656804851798) (lf 385055) (lf 385055)) (node (lf 32438747504683) (lf 8053653568) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 1130507971886301232) (lf 1663051) (lf 1663051)) (node (lf 1810621) (lf 7305793452179133595690) (lf 1810621) (lf 1810621))) (node (node (lf 99516339626131) (lf 83570937511960) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 1008922871475208276) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 5682263782215928414216) (lf 5839151171) (lf 5839151171)) (lf 3244321)) (node (node (lf 32437539397651) (lf 918828890037256236) (lf 32437539397651) (lf 32437539397651)) (node (lf 135802505322663) (lf 1130485979237498892) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034719) (lf 8781316788803793485836) (lf 53332690034719) (lf 53332690034719)) (lf 3457357))) (node (node (node (lf 319495) (lf 918833289358835764) (lf 319495) (lf 319495)) (node (lf 15235080355) (lf 100063612026934) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 1130514567882424352) (lf 5033730115) (lf 5033730115)) (node (lf 974947) (lf 7305631313796454940698) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 128652189614186) (lf 2214731789) (lf 2214731789)) (node (lf 8633913990596238000266) (lf 116556688949312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1053954476615417994) (lf 1130514569493037112) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3252619) (lf 7305793459875714990136) (lf 3252619) (lf 3252619))) (node (node (lf 30238650343447) (lf 837755300651417628) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 123153758814298) (lf 3691421747) (lf 3691421747)) (node (lf 14295916693) (lf 7453178234893030866952) (lf 14295916693) (lf 14295916693)) (lf 3375405)) (node (node (lf 18143888236557) (lf 918833285130879028) (lf 18143888236557) (lf 18143888236557)) (node (lf 35737953542169) (lf 1130534357749841932) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843297) (lf 738667310071709708) (lf 1843297) (lf 1843297)) (lf 3424599)))) (node (node (node (node (lf 286731) (lf 3359079) (lf 286731) (lf 286731)) (node (lf 8117288054694580748428) (lf 1008905280631341108) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015911211163) (lf 1103469879702585366) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029808365639) (lf 675621313334919188) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155211) (lf 102262634921995) (lf 1155211) (lf 1155211)) (node (lf 10847144912192639614982) (lf 918836585410691130) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289283) (lf 1130525563267301412) (lf 117111747289283) (lf 117111747289283)) (node (lf 1728691) (lf 882793493264105504) (lf 1728691) (lf 1728691))) (node (node (lf 5570207763) (lf 819738699360550936) (lf 5570207763) (lf 5570207763)) (node (lf 103915460010125) (lf 128649974825024) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 1130534361507938372) (lf 5436465223) (lf 5436465223)) (lf 3162383)) (node (node (lf 31337759301653) (lf 1053928081826037788) (lf 31337759301653) (lf 31337759301653)) (node (lf 1387137825643986964) (lf 1130485978969063432) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976533143) (lf 7231952413996934955016) (lf 122609976533143) (lf 122609976533143)) (lf 3473723))) (node (node (node (lf 1597579) (lf 3506547) (lf 1597579) (lf 1597579)) (node (lf 35736342732825) (lf 100060390490166) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823350956087) (lf 137998776270870) (lf 69823350956087) (lf 69823350956087)) (node (lf 129207851638955) (lf 6789194534027151147028) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112710479093893) (lf 8053587979) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589989) (lf 1008908579568877626) (lf 12416589989) (lf 12416589989)) (node (lf 963883583311200390) (lf 1130500274902138922) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577642678) (lf 8781478932684030279718) (lf 16577642678) (lf 16577642678))) (node (node (lf 15944596496403) (lf 83570937298968) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228243495) (lf 954875279242330188) (lf 4228243495) (lf 4228243495)) (node (lf 44535523156041) (lf 1130534363252768862) (lf 44535523156041) (lf 44535523156041)) (lf 3490073)) (node (node (lf 101715094462601) (lf 837764096744439852) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772698647) (lf 1103489669972656136) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224209946) (lf 5903624713299868942348) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 954846693215076376) (lf 9463472261) (lf 9463472261)) (node (lf 123156108083344) (lf 954863184614424630) (lf 123156108083344) (lf 123156108083344)) (node (lf 35738356228129) (lf 1130534358689366042) (lf 35738356228129) (lf 35738356228129)) (node (lf 69826438291535) (lf 7305766419586253045782) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 6845841419) (lf 1187979) (lf 1187979)) (node (lf 58827831861283) (lf 112156226453568) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979607107) (lf 1103492971191943216) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523604031) (lf 7010591507102250238000) (lf 8523604031) (lf 8523604031))) (node (node (lf 99516071190661) (lf 83570937610264) (lf 99516071190661) (lf 99516071190661)) (node (lf 1369129474381430828) (lf 1053958869091172436) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 7010429355525432049672) (lf 14430150867) (lf 14430150867)) (lf 3195173)) (node (node (lf 50031738707987) (lf 1053936878858616876) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925158) (lf 1130494775330652172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451415) (lf 6272586616372495335436) (lf 69825364451415) (lf 69825364451415)) (lf 3244369))) (node (node (node (lf 1368199) (lf 837769590141796359) (lf 1368199) (lf 1368199)) (node (lf 1351717) (lf 100064014827574) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1130534359092019232) (lf 14161584323) (lf 14161584323)) (node (lf 811059) (lf 7453313352777456877594) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 6641530511643681980440) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 1053959967663112256) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 1130525564609478712) (lf 44535388921869) (lf 44535388921869)) (node (lf 3326211) (lf 909828285167910968) (lf 3326211) (lf 3326211))) (node (node (lf 84023517438318590189256710) (lf 963856087936139292) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840787) (lf 128650914381914) (lf 3959840787) (lf 3959840787)) (node (lf 9003002017000365523092) (lf 7305631303900850290696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211569)) (node (node (lf 1279039888305635340) (lf 1008905279020466228) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11511056563710617616408) (lf 1130493676355878932) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101321377) (lf 7453250294686092181516) (lf 15101321377) (lf 15101321377)) (lf 3440987)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 8117414157133615890572) (lf 98964503199796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224218816401005428890) (lf 1130494776001740822) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13208400238163494748198) (lf 7010456383720266088468) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1155085) (lf 4832362507) (lf 1155085) (lf 1155085)) (node (lf 12282355879) (lf 8634031091878768312378) (lf 12282355879) (lf 12282355879)) (node (lf 112163408068740) (lf 1103483074916057126) (lf 112163408068740) (lf 112163408068740)) (node (lf 2023543) (lf 792723699739787300) (lf 2023543) (lf 2023543))) (node (node (lf 82814444134824463330082835) (lf 837753097870065688) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707655931444491223180) (lf 128651317035072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 138001997496390) (lf 6375989323) (lf 6375989323)) (lf 3293455)) (node (node (lf 18143619751945) (lf 8633886968994110799916) (lf 18143619751945) (lf 18143619751945)) (node (lf 99517816152213) (lf 1103472077786349576) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101255893) (lf 7305766411889671651336) (lf 15101255893) (lf 15101255893)) (lf 3244351))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87046200935750735069642768) (lf 100061598449718) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216705567) (lf 1130493676758532122) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224435015574619766954) (lf 7231979442191768993812) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7527046280383705464964) (lf 9329164352) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515685) (lf 102263037935674) (lf 1515685) (lf 1515685)) (node (lf 963883583311200390) (lf 1130512369530224682) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2056429) (lf 882796791798988838) (lf 2056429) (lf 2056429))) (node (node (lf 46731190542357) (lf 83571340017688) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 112158642487372) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 6051162634893771505672) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3277083)) (node (node (lf 10805780629) (lf 954857684640202796) (lf 10805780629) (lf 10805780629)) (node (lf 105015777091751) (lf 1130514566271811592) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 6493920523659648335884) (lf 15101304989) (lf 15101304989)) (lf 3408201))) (node (node (node (lf 10000375941) (lf 85771235622940) (lf 10000375941) (lf 10000375941)) (node (lf 2886000675) (lf 963870384271835190) (lf 2886000675) (lf 2886000675)) (node (lf 4362592289) (lf 1130496975696117792) (lf 4362592289) (lf 4362592289)) (node (lf 110621361574202983892762670) (lf 882787995705966614) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433739) (lf 9060728922) (lf 1433739) (lf 1433739)) (node (lf 90068884532267569981440010) (lf 112158642372672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 1103503966308384816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1040449) (lf 7231979457584931782704) (lf 1040449) (lf 1040449))) (node (node (lf 117110136283269) (lf 810733702887145500) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 8634085150467459645526) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 6789077433839769534472) (lf 14430134419) (lf 14430134419)) (lf 3260711)) (node (node (lf 85232590957989897410068490) (lf 7822239241346715402292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 1130504670935449612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424395685918) (lf 7305604284502109274124) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375445))) (node (node (node (lf 9739988966106397196292) (lf 100064886784054) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894341157) (lf 102260621705274) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 1103478676735262756) (lf 15235342531) (lf 15235342531)) (node (lf 2056437) (lf 909811792493494298) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 702645113209454616) (lf 5436219409) (lf 5436219409)) (node (lf 1351104630041640972) (lf 6845841472) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 1130512370872401982) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178761) (lf 8781532989073698357310) (lf 3178761) (lf 3178761))) (node (node (lf 100615582834835) (lf 85768752594972) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 1053965466160939104) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 6789149491433807593480) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391797)) (node (node (lf 88521223397517) (lf 98964100087860) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416639129) (lf 1103483073708097556) (lf 12416639129) (lf 12416639129)) (node (lf 6913040483) (lf 7010591487311040937996) (lf 6913040483) (lf 6913040483)) (lf 3162463)))) (node (node (node (node (lf 1335429) (lf 3506539) (lf 1335429) (lf 1335429)) (node (lf 6375612447) (lf 7896044233139708969014) (lf 6375612447) (lf 6375612447)) (node (lf 12685107357) (lf 1103483073842315286) (lf 12685107357) (lf 12685107357)) (node (lf 1630363545429098570) (lf 6493974571253223391252) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 42334217805837) (lf 6711410695) (lf 42334217805837) (lf 42334217805837)) (node (lf 11208532105) (lf 8634040099078023069754) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 1130511269750145062) (lf 1630279) (lf 1630279)) (node (lf 8121147447) (lf 6789167522324991524902) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 837753102030815256) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 117655797940296) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 134703731048522) (lf 7449862223) (lf 7449862223)) (lf 3195157)) (node (node (lf 10330428900450345598984) (lf 8633895976193365557292) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9002839869819446395028) (lf 1103475376321282056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034138836) (lf 7453367386077380771848) (lf 15034138836) (lf 15034138836)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 88521223381137) (lf 1053942375476887606) (lf 88521223381137) (lf 88521223381137)) (node (lf 96114251522628260181950494) (lf 1130504671874973722) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1941709) (lf 6789122477532624715798) (lf 1941709) (lf 1941709))) (node (node (lf 385041) (lf 112158239719435) (lf 385041) (lf 385041)) (node (lf 1450121) (lf 117653516124224) (lf 1450121) (lf 1450121)) (node (lf 44535120437257) (lf 1130525563669954602) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007261) (lf 7305739408983605051434) (lf 2007261) (lf 2007261))) (node (node (lf 46732801122309) (lf 954846691940007960) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819226795) (lf 112158642733132) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 7231754255613330292744) (lf 1728595) (lf 1728595)) (lf 3490077)) (node (node (lf 12416393353) (lf 1053936877918748716) (lf 12416393353) (lf 12416393353)) (node (lf 105015642841255) (lf 1130525561388253192) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008927826794610844) (lf 7305577262904345001996) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3195211))) (node (node (node (lf 13221666949) (lf 963864887586111532) (lf 13221666949) (lf 13221666949)) (node (lf 12013838499) (lf 1053942375477182518) (lf 12013838499) (lf 12013838499)) (node (lf 4362477601) (lf 1130507970812559392) (lf 4362477601) (lf 4362477601)) (node (lf 1958125) (lf 6493974574551758274586) (lf 1958125) (lf 1958125))) (node (node (lf 1695919) (lf 8053899275) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 116554944118848) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509461699) (lf 1130507972423172152) (lf 129206509461699) (lf 129206509461699)) (node (lf 3162371) (lf 891809488611885104) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957683957892) (lf 837755296893321244) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450157) (lf 1053959968602800214) (lf 1450157) (lf 1450157)) (node (lf 186922681647124) (lf 675614716265152520) (lf 186922681647124) (lf 186922681647124)) (lf 3195179)) (node (node (lf 837755303000948874) (lf 7896044232040197341236) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 66524279136309) (lf 1130514566540247052) (lf 66524279136309) (lf 66524279136309)) (node (lf 15034212566) (lf 6789122472035066576908) (lf 15034212566) (lf 15034212566)) (lf 3490133))) (node (node (node (lf 9740205143287027277830) (lf 100064887291958) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148121765) (lf 1053944574500143162) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 1103486373316771876) (lf 1613893) (lf 1613893)) (node (lf 2056439) (lf 7305703374689027883040) (lf 2056439) (lf 2056439))) (node (node (lf 10805715081) (lf 810731500105793560) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 123152148201536) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097464516) (lf 1130525565012131902) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 3293449) (lf 999903577189777470) (lf 3293449) (lf 3293449))) (node (node (lf 819738705199775878) (lf 85769960620060) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12550824099) (lf 8456700004) (lf 12550824099) (lf 12550824099)) (node (lf 14430134423) (lf 6494019600652427411464) (lf 14430134423) (lf 14430134423)) (lf 3522869)) (node (node (lf 103914386186381) (lf 98964502806580) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576050203) (lf 1103490770289606676) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 828739302619283468) (lf 7181492323) (lf 7181492323)) (lf 3342687))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (node (lf 121506840682637) (lf 963869284760207412) (lf 121506840682637) (lf 121506840682637)) (node (lf 105016045559979) (lf 1130525562193559572) (lf 105016045559979) (lf 105016045559979)) (node (lf 195719848542244) (lf 6789077440436839301140) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 221195) (lf 102263641915450) (lf 221195) (lf 221195)) (node (lf 56628540203047) (lf 102262635036730) (lf 56628540203047) (lf 56628540203047)) (node (lf 55530236715013) (lf 1130514568150859812) (lf 55530236715013) (lf 55530236715013)) (node (lf 2056371) (lf 7305766425083811184672) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 810731503863889944) (lf 1543675923) (lf 1543675923)) (node (lf 130303739125901) (lf 128649974808640) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097415308) (lf 138001863278660) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3260685) (lf 8191264204709729747014) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 963856090218020892) (lf 1253401) (lf 1253401)) (node (lf 1387139475112869924) (lf 1130480481410842632) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16577650839) (lf 7305703361494888349704) (lf 16577650839) (lf 16577650839)) (lf 3359035))) (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 6375596055) (lf 8633913996089433210934) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 1130512368188047382) (lf 1564735) (lf 1564735)) (node (lf 131407411962059) (lf 7231862348601457147924) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112710479126669) (lf 128649974513675) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416508041) (lf 1053944574500356154) (lf 12416508041) (lf 12416508041)) (node (lf 98531217785703672605851654) (lf 137999850012710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798647) (lf 7453313359374526644262) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 83568924033048) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 128650914381896) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 134705073340496) (lf 16040714439) (lf 16040714439)) (lf 3277079)) (node (node (lf 88520954929289) (lf 7822257251347178405932) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339772796951) (lf 1130504670667014152) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232909840411) (lf 999873890375827464) (lf 52232909840411) (lf 52232909840411)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 9060286475) (lf 2483200005) (lf 2483200005)) (node (lf 1008894837687255184) (lf 918834385582129206) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12819284142) (lf 1130514567479771162) (lf 12819284142) (lf 12819284142)) (node (lf 61030076833871) (lf 7231952421693516349462) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647199) (lf 117655797940235) (lf 647199) (lf 647199)) (node (lf 58826892337187) (lf 8456306752) (lf 58826892337187) (lf 58826892337187)) (node (lf 50032947060803) (lf 1103489672657010736) (lf 50032947060803) (lf 50032947060803)) (node (lf 1126034063100707004) (lf 7453367404769078444074) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 117110136283283) (lf 83571340165144) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 1008922872817385556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151123) (lf 5903624711100845686792) (lf 5839151123) (lf 5839151123)) (lf 3277089)) (node (node (lf 50029725442067) (lf 954857687056285740) (lf 50029725442067) (lf 50029725442067)) (node (lf 135802505322647) (lf 1130488178260787212) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701911) (lf 7231799293808627335180) (lf 69825498701911) (lf 69825498701911)) (lf 3490125))) (node (node (node (lf 581639) (lf 954862086377865268) (lf 581639) (lf 581639)) (node (lf 12013887651) (lf 100064014680118) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 134700912476192) (lf 5033746499) (lf 5033746499)) (node (lf 974931) (lf 6789149501329412243482) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 8456699911) (lf 3288473613) (lf 3288473613)) (node (lf 8633913991695749628042) (lf 117653784674368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053955576127045770) (lf 134702523088952) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 3260675) (lf 7453367412465659838520) (lf 3260675) (lf 3260675))) (node (node (lf 47830836387863) (lf 85766739329052) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959857203) (lf 8053882970) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 6789122469836043321352) (lf 117112149942421) (lf 117112149942421)) (lf 3440941)) (node (node (lf 15944730714125) (lf 954862082686713908) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524816023605) (lf 1130485979774369812) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510338129) (lf 6789149493632830849036) (lf 6510338129) (lf 6510338129)) (lf 3490135)))) (node (node (node (node (lf 548875) (lf 3408231) (lf 548875) (lf 548875)) (node (lf 8117414157133615939732) (lf 98964100399156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150620029098) (lf 1130491477466808342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029808136231) (lf 8191029990041315360788) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 102263910498362) (lf 1269899) (lf 1269899)) (node (lf 10847144912193109417990) (lf 8633995063081749282874) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289221) (lf 1130534359360454692) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224480056518695862450) (lf 891800692518862880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 819738699897421848) (lf 1812127763) (lf 1812127763)) (node (lf 130303739076749) (lf 8053899328) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 1103492972668338246) (lf 6376005711) (lf 6376005711)) (lf 3211535)) (node (node (lf 18143619768329) (lf 85769960865820) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387139475112755220) (lf 1130488177992351752) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804653068439) (lf 7305739390291907379208) (lf 135804653068439) (lf 135804653068439)) (lf 3506491))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 53328528777241) (lf 918834384642506806) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576148527) (lf 1130525562327777302) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224444023324234498250) (lf 7010591491709087449108) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112711552966797) (lf 9329115200) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879620745) (lf 102262635266106) (lf 11879620745) (lf 11879620745)) (node (lf 113263053914246) (lf 1130504672948715562) (lf 113263053914246) (lf 113263053914246)) (node (lf 206716307161144) (lf 7231979452087373643814) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 29138736029715) (lf 83571339952152) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 963882476483821644) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 5460866824533992112136) (lf 53331750395977) (lf 53331750395977)) (lf 3162395)) (node (node (lf 10268893321) (lf 837764097147093036) (lf 10268893321) (lf 10268893321)) (node (lf 34638307581975) (lf 1103490769484300296) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 6051198665889813790732) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 83570936971271) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 954863185017077814) (lf 1335331) (lf 1335331)) (node (lf 4362592313) (lf 1103472079396962336) (lf 4362592313) (lf 4362592313)) (node (lf 13503516619794991923246) (lf 855766397941694486) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 8053800971) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 1008918473160097856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 1130514568956166192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438225983) (lf 7231952435987167510576) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136316053) (lf 1053925883742339096) (lf 117110136316053) (lf 117110136316053)) (node (lf 1369121227842879504) (lf 116556689244244) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916739) (lf 666607517010395144) (lf 14295916739) (lf 14295916739)) (lf 3162407)) (node (node (lf 85231410240267290920763402) (lf 1053936879261270060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 1103475376589717516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364418639) (lf 6789095450437302304780) (lf 69825364418639) (lf 69825364418639)) (lf 3260753))) (node (node (node (lf 1630343) (lf 837769595577647158) (lf 1630343) (lf 1630343)) (node (lf 29140078338083) (lf 918836583665762362) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235326147) (lf 1103473179177041956) (lf 15235326147) (lf 15235326147)) (node (lf 679987) (lf 828746999200677914) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 6715317487938654404632) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 117655797940288) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1130534360702631992) (lf 42336231399437) (lf 42336231399437)) (node (lf 3350935) (lf 7305793463174249873470) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546404981246148614) (lf 85767947288604) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282405043) (lf 128651317035098) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 720650712538939400) (lf 1761367) (lf 1761367)) (lf 3244337)) (node (node (lf 1279038238836817932) (lf 98962757910580) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11511308769138242387992) (lf 1130494775867523092) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 15101304993) (lf 765688907835981836) (lf 15101304993) (lf 15101304993)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846491) (lf 837769590544482358) (lf 2214846491) (lf 2214846491)) (node (lf 9224227823600260169882) (lf 1130496975025029142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 7231817312605183361044) (lf 1925227) (lf 1925227))) (node (node (lf 24740152582149) (lf 116557561364544) (lf 24740152582149) (lf 24740152582149)) (node (lf 819750800901554310) (lf 954865383637680186) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 116561454579844) (lf 1130504672680280102) (lf 116561454579844) (lf 116561454579844)) (node (lf 8523817079) (lf 7010591500505180471332) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 837753098406936600) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486540) (lf 8456699968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 1103503967784779846) (lf 7449731147) (lf 7449731147)) (lf 3326223)) (node (node (lf 31338296188949) (lf 810742498980167724) (lf 31338296188949) (lf 31338296188949)) (node (lf 103915996881045) (lf 1130493675550572552) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150809) (lf 855758701360300040) (lf 14430150809) (lf 14430150809)) (lf 3277119))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919820304) (lf 1008906378532094006) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96111964126363120197550110) (lf 1130494776270176282) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1941739) (lf 7453376399873705295892) (lf 1941739) (lf 1941739))) (node (node (lf 7527046286980976582794) (lf 8053653511) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351817) (lf 1053944575440011322) (lf 1351817) (lf 1351817)) (node (lf 44535120453701) (lf 1130514568553513002) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056413) (lf 891803991053746214) (lf 2056413) (lf 2056413))) (node (node (lf 29138736029701) (lf 7822338305145354944536) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819243183) (lf 1008918473428697164) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502292496) (lf 6272523563778688778248) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3326235)) (node (node (lf 10268876937) (lf 963864884029161516) (lf 10268876937) (lf 10268876937)) (node (lf 105015777091735) (lf 134699301863432) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832804045) (lf 6789068428839538032652) (lf 14832804045) (lf 14832804045)) (lf 3457353))) (node (node (node (lf 11074117765) (lf 954848892238331932) (lf 11074117765) (lf 11074117765)) (node (lf 3422871587) (lf 1053942375477100598) (lf 3422871587) (lf 3422871587)) (node (lf 35737953509409) (lf 1130500274231050272) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040943823) (lf 891795194960723990) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695883) (lf 9329164378) (lf 1695883) (lf 1695883)) (node (lf 129204361732267) (lf 963886874261880896) (lf 129204361732267) (lf 129204361732267)) (node (lf 113813212455107) (lf 1130525564072607792) (lf 113813212455107) (lf 113813212455107)) (node (lf 991329) (lf 7305766433879904206896) (lf 991329) (lf 991329))) (node (node (lf 6641530511650192507012) (lf 819740898383806492) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 1008923972329013334) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 7010438362724686807048) (lf 1744981) (lf 1744981)) (lf 3309863)) (node (node (lf 102814874558611) (lf 7896026217641687826484) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515577) (lf 1130507969470382092) (lf 1515577) (lf 1515577)) (node (lf 105785658223678075989245982) (lf 7453178237092054122508) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391829))) (node (node (node (lf 79791760533807327459983364) (lf 918834388870463542) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894275589) (lf 1008908577555349562) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161633475) (lf 1130500274499485732) (lf 14161633475) (lf 14161633475)) (node (lf 2007267) (lf 7305649331493499338784) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 774702706844860440) (lf 9731940489) (lf 9731940489)) (node (lf 1351106279510409228) (lf 8053801024) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793849485) (lf 1130514569895690302) (lf 121509793849485) (lf 121509793849485)) (node (lf 3211529) (lf 891817185193279550) (lf 3211529) (lf 3211529))) (node (node (lf 118207768879251) (lf 1053928081825726492) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550856883) (lf 123153759010912) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419007622332438) (lf 7231871349203642138632) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3424565)) (node (node (lf 103914654638235) (lf 98964502741044) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622745) (lf 1130504671472320532) (lf 12416622745) (lf 12416622745)) (node (lf 7181475939) (lf 7231952416195958210572) (lf 7181475939) (lf 7181475939)) (lf 3211615)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 2080595991) (lf 837769592289312822) (lf 2080595991) (lf 2080595991)) (node (lf 12685058221) (lf 1130504671606538262) (lf 12685058221) (lf 12685058221)) (node (lf 1630363545429098538) (lf 6789122476433113088020) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 80999653353768227677749252) (lf 6711410699) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368229) (lf 963872582892437562) (lf 1368229) (lf 1368229)) (node (lf 56630687899719) (lf 1103490771497566246) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523800679) (lf 6789194543922755797030) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 83567716073496) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 8053801032) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 138002265931850) (lf 13893198023) (lf 13893198023)) (lf 3227925)) (node (node (lf 88520954929301) (lf 819749698637578284) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857884217955877012) (lf 1130496974085505032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159665344664) (lf 882780299124572168) (lf 123159665344664) (lf 123159665344664)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938201) (lf 100063611715638) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911309487) (lf 1130507970409906202) (lf 105015911309487) (lf 105015911309487)) (node (lf 1941677) (lf 7010483406417541988374) (lf 1941677) (lf 1941677))) (node (node (lf 253963) (lf 112159515148364) (lf 253963) (lf 253963)) (node (lf 1515657) (lf 123151745351744) (lf 1515657) (lf 1515657)) (node (lf 1477224663142154308) (lf 1130534359763107882) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2007229) (lf 828755795293700138) (lf 2007229) (lf 2007229))) (node (node (lf 83417800140907063963435012) (lf 954846692342661144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 963886876543598676) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 7453115184498247565320) (lf 5839167571) (lf 5839167571)) (lf 3522845)) (node (node (lf 6789122479188201341064) (lf 94566053576748) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015642841239) (lf 1130534357481406472) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (lf 3244363))) (node (node (node (lf 13221798021) (lf 1053936880133685292) (lf 13221798021) (lf 13221798021)) (node (lf 15235063971) (lf 100063612010550) (lf 15235063971) (lf 15235063971)) (node (lf 11806208975238511067168) (lf 1103489671583268896) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1958065) (lf 6789122479731647971354) (lf 1958065) (lf 1958065))) (node (node (lf 927837190414745734) (lf 8456552459) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 6862972516324592599178) (lf 116555078336576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 1103489673193881656) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3187075) (lf 7231979461982978293816) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957885309060) (lf 7527109337371195686940) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879686289) (lf 117656200872022) (lf 11879686289) (lf 11879686289)) (node (lf 1531270608053633044) (lf 5903651732698609958920) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244331)) (node (node (lf 102264984453258) (lf 8633913994989921583156) (lf 102264984453258) (lf 102264984453258)) (node (lf 35737953558553) (lf 134699570298892) (lf 35737953558553) (lf 35737953558553)) (node (lf 15034212558) (lf 7010483400919983849484) (lf 15034212558) (lf 15034212558)) (lf 3539285))) (node (node (node (lf 9731907717) (lf 102258876825607) (lf 9731907717) (lf 9731907717)) (node (lf 12148056197) (lf 102262634971194) (lf 12148056197) (lf 12148056197)) (node (lf 55530236715075) (lf 1130507971080994852) (lf 55530236715075) (lf 55530236715075)) (node (lf 2023651) (lf 7010591498306157215776) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 810731500642664472) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577771) (lf 1053965465221333056) (lf 130304007577771) (lf 130304007577771)) (node (lf 990904631520952460) (lf 1130534361105285182) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3326217) (lf 1071961172301447230) (lf 3326217) (lf 3326217))) (node (node (lf 963853893275631750) (lf 85770363273244) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550824083) (lf 128650914381926) (lf 12550824083) (lf 12550824083)) (node (lf 14967038151) (lf 6789167505832317108232) (lf 14967038151) (lf 14967038151)) (lf 3359031)) (node (node (lf 88521223348365) (lf 918833288083767348) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629418) (lf 1130512368053829652) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772442819) (lf 7231979437793722482700) (lf 15772442819) (lf 15772442819)) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 548869) (lf 548869)) (node (lf 103914386137229) (lf 98964100300852) (lf 103914386137229) (lf 103914386137229)) (node (lf 105016045559963) (lf 1130534358286712852) (lf 105016045559963) (lf 105016045559963)) (node (lf 1603336999258325028) (lf 7010438369321756573716) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 352267) (lf 1053944574500093963) (lf 352267) (lf 352267)) (node (lf 10846928735012479320070) (lf 7822338323837052616762) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042086981) (lf 134701180911652) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859795) (lf 855771895499833376) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 810731504266543128) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511141) (lf 8053882944) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 1103503967650562116) (lf 1695823) (lf 1695823)) (node (lf 3293453) (lf 999907975236288582) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 85769960767516) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387139475112869908) (lf 1130484879457419272) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976631495) (lf 792708306576998408) (lf 122609976631495) (lf 122609976631495)) (lf 3391803))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 6375858207) (lf 837769594302578742) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 1130514567211335702) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407411962027) (lf 6789149498030877360148) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552868493) (lf 128652189450304) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515687) (lf 102262635184186) (lf 1515687) (lf 1515687)) (node (lf 98531217821735768226848774) (lf 1130525563401519142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7986667575) (lf 828753596270444582) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 83569595121688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 8456699976) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 138003608223824) (lf 16040845519) (lf 16040845519)) (lf 3293463)) (node (node (lf 101715631349911) (lf 837764094731173932) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638441930791) (lf 1103486371437723656) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558297154224275530) (lf 5534689831825006821388) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 702645114081869848) (lf 4630683653) (lf 4630683653)) (node (lf 123156108116120) (lf 918834387595395126) (lf 123156108116120) (lf 123156108116120)) (node (lf 105015844192430) (lf 137999044706330) (lf 105015844192430) (lf 105015844192430)) (node (lf 61030076833839) (lf 828744800177422358) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647215) (lf 117656200593419) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 954875276826345536) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 1103490772168654896) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523735135) (lf 882798990822244394) (lf 8523735135) (lf 8523735135))) (node (node (lf 99516339658901) (lf 1008889887468552216) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 116556286427220) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 6272559592575707807752) (lf 6107586627) (lf 6107586627)) (lf 3326241)) (node (node (lf 50031738724379) (lf 94566053871660) (lf 50031738724379) (lf 50031738724379)) (node (lf 135801968320663) (lf 1130491476795719692) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701855) (lf 7453160222693544607756) (lf 69825498701855) (lf 69825498701855)) (lf 3178833))) (node (node (node (lf 1122439) (lf 98964099989515) (lf 1122439) (lf 1122439)) (node (lf 15235113123) (lf 1053942376416755766) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 137999447359520) (lf 13356277955) (lf 13356277955)) (node (lf 974899) (lf 6789167515727921758234) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 9060728952) (lf 5435957261) (lf 5435957261)) (node (lf 1417261) (lf 1008923970718318656) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 138001057972280) (lf 1679437) (lf 1679437)) (node (lf 3293443) (lf 882806687403638840) (lf 3293443) (lf 3293443))) (node (node (lf 47832447000599) (lf 918820090991345692) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 128649974825050) (lf 3557187603) (lf 3557187603)) (node (lf 14832803989) (lf 7010483398720960593928) (lf 14832803989) (lf 14832803989)) (lf 3522861)) (node (node (lf 18143888187405) (lf 963869282075672628) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524279119897) (lf 1130488178797658132) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332689952801) (lf 7453232280287582666764) (lf 53332689952801) (lf 53332689952801)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 8117414157133615939724) (lf 98964503052340) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 1103472078725873686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13208400242012121219142) (lf 6272586620770541846548) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1400971) (lf 102263642112058) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 918836586618650682) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 116561924366530) (lf 1130496976098770982) (lf 116561924366530) (lf 116561924366530)) (node (lf 2007253) (lf 6789149506826970382372) (lf 2007253) (lf 2007253))) (node (node (lf 3422773267) (lf 819738703118647320) (lf 3422773267) (lf 3422773267)) (node (lf 6936768500368374268044) (lf 8456552512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 1130514570432561222) (lf 7449747535) (lf 7449747535)) (lf 3244303)) (node (node (lf 31338296188951) (lf 85770363666460) (lf 31338296188951) (lf 31338296188951)) (node (lf 103915996995749) (lf 1103469878763061256) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 828737103596027912) (lf 135804116066455) (lf 135804116066455)) (lf 3162431))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 53330676293661) (lf 954863182198341686) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823216705591) (lf 1130534358420930582) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224444023324234498218) (lf 7305739396888977145876) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 6346382602072256233604) (lf 9060728896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450149) (lf 102263037919290) (lf 1450149) (lf 1450149)) (node (lf 117661100425350) (lf 1130507971483648042) (lf 117661100425350) (lf 117661100425350)) (node (lf 2056427) (lf 7305766428382346068006) (lf 2056427) (lf 2056427))) (node (node (lf 46732801122323) (lf 1008889885857742872) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 963882478497087564) (lf 7449600047) (lf 7449600047)) (node (lf 53331750363153) (lf 5682227753418909384712) (lf 53331750363153) (lf 53331750363153)) (lf 3195163)) (node (node (lf 12416393367) (lf 94562832351276) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855638) (lf 1130512367248523272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 6124985642184786214924) (lf 15101305045) (lf 15101305045)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 83570936971275) (lf 11074084997) (lf 11074084997)) (node (lf 2617548835) (lf 963870381855916086) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 1130493677161185312) (lf 35738356162593) (lf 35738356162593)) (node (lf 13503584176538449985582) (lf 7305793441184017317910) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433745) (lf 9329115226) (lf 1433745) (lf 1433745)) (node (lf 90068884478223274941366282) (lf 112157031759936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 134701986218032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1040505) (lf 7305739412282139934768) (lf 1040505) (lf 1040505))) (node (node (lf 99516339626117) (lf 83571340410904) (lf 99516339626117) (lf 99516339626117)) (node (lf 11215908654132681342992) (lf 117655797973078) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 5903633718300100444168) (lf 14295916691) (lf 14295916691)) (lf 3211559)) (node (node (lf 85232590831888008332066826) (lf 94566456688684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 1130496974353940492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105784551419033653416149022) (lf 7010456379322219577356) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293521))) (node (node (node (lf 1122313) (lf 100059853537287) (lf 1122313) (lf 1122313)) (node (lf 55528357404707) (lf 954865381221597242) (lf 55528357404707) (lf 55528357404707)) (node (lf 13624729795) (lf 1130494776941264932) (lf 13624729795) (lf 13624729795)) (node (lf 1666396739890462770) (lf 7231979445490303877146) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288604689) (lf 702645109048705048) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 117656200593472) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1130511271360757822) (lf 44535388872717) (lf 44535388872717)) (node (lf 3449251) (lf 7453367415764194721854) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546408279848181766) (lf 1008892084880932892) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550840499) (lf 8456699994) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 6272631650169745866760) (lf 52232641372183) (lf 52232641372183)) (lf 3309873)) (node (node (lf 1279039888305586188) (lf 98962892128308) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12416639157) (lf 1130496974890811412) (lf 12416639157) (lf 12416639157)) (node (lf 123709958095008) (lf 6789194529629104635916) (lf 123709958095008) (lf 123709958095008)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 1138821) (lf 1138821)) (node (lf 2214846487) (lf 7527109351664846848054) (lf 2214846487) (lf 2214846487)) (node (lf 12685107381) (lf 1103478675795738646) (lf 12685107381) (lf 12685107381)) (node (lf 61030076604459) (lf 7305604288900155785236) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42333143965709) (lf 9328869440) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879637157) (lf 954865384040333370) (lf 11879637157) (lf 11879637157)) (node (lf 954875284410613892) (lf 1130507971215212582) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121147495) (lf 7231979450987862016036) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 8633913979596758794264) (lf 10403094675) (lf 10403094675)) (node (lf 8707709974640019669132) (lf 112158239719496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 1130525565549002822) (lf 6375989319) (lf 6375989319)) (lf 3391763)) (node (node (lf 31337759285257) (lf 6863008545114027376684) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857885867424759972) (lf 1103473177297993736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255833) (lf 8191210127429340741640) (lf 15101255833) (lf 15101255833)) (lf 3309887))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 87046201075363972919787536) (lf 100062269538358) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 96114251527134608856825886) (lf 1130496975293464602) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15906726093) (lf 6272586621870053474326) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980775231620) (lf 8053653515) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416589961) (lf 1053944575842664506) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 134701583564842) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056381) (lf 6789194546121779052586) (lf 2056381) (lf 2056381))) (node (node (lf 46732801155093) (lf 7896125281440327368728) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 112158239916108) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502259728) (lf 6493884492663606050824) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3375389)) (node (node (lf 10805780617) (lf 94564040310828) (lf 10805780617) (lf 10805780617)) (node (lf 101717107859607) (lf 137997836746760) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 7010429357724455305228) (lf 14832803997) (lf 14832803997)) (lf 3490121))) (node (node (node (lf 13221601413) (lf 85769960259595) (lf 13221601413) (lf 13221601413)) (node (lf 11208532131) (lf 100064014581814) (lf 11208532131) (lf 11208532131)) (node (lf 4362543153) (lf 1103483074513403936) (lf 4362543153) (lf 4362543153)) (node (lf 16040943791) (lf 909809593470238742) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433735) (lf 123153356161035) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 116554273030208) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 1130534360165761072) (lf 129206509478091) (lf 129206509478091)) (node (lf 991297) (lf 7305793455477668479024) (lf 991297) (lf 991297))) (node (node (lf 7822122132367603810436) (lf 7527091322972686172188) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450159) (lf 117655798054998) (lf 1450159) (lf 1450159)) (node (lf 46734814781461) (lf 7231799291609604079624) (lf 46734814781461) (lf 46734814781461)) (lf 3326247)) (node (node (lf 85772310036618) (lf 819754096281436212) (lf 85772310036618) (lf 85772310036618)) (node (lf 35737953558581) (lf 1103490769752735756) (lf 35737953558581) (lf 35737953558581)) (node (lf 123710025162959) (lf 6272613637970259607564) (lf 123710025162959) (lf 123710025162959)) (lf 3424597))) (node (node (node (lf 9740205138888510980100) (lf 100064886997046) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10773132750418740527108) (lf 102261292793914) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235375299) (lf 1103483074781839396) (lf 15235375299) (lf 15235375299)) (node (lf 2007251) (lf 6789149504627947126816) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 6715425574329711493144) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 8456454208) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 134702925742142) (lf 130305886871693) (lf 130305886871693)) (node (lf 3227913) (lf 8191246185913173721150) (lf 3227913) (lf 3227913))) (node (node (lf 118209782161559) (lf 85769960554524) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388643) (lf 8053899364) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248573974) (lf 7305658325498614562824) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3473717)) (node (node (lf 121506840682651) (lf 1008905279020531764) (lf 121506840682651) (lf 121506840682651)) (node (lf 101717040857240) (lf 1130507970007253012) (lf 101717040857240) (lf 101717040857240)) (node (lf 6778806339) (lf 7305739392490930634764) (lf 6778806339) (lf 6778806339)) (lf 3277151)))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 1138823) (lf 1138823)) (node (lf 4228112411) (lf 8264979114614571089974) (lf 4228112411) (lf 4228112411)) (node (lf 12685058205) (lf 1130507970141470742) (lf 12685058205) (lf 12685058205)) (node (lf 1630363545428901930) (lf 7010483405318030360596) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000833945388945089052676) (lf 9328951360) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589991) (lf 963872583295090746) (lf 12416589991) (lf 12416589991)) (node (lf 56630687883331) (lf 1130512369261789222) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523800663) (lf 7010591501604692099110) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 918817891968090136) (lf 12013723795) (lf 12013723795)) (node (lf 3288719399) (lf 8456454216) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1103503968053215306) (lf 14966972619) (lf 14966972619)) (lf 3162391)) (node (node (lf 84122774184073) (lf 837764092986343468) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857885867424645268) (lf 1103478674856214536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14363033752) (lf 8191237149027105013768) (lf 14363033752) (lf 14363033752)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 123705863938193) (lf 100064014368822) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015844192430) (lf 1130511268944838682) (lf 105015844192430) (lf 105015844192430)) (node (lf 15906480301) (lf 6789149499130388987926) (lf 15906480301) (lf 15906480301))) (node (node (lf 385035) (lf 116556286296075) (lf 385035) (lf 385035)) (node (lf 828759099600830600) (lf 6711476288) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1477220814650114056) (lf 1103483075587145776) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1941725) (lf 7231979454286396899370) (lf 1941725) (lf 1941725))) (node (node (lf 83418980732527781374738436) (lf 8634040080386325397528) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 963886876946251860) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 630578719991365640) (lf 6107603027) (lf 6107603027)) (lf 3178785)) (node (node (lf 1269787) (lf 94566456229932) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 1103463281961631756) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 666609716033650700) (lf 53332690034775) (lf 53332690034775)) (lf 3342667))) (node (node (node (lf 73735) (lf 94566053412875) (lf 73735) (lf 73735)) (node (lf 11476983971) (lf 100064014663734) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1103490771094913056) (lf 1597507) (lf 1597507)) (node (lf 1941681) (lf 7010483408616565243930) (lf 1941681) (lf 1941681))) (node (node (lf 1187857) (lf 128650914381835) (lf 1187857) (lf 1187857)) (node (lf 8633859947400709554314) (lf 1053958868151468096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634004080183119200394) (lf 1103490772705525816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3195139) (lf 7305766438277950718008) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 837755298638151708) (lf 1237015) (lf 1237015)) (node (lf 1450129) (lf 123152148201562) (lf 1450129) (lf 1450129)) (node (lf 186922681532436) (lf 6272586614173472079880) (lf 186922681532436) (lf 186922681532436)) (lf 3260715)) (node (node (lf 1286173) (lf 837768494790950964) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 137998105182220) (lf 66524816023607) (lf 66524816023607)) (node (lf 123160269340878) (lf 7231844329804901122060) (lf 123160269340878) (lf 123160269340878)) (lf 3359063))) (node (node (node (lf 10268778629) (lf 918836587893719098) (lf 10268778629) (lf 10268778629)) (node (lf 810742502000967812) (lf 102263037624378) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 1103489671851704356) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023635) (lf 7305739403486046912544) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 7527082313574408159256) (lf 11879587985) (lf 11879587985)) (node (lf 103915460059301) (lf 123153356161088) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062962225558880396) (lf 1103490773510832196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3178765) (lf 8191246189211708604484) (lf 3178765) (lf 3178765))) (node (node (lf 7896026202252887867526) (lf 918820093944234012) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1482805) (lf 8456700006) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 7305676339897124077576) (lf 14967038103) (lf 14967038103)) (lf 3424567)) (node (node (lf 103914654638229) (lf 954862085102796852) (lf 103914654638229) (lf 103914654638229)) (node (lf 1414164371814629402) (lf 1130514567077117972) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772442787) (lf 7453367388276404027404) (lf 15772442787) (lf 15772442787)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p35437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f545fb80e103121c6a862cf97183e03a40c6871ba182017c03986f30dea20f441f874d0e363e6464b90c317aa0bb41758c7d052e330a861c08d0d6242fc5fb813d03be076285fc08d0d6242fa860c08d0d6200dc01c8bd517ee42fe08b81f903b542f61a18fd4a17703dc7c850b9831a06245f48fdd178142de38d883f0de942d661b861718893c7e78f8b8ca1671abc32c50b18a4e1772857c4650029421628b8513210942b607a903ca157045c7c350a997d6061c60850a79f063f52851c0692145429635786590a0e3e52851c3b502f541b68368c09042a30327fdcffb00c61c443a980c90c960a3a850c0c91f961d6a84fc83d0eb1423e36b89bea0d3423c8348bcea13b1abc65a8f531965426e0318f99051a1834659509981923ffc7cc5097905a1d4284acc1517de2e74849c18902d1424607580e51709423e17782eb18e142363a1908b905a1bda833c06320cd422630b8ca0a10f0634118508599423d4c64f508380c203248008170a10315b42b785e1194d41fe064907d8e161b7636e876906a141ee07980c8a0f3210c3c250778972347283ac6af20e73d4c689507181de03ac5c8506f96221b3c589506d842e0874618506b859e1d6c803834ca0d30ba45e44f47809a3d1a833c03900e541960779016a0c732843068d0ea0c320fc380505f87423e6282ec6af186a31143068f531885416e3678ab4a0b31b4c82bc6d71701415668990471a4d414e81d903c9f4f19bc7d387fe96db1b1c5b6505180aa02ba827c2cf209b1d3c825c83f0eb53ffe7ff8750a093018c81450478a46407a822c70b107a1bfa821c0570165410625c8cb8a07f0394177834ca07b022c02580aea07701a435b86b5207602040d2819f041940ee35b86b52073012c0268210a06f00dc374807705121bcc00986dd0f4e12927fbc5150a32343a376c7b101921bb438a46e98e9a1d5436e86e90de61ebc7fb46e38dc640d638780c8a0670324385870f0dba1b8c37987ab1fef3fdc03b5031905a1eaa180c30105c140be3aa87f90f5d40b60318065193d40ae12682e4a053094c144502788be12b2812c6b11fc5408e01682e4a0433f7462a501f8b16178280ec5830301406e6668f5319913e5e0468f96a03317ac125501781921c2c36e8769069940567a98d16a027310c7a98c44a02304347fe500f80c203ac0c880c90e161c3c36e86e30de61c8c806c073000605a2805c09d069240263809007907e1daa7fecffd019140164168722a00703bc22a8f94a0031c8c7ffc82d0e1d3ff63888ffb9e8605a21a7c34f0edf1ba43b74ff9843a08846164ff7800e12927fac617184d3fce0428087186d3fc607980eb176d3fbe19f8fb89f23022c0fe8f909fdb01841c1818b07d605a43c08feb907a1c7a7f4c061007603a40c68fe780e603247c9cf930de51cce40e87329fcb1ac4357825f05c93f8e19d84429fc33d341a44fad9f5a1d327efc21d02d13f760f98fbe9fb720f43a64fd9907e1cba7ebc5091a513f567e28fc69e47139c3578f5309e634646858d2900ca142c23084b51fa234ac28f85dd0bc2178c2b68f229fa720f43d34fd18a16019411080c90e161c3c36e86e30f8e1eac29885bf09453f3e0648fcd8e5e3f2e41f870c9f9317ac2ee4fc78d6619827e2c6b11f870cd42214fa381923e8c3894fc1867e110a7dfc6b11f7b02340ec4fbb8d6211027dcc6b108853ede08a817a9f6b0a1c7d9c725103a1d4a7d8c16900e63ebe38f8fad907a1bca7d5c83f0e353ea64df86d7139d3e9e42188249f37023c7cd4f3f81223cfa7d2c72704a63e8e1438fa18dd21d527cfc0db0885205642088149f3b1d5406486e90e253e5e3588f969f370cec1704f9984a60a1a7cbc11d03b93e561a480c90ed23e4e41e870a9f23014c0574f8f8d5e145c2898f8d9a323d4c6914f8b8ad205627c4c0cf08853e1e3588f85811a07727c1c6b11f030d0c2214f739ee61e127bfc177079d3df605285049ef7071c0f44f7990621dce42087729eeb1a447ba4f778d4612742b84f7586da0e623bec8430ef93dce42187709ee31a3c1b7814d07313dbe29f855a875f059c1d74829905219ba3ebc7390e5720d43eb46f18de21caa3f3c7d30fc7210c3f346ef8ae2131c3f185a70dde1faa3efc8430fbd3db6358840f08220dec16f4f6b870e1de437887db0ab53da639c8775906a1dd27b3c5410b513d9632d86c49ec700b401786009ec30cec16e4f5f86720b7a7aec53d0ab13d6e00c802f09213d662078413011e096419d82de9eaf162c2c381269eab16c41234f2188de3c827a9c0910a3a11bc2724f51833a04540aa4f4f869a3d363a6883d0ed1104e35884128f1f20f43c74f4b81a209127a4c06d09593d1e03380fb036202027a2c7ad1e8720743924f41882e0dbc1cb425b84b6097434644ab80da14742554f3f8a3e139279ec1b90b453cee07d8f39834a090a79bc52701b93cd62d885009e67142429a4f3181f606941224f2f81f6019c0db80809e5b0674795c11502ad3ca62d885049e4f26f420c8a7c9e4b1abc3588ab69e47128c29887a7107a1f1a790c0910a3a137278fcbb30b4a2eea78ec06d08ce12b278dc5b90d893c6612f82dc9e2f20c4400c84110013c562d886c49e27131c2d64f11824a075a787c54d0a9e00ca786c369084e0ff2785c25f06720a5225ec49d0979) (ReplayFast.packedGroup 6 0x17c86b50e187f610d286fd08b0ed943762be8cf2a1b7017c03d50d98ada178c2ed50d7807601ca86accbd14f63232869c327063a330a85fc03700722f2c85f8beca10b1abc84250d1865e32f2867ccaf075232b2864c44f06a1431e67a83a919c542e62f385369f63017c80687f90eaa0a1c00780051f61403602f86fb0e4e40327c7c51b1f1d3ffe7ff828ca16f1ac452b842914394196388905b903a1e5282bc5130191414666183ad1831413e10b8fbf0d6e1ac404681dd022e1ad4114821301f2040c0ef832504a6021c0b4871f0e4a20f440e873f0e221d4c11980c9051e178c358808d03ba0084283864501ba177419b8f8f1a5540ae80287309f9700540648fcb0dbd1d863fc87609f9b3f346254a7b84b229ea7f2c0690afe05f27e6c3fb19791e8e41687a28f631e6c3d84fbb81161abc35882fb05c13de67bc84009f2741140644f258e1a03225f5c3fb01923f340e64be799560fec6614b53811e20ca53dc6af0d62023c17b82e294d34234118485d806e00e45f58bc110ba2fc24eed08b0e05273604382cc93533e1c08b821293371adc35986af0d620c6418b899386620b92419c6af0d6220ca3c3c8410f0d245e02f80e9042e08c40b488e3a00a1d0a0ecc6b7011a1ac40ec86b51f0e045c10980931f2e42e45f281931819229e3e8879b0e11221e3fc870690bb022c07c830920a120ce12f833905c91b9e3fc86e68fd330b43668c2e8fab19ec34181a90b211e160648f9300e91d6642087e88e3720d441947198e260322339cc3d1f2e307a325c8410fa90b0e1b28386826b0d941ff412d85861c64853812d1f2e192c60f867318b6085c0308cc3026a1adc35a86af0d6207740ec802d005e045c1098759195e1c6c3c28cfd10ba141c28a84e519e9217618e808720c91e1662d8c1f0d6a19ec35786832166149c2928cf919f617bc67985910bce15bc5a9471b998632bc18e808701de04d435780db09ca33d438d8341192e094c835471b998632bc18e808701de1c6c67e47599f2e307c10b80ef00c21abc35890c305ca02b406d831b067a138467e8cf501121c6e28a90168ce704d43258f9719861abc35881dd03b23f74016811703be2f545fb808301ca00fc04e87010dfe20fc41e876b0eb219cc172831b069919ce5ea808319861adc33986850cf61acc3578caf062a0c7416789bb04a6094464b8c7d05320f3466d839913360f5c4c9464b9f2e1c6c32581350d6e1a1433d86b307a60f341498fe505320c44443471b826a1adc342867b0d66221c38d83d3079a0a4c7f28a688e371abc358871a825b429c35786b1187a04b442e871b8f0a1c6c792485da14e30f4096864b8d5e1ac4325412d825a1c6461c90a7187a0c8416183a1052630d442e833d1f8d221e35786b1110d21760318c371fe6094c8278f98825b429c38c82c3025a30f409a86af0d623f9442e88879352273421489ba90bb1adc359829d0621192e3c28a7a826b1adc35986af011e022c18a885c825b30d403187191872429c61e832105861adc35986af0d62192c61888a71e4a2a944d48889110e29ec2158449144a229461d87550ea20fbc1f987f9105a277448b86e70eba0b4461b82e50062093412c831901ee090c0fe80ad17ce138c5468135025a31142628014914f192c61890a71f7630d438c8c39187a0b0c342867b0f0a0f2c1f988a701be03ac121903b1719229e3c283a106421abc453842911c63d3c452c0630d5e1ac445248a780c61abc35888a706921db44168751114b3e64143902b186d192e8538c3500c61c6461c8c3d06420b0c35786b10432113c0778a7b114a2c4c1a48f95085e1db4283882d0ea20a34859864b18953eee61a8c3d0d0a19ec35786b118120f4c1d68785144929a614c83108e330b0c38c47858d5e43243578a69085228ea38cc7190d5e1b4c1ad89cc8e331abc1ad89ba85870b0c38c471b8856289238ccf250d5e1ac482d42c3a14e0b0a200c36507090b0e82b82c319860ae482b8fbb187a1c6c36990c685873eec82b8c3d1f2e307c17390c3195e0b0c200878510861dc417482eb17aa42fc5fb81050e320d941c283d5218e11547ee8c5a9f77415c200878510861dc417383a106d243447dd90c3195e0b0c86983a11f760b9c8618caf010e3e5c60f83ab19b642dc17482ed19862f5415b8ba901f23e5c60f808d0d5e1ac40ee8fdd004200bc62d82171fd2141c06e84e5066e33d428a8cfca187023435786b1219d42de66d808d05ce1abc3588c7d070a0ac41558ba9198642dc5ea82eb195e096417150b781d643047cb8c1f217e2fdc082818920ce42dc86150d387423eec64b90d3053a31f2869cf8707423eec04682e70d5e1ac401682e3195e0ba41518cc2a1a30e8482b86b1088230f2867c2e3219b00b47c34401a0ae100236ec6dd0e99432e14e83caa19310bc2138b12a0af1c6c2149056a18f3e5c342867b0d5e0f3451d50578e361abc3678b108e371abc82b8b1288030ffc200836b06d20d9416187198e36429c38c50c58096019c07a818501011c661738c3d17523e5c60f90c517aa03d481e90bf03e62fdc62d81871f2e307c07a903d03e6316c10b90bf17ee01840b4871f0e4a20f440e87190ea6430c7cc8045192e0a6c63e50c585da0bac63e82ad19851c6e35890a7187a02347cb8c1f218a316c0ee8fdd022e)) (q (ReplayFast.packedGroup 6 0x33d422383a122c510de19482210d620fec36684531122223c21b8c6301ba03fc2288ccca2c3017c35786b1011e20cc1728ca1004600c4126832d1f3a12b48314d098b4a3474076801f1a463e3c110808500be1ac406c85290936342465a832901921c3c388882d103a1c8c3a8879522c244bc22383a122c632841e083b3226a338c086819102d1458e02f8f98a2c3169469186b3203a42661518660a03b0fec11083290d9a10ec1d085a51942114c1d683a718c644d467181a72039342606c80d5003e16946918f8f0442021402f86af0d6220cc1728ca1005a093412c832d190a032401d870b0e1e20f441686f30ea201cc1438185074205ec2239135075a33d200fc6af2132007c0488f530a42139468b84691a1200f425b8d27010a017c076850b21660c6c1a18cfb043e449a00fd0991a42021402f8d2701da142400f831b066e0d0c66a8cfb043e451200fc01f21654556284805f08ca45528afc05f22ab12e4252401fa132348469386b122aa42642928d170972034406a850901da007c042805f043e457465d832701921c2c386883d107e1f1c3ad853309ce131c27484eb05a234245f0904385ce410a8aec05f0d5e1ac441982e5194e096419591251915445602f85170dc644528a7c0eb01c22f4288ac05f0f561d4425284b72052326a84cd09906860c6c06d80d30b4a1abc88a912f19ea33e427084e509ce117c8a35115a1320cdc18d80db01a61694110808500be1abc8a78f5309c21394273845f08d245746688d131a0a03ac28b9114a2bb0884042805f01da14348a380c91a021c2c25d915b907a1f1c2995159896e40ca8a7c05f1a3a3334076850d228b0324385883d0ed2440e2288350a13342cc88191450b4a088404286b10a0e14942908d0f19ea426468e8447226a03b41d0810d0ade420c18e8fc5199945162d286b1221e45448a1c443195d440e8a29143064e45642d28221003e021402f86af226a347408680ed0a1a0324385870d107a20fc37987c70e5e1d6c0e686591a3a03b406a80d10a4a343c25c9103229e0b328a1c5a50442021435790af22860244290802509c944065ed831505d644028acc069003e450c19391450d5e196404285a51a3a03b4110805f0a1a0324387882d0f561c3441f875b0e5e1c2c41e87c70de601a406a80d10a4a343c25c9103059a453c0e681030022000c251807522af15b40c2817ca207017c881514f83be1ad435982e7229e02bc05a805709f5453e68e850d0d6a1acc358850117b6026c54885c10a61450e2d28221010a42bc8a89143213942be68e850d2282453a00fc1c90396007c8ab8343215e33ea8abc6b1215e45562218cfaa2a7009406e510f8d623f462218cf4803f007c04286af221e024429084e109ca139c22f915306360d0c67c8fd1225d454e88791458a4242ca887c01f0b4a1ac47c08cf4803f169435786b107f64514011801f004a035c06c82e5221d42be04286af0d620fec65d808f10660cf48a882e5194e348412682590656322c01d8d2700be1abc076850901921c3432c883f0a4a1b7c8578d16a1333474286805f0d6233d468e834301da111c1d083c119420c9484c51458b4a0fec8a2912d067a453c8a8c6b1011e1abc19e82e500621484272514f8d5e343c2928658a28b0fec0e49143a286145c2d280850d6a1acc35791410122148427084e509ce00c422f84690a0a451407b914701ba453619e8cb8a283017c35786b1196a34740478833067a03b48a0514b8d5e452619e8658a287145c2d280850d6a1acc35786b12286024429084e109ca139c018845f08d214148a2914719720cf41725147810a3f4607684b91fa1451635786b106360c8406e82e501f232aa8a1c05f0d5e1ac46318cb51a3a03a40478833067a450617284b9194209641958c85224b032401d9124a27f34ac2b78c2e96a31a0c33d849b0b2232bc60a8cbb197a15bc3668b50a27b2db467a5139985e44e467e513b8d9a174436c8af6a273043489bc3fb03a51c5638a80c8956f0fec35786b1156d44d661685a5184d44ce8998327065242cc67e513396a632bc85990d0a26320b4370512ba1a244aa7c6c6af1f1944be3578cf319f63d4c2d28cf4a25b42742d28cbaa25732bc1948cfca2271394889846919dd1fa67f986b122562aa40e9810d0fd144ae7e683fb182a32ec366856f0ba944a6366843aa24f0324892c70b107a1bcc03b512398a607845f7512189ce14c288fc18902d5447602f818d02d5446e02f803500ed446609690b51895445e30b84d2a1a30c9c86851158192444e385883d0de6017c888c03d096e01da887c4e51969443684587ca956f185c3648ab6a2170c9c1fd80110026074c26582d2a067017c81951099ea63482883c56f2105245e0c689169fef3fdc68c85111a45441638580c8a207001403b5101889e0fec4cf50ffa1a60c8465750fd9fe630dc87dc2531f39404e35785130a2e404a87cc0c9089e41f287bc4b90a6d43d61fd8aa0a1e743cc196832f192d43ce654832b19f943c685b90e4a02b405469044538d9a0fec2298436a1df185c5524f9d9f3a0a225b6c61716d943b63fc87550511419683280c8a1d72104413c8270cdd43a61ad82e0910f02744438754a1cf094c1fd82e7059942de35890b7084e10ac55450e58d6228cc57b842f14e5438e18f8350a1af) (ReplayFast.packedGroup 6 0x40ca5e4c70d107e1b7c385883d0dfe021402f8c851792119401b81c5838a02727ebc32f010a087c02f80c90e1e20b43d58cb5191e3f5c65990470a46454c60a4fd78c1a455465c4301803e440c6918fd7197a023c4198ca9084a43cc10f808500be0324385870f107a20b437987ab060234648238523185e454e2f0810d075a15b4841430188ca0c04646c4b91a510c06047805f0d5e1ac425180770ada00dc01d85e117c6323406d8300a1ab1c3c41687510e1620f43798cbd011e20cc654842521e6017c35786b121aa0cc412790d705ca0a1c0c28023005a0e841d6817b185d440e3578527220645361a08658a207149c2f0909b2222440c2be9120a28f0eb47d85121a22a343c2848d12a22b14442858d1ca2230c841958c90a207149c10f808500be1abc064870f105a1eac8819111229232ca888c5270bc215b410f8085208e452c64784371829440e29385e10ada017c357914108ca128c25c914d0cb1426e2938cd78d5e2aae19b8658886f04341d69082803f007c21b8cd7155622147ea8cfaa06718347ce4885a136021410f83fb1f8e1abc7a991031a56345c28c832900be0324385883d0de61c3c41687ab0ea20a8c69583291a2e146402f86b1194e094c306828f110a129425383a1075a001c2b68c2d00ea40960c281809557007c21b8d2b0d5e335c7a98d170a3202440428cbb1066329c196860d1556409467d821f20652aae21b8cbb01d62aac1988cd4a067440c3578f532066345a881c6af1ea6345c25c8d2699af10dc66b909b81da349a7e0c60d15613eee1988fba99af10dc6908cd719f6007c7ea4cd7803e10dc6958cd716a62adc65d4cd7803e10dc6958515010a087c02f832f01921c3441f875b194e335c65d861707f6094c1694cd7886e007c6958515010a087c02f832f0192335c66a832f2289335e047870d107e1b7c385883d0dfe10dc042805f0d5e1ac41988fbb05c20b945f082e7049a00dc262cfef013a13140e2c1c5002910de00f901d086d1c4e048805f0e251b8e25c809100be1abc3714891888633e23eac0c90e1620f43e3870f105a1eac04887138d5e12e429b85330b7e139c251845f09c51b8e8af84a708be16fc328d12109c510de371801f0ca21f5421b80eb01da33e419a8cd0886f007c21b86e30ca21f5467e80910d5e036c272846908be0c6c7a98f8f0442021402f80c90e1620f43798713222a18348888c9a8fab0b042128357068919463ea865101d603b467c8fc519a11c4e7ea8cf28ca3007c7c7808504421b8c3ea8cfd0652017c064870f105a1d443d5870b107a1f1c35784371ea6335c448808504420ca402f80c90ca21c4a448c6af1ea61ac4448888e99af3f0468946518ca2335a389c6b10886325a328c7130ff2207c19486509f830ca402f86b1194a33e4129860d088e0e841474cd78d62223e2218cf28fab007c35784371ea61b8c11080850d620fec1938cd70d9a2acc3ea80ed21351f5636686b30cc23e3c02f80c90e161c4441e881d0f8e1e5421d86cd0d621abc44780910d6a1acc3ea84e109ca0374676c46901f214123eac6cd0d621abc7a98ab31f1e0344676860d0faa3292676cc9f074e0ae467047d58d62183425c85372172178c2df8c5104961f5454f4cd799ae03b46944cd79952094c19386af1ea602447c7805f01921c2c386870f0e2220f441f882d103a1bcc3e3875b0f561e541668ced19ae4584175846917c613cc2714ced8d5e3d4c68c8f8f19da22446944f23a2a61392448c05f09722242676c43b074e0ae4676489181221abc2e585c1094614c422f84e709c51b8e35888910dc62d4c7e08cae8dc7007c4488cfd086e02447c78221010a1abc3718f2301b60c6c19d833109ca44bc64b8cc308d21834075915919dd3c8e371801f112233f421b86b115563c8c22190f29e471abc04886b105ca00c427184e705c20b9c7a98f8f0442021402f86b301921c2c41e86ff1e45426e652860d1a2533f67ea8cfc8dc7224435784371ea6007c7c78221010a017c65e8c8f195e0cb48818aab0dc6426a881c01f197a323c196912d086e024435780db09c21394273845f2205426e3a8832d0d62111c1d0909a912322448a38331003e3f1a8b0c05f1a3244446855147886e0244357889101b6139422f84e109ce0c6c8969103a28e32e2448c01f1556224480ec6b321312aae07580e101da32e46688fbb17bd224600f842521e61abc21b8f5301223e3c110808500be1acc35880c90e1620f437f889115560b8417282e70062138c2738f238cc23eec7918fef806e0282791cbdf17962f6425c8d098c1a40ca555c6cd003e3e3c0428221084a43cc02f80c90e261fe440f912d191e194630686509123024404286af0d6232f417082e505ce00c412c84e3191a139c791803b01422f8a21bc01f0b4a3e3c110808500be3474076843706360324388881d0f2a224465a8aab217a33d2555c0d70d662aac19986609557169469186cd07f61ac480e9063156522467c7808504423474076805f06360324385883d0ed20cec1988cf508a7440c66644378b4a3474076801f1a463e3c110808500be34248b08cb5065203243878711105a20743a88795086e01ac2298fef19e9114e69186b30d620fec366889101ba114c07f866088a7347435a86b10bde318c2f38aaa886f0ca43588ca1086e))) (q (q (ReplayFast.packedGroup 6 0x15b402f8a8308be1194546906320ee129a546c6af151702442724a838a3217842b6805f095218346524891851a071466b8cfd112218347e28c969123017c0e2801f0bc215b42ee85e3051a335c67e84b90a32129c447c7a7107a1f1c29b41c581b61ac4146801f0a46223c06d86b1051a224400f85270d661984146801f0a3e07147e28cf4838b2a2c146801f0a4e33f40e284b915052a2e00f851f01b60a343588fd10a0e0214146801f0a4e33f40e2832900be0724064870f105a1eac385883d0f8e12e42328f8a95071abc35886171505071600f85270d66198406d828d0d6207145a99142838b0a3400f852719fa147c06d81c5221e2a2c5468fbb1f8a32ba546c28d1f8a2f52545c6b50d66024c27585010d5e1ac45468a910c862a2a0e2c28d003e141c06d80850d6207240e39167229a07147dd9142838b0a3400f852719fa147c2838bcf038a2f2a8b3c28d003e149c67e851f0a0e32d465081c5865a07128a6c03708ca13ac04f87030e0220b441f87ab0f920c0288ac3ad0c2e2892168c5231a250a3600f828d01d203b416885dd0bd6319a83ac06b06660372168c01f0a3e0b4229ccbdf1f7632e2168c28d01da0384075801f18de34746688bdf1f762adc65c428d85a20a3429c4d058d5e143c8a68f8c8a730244357801f0a3e13942348f531a0217742f184e109ce41d401e805f097601dc37b882d0f9614e2146d115003e0b4428f828d0d5e14642858d29229a339e04886af0a3e1394234845f005e0094193808500be32946828253007a12dc03b86f3107a1b6c3a680151f32041c08683a1074e300c615817b0342339a88ac01f05a2147c2ee85e30bc215b404886af09ca11a422f84e109ce3d4c1468327043e021402f80c90e161c3c41e882d0f8e1eac88a8d0120ea459625d8530a2c7024435784e508d2009427086b30666037407c8f28a2b310dc2bf8c24a22b017c18084a3096e3412168c01f05a2141c2f0911522b245862be8d0ea2b3007c16891150a12141c2f090418afa344a168c28d003e0b448208ab721f7454c687504185a20a34193801f08a617842b690d921ee320c82084371a1e411c61350f78d5e453286cc4530bc215f468c5041803e114c2ee85e30bc215b41468327010a087c02f80c90e1a20fc3ad870b107a1f1c1fd85bd1906094c16984c7086e3ccc812d055185510de10f8085086d114e29185271a310b4616884530c824072646c05f1557001c03b445385a2126c1468327010a087c02f8ab71942418c87d42d1803e1abc22982d11a46149c8a642d1851a0c9c042821f00be0324387882d0f561c3441f875b0e5e007c88582d101b60d042f0856d191a128a229caab051a0c9c042821f00be0324385883d0ed2114c1468327010a087c02f80c90e1e20b43d5870d107e1d6c397870b107a1f1c3b483fb003e442c8128c6f0bba33442f590c918cd2aae1468327010a087c02f80c90e1620f43e3801f15560ccc1688d230a4e177468e85e321ed0b461468327010a087c02f80c90e1e20b43d5870d107e1d6c397870b107a1f1c37983fb003e1abc358910b193612e418084a309ce131c275856d2236222416885e105ce034429380b317c52aae00f86af2082348c2938aaaa0830a341938085043e017c064870f105a1eac386883f0eb61cbc385883d0f8e0fec00f910b204a326c19b8d28a04b017c25c83010946131c2b682d30bc2094c2938ca899371abc63786591a5131be2938d288603017c25c84a321b214c2146c21f003e021414684c3060220cc8a88c6f1f1a143c83a4c6f8a32142c694483389864274262c50b19710c0628f85e10ada024435784e508d2117c01280311ea6109402f86b1060220cc8a882e521e60cc4064870b0e1e20f441686f30f5645842628c6f193d131602f84a3095212dc3068c9a8603147c2ee85e301221abc272846908be138427384c3213a32c426284b70f4e20f43e3853119710a3600f9103051a454c7fb428d86020cbc10f801f010a017c064870b0e1e20f441687c70f560a345a98cb51fae454c6594fd796a6017c2328cb909723e2e29b90d90945131602f85e10ada4104251428d86020cbc10f801f1fae0714146801f043e02142628c83a2a6327a262c32f00be032426280d701b617842be8c6f811e1c3c41687510e1620f43b486f3065e017c35786b1199231bc17382e3005a093412c828719060e841d690d7184a06140bd4c6f865e0d32262c08f0d5e1ac417082e722a61c2c41e8769065e33242288348851b023c1978085043e017c064870f105a1d443d5870b107a1bcc35786b109361314650906305120a341268013000a0e841d682e5095201cc61380d70ada4092262c08500be0324387882d0f5611942628c6f01b617842b684a309723292637c08f0e1a20fc36f870b107a1d24379808500be1abc35882e105ca0b9c00d802d049a0964637803b002a01cc13b8077020e06141bf84b717da3e2c64d44c588ca023c02f80c90e1e20b43d586af0d621834254856d0bc2036c172824d1f390716047808500be032400f86af0d620cc453d8fbb05c20b94173824d038a454c2628d0ea2a7148c5e4c57d0bc11316386883f0dbe1c2c41e86ff010a017c6418bd9007613120e2c08500be0324386883f0dbe1c2c41e86ff179200ec8198ca1179611940e2503380be) (ReplayFast.packedGroup 6 0x456464f46518122138224fc05f09721942180c21f0342007c042805f0a46149c28f90f301921c2c386870f107a20fc41687c70f761eac24f8c9f194232a423291690601127e042821f00be0324386883f0f761d6c385883d0dfe147c29180db01aa007c35786b110ba12e42298d0f093e13442668617000e1fa242ec085043e017c064870d107e1eec3ad870b107a1bcc29385230a3e036400f885d1a1e127c64684cc90bb021410f805f01921c3c41687ab0e1a20fc397870b107a1bcc00f86b110ba0fec0e98aa302060044001810d0c1a128c03a9157185d2176042821f00be032468490d48343007c042805f0d5e068442e90e71a3233ec679822100da3d4c67a8cd721e633f4064870d107e1eec8138bd8a1cf1abc28685092029346642e81a1003e335c87988d30d5e3d4c042821f00be0324386883f0f76007c3588d1921ce45ac1fd8aa92282087c042801f0e1a20fc39783fb03a6040c0368b5f227206a42c1817ca2d71c4440e87f70e1a20fc3dd821f003e02148b590d4a1cf01b48134d198e1a20fc397870b107a1bcc10f801f010a017c8738d1922e30fec8b6c1d3000601da8a0d11722d934663578f530e1a20fc3dd801f010a43548a086cd163d234e3588d171a321b3455488d307f632cc8b7c33121d1442e02f80c90e1620f43798077000a3e72874c6af0d62023c685c2e116db0d7406e485d8342007c042805f0d5e035406d850710ba33ec67982211ea6149467a90f319fa0324385870d107a20fc37f87bb17b2001c6858b6d195d342e35786b11f760b845ea82e709d602825ecd117099a32bc2758fbb17a9217628381a1003e021402f86af0d62087c42e90f301921c34388883f103a1eec3fb8bd91ea643a4685910b22d60fec88b8aa922db1b34690516b8d6a1acc8a086cd0ba214b42668b33213a3eec28051419a4232ec2668fbb09d62f82885c1a100be007c42e8507010a087c87980c91a162f64386883f0e5e1c4440e87f722d6036422f801103a60fec885856d095d442e10f850701b6036406a86af0d6210dc2ea8c2d19760b942c19141221d342e386883f0eb61cbc10f80851f1a43548858d0aa2d7087c2838ca722d632a2874c6af1ea61c4440e87f70e1a20fc3dd821f0a0e007c8738d0b21d245ae36691678bca1742874c21f0a0e036c06a801f010a43a2685c70d107e1eec397821f0a0e034406a801f010a3e3486a84cd07f6139c27484eb03a2342c5f181df00ae02c2874d15d1a42445c65d45d58d9a1752873c70b107a1bcc6464bd981b6035400f86af0d62345c68c86cd15520fec8748cb290bb087c28380db01aa021435786b10a4214946878c9f06560324385870d107a20fc37f872f0eb61eec24f84cd000e442c3f4ccb31f760b845ec82e70141127e19580d101aa021427384e909d634045ec8fbb00ae32cc87380b28343007c042805f0a1612e40d08cd721e6127c67d8c9719fa088430680c916d21c2c387883d105a1f1c3d585370b8a194224fc1a119ae43cc25c850b003e02140df805f0d0a19ec357821f01921c343878711107e20b440e872f0f561fdc328856d10ba03fc24f809109ca009401780dd06621fa40c1817d034e0f2a24fc70f105a1eac386883f0f76126c285801f010a127c8af916720c618342669169a22e13ac6478fbb1795459e00f84b90d6243548a1c3fb1501127e232849f1a42348c87ac6cd16d1217602f850b0972335c387882d0f561944386883f0e5e1c2c41e87c70de6087c3578b5f10ba0244270903389ce14ca42ec6b50bde12e4285885d22be183465390b918a12d7e35a85ef003e1ac46958c6b21aa179c87a485d803e021402f80070022119424f8075039e318c1168b5e8ca3126c25184a708be119454690631a45068625c850b003e021402f81a119f6325c110865d19fa43cc30680c916d21c2c387883d105a1f1c3d585370b8a129a146cbd51f7632ba0d0c4b90a16126c1a3808500be087c32e90f30a520324385870d0e1e20f441f882d0de61f1c39787ab228615b481981a1051a06140ce8075000e00e48af8c070c1a2fb2146c0d901aa1abc0be9123005e178c32841a181b2007c0df805f0d6e1ad4342867b051a060c0be83cb030a068403a820d00762172819c085043e017c0648711103a1fdc386883f0e5e036c06a801f037e1abc35887e9227e4574172856f049a40cc60951438e1e20b43d5870d107e1cbc385883d0f8e1bcc10f80d101aa12e4285801f010a017c35784a3094e117c003801109c601d40e981cf09ce06141fd81df0a6243542f1822d0c1a09146285141805a06a40be512381a2092a0e2c05f0e1a1c3c41f882d0e5e1eac0e284a2a21f0364342867b051a060c0be81af07950a3610f80db01aa021435786b1005a040c08a82e503a6073c1fd9122838b087c00f8085002211940e983fb2281007e358828d003e03ac0768cf91f86334200fc1c51faa007a448c0c9200205aa0e2cf83003f224400f81c50bc20a3486e489191220a348878fd519f1443e448828d0d623e0467c4aab81921c2c387883d105a1bcc3d58aab09452246448801f038a17742f185e10ada0a347e3906d8972142c02f90b30686223c251845f08ca2a3467a4891854622427e8c1bf0d6208548368c5b1f170f042234891851a2244548cfc519f12a0e28c849b0bc2)) (q (ReplayFast.packedGroup 6 0x434c064870b0e1a20f441f86f30f8e1cbc88d85370a66139c1688d2119f613ac1fd8be103a2077c05842d18e1e20b43d584b9003e017c5b48cf508ca0b4425141c58a42149c0e08b530972068400f808500be32bc65d8cab0642032438581c5107a1f1c29b82d18b8a2c7a0e0c1a10d66198406d86b10a4e070422187a683831ac406d84430a4e036c06a84b9003e021435881c119f645748a18cba8383036c06a84b90342021402f86af0d620b440e082e504b210c464b8cc318fa0c7c892443189720684042805f22220324385883d0f8e179429b42d18a42034406a84b90342021402f90d301921c2c41e87c70a6e14cc5b484e719ea330c27584e9202e2f548218cee8383148406881a1003e021402f8cab195e0c84064870b0e1a071441e883f0ada15bc37987690e5e305403b834d221e00dc01c82e7179e3e445f741a183422d4c19981c10a0e0b443f990b31f1e221467e8515086122167c7801f1506454c68947f385a2141c28885170863349c68e91630bb90b46283850b0a1e142487b8f8c83830704168821f15210b460d083330d62110c21881c103420ccc5a9801f05a242cc67c8b611972223c69442d185a21fcc65c888519f22a0c447c6b107f61b3455448859a521fce2928d12886306841998fb9038206841998b53003e021402f8431216644ac064870d107e1eec67c888f16be22142ee91630fe641dc4698c9a911f021402f81a116a60ccc0e08431216644ac064801f0d6223541fd8aa90d9a34a2218c1c103422d4c042805f08622a6489580c919f21c3441f87bb03822a640d08b53003e021444788850a3e31bc4698d1c9533149c6934431838206845a9801f08612356388881d0fee007c89d90d488631ac467c8301197107060d0833300d6007c04286b10862235410f821d1fa23f1407f87a7183e03742f0858b011602444408cf317aa33d40e0914c91ab23540d086b10666110a46ac43103422a6446a90f716c233ec8a98cf296c32d4c00f86af0d622a0c2f085dd21b2458c5b083fb154a185c87d4b618afa32ca541c6af0d62345c65d8d2b1ea60fec8778d2091ab021402f843103420ccc54c913301922d4c00f86af150623546578cfd19e63d4c89e4a99886206845a9801f010a017c25c8a990cba44ac064870d107e1eec5af8caf19fa33ec46985dd22c633d25afc70f105a1eac386883f0f761cbc0d08b53003e021402f88850bc217742b6916309461fcc0089136910b007c0428d2b197622144698d20953310c40d08b53003e021402f86af150644ac064870d107e1eec46a8caf19fa234c67a80912225235621881a106662d4c035801f037e1ac454c80ff01ba220446a86cd1f992a66388881d0fee16f40d08b53003e1ac45af86cd155217441fd85e718a522e627588b89507068419990b30863068419986b1088610c2471c8e3046d234e232911691931ac45548aa10b8a2a62447cb531976147c3f9c70f105a1eac385883d0f8e2d4c7eb8cb4886310c480e81a0886306845a9801f0d62149c29287a708621fa66798cb30602345a3d3c21f044233ea218c52703422d4c042805f15060324447808500be2a0c06488d30972148429381a116a601ac00f87e9119210c41938cf519b611943f9883d0f4e1cb43dc84a309a615b42b782c9183e074c0d4810302f91fce02f86f30f8e01ec03b8537030a065c01b85e317ee2f540fe8f4a886306845a9808500be2a0c064801f0a4e1fa446488d3097214840688333195e42bc65684650862178c3f986f3107a1e9c251856f182a06a412547f380be01ec03b8185032e00dc7a58bef03fa2f3a218c08500be14dc3e587d10f8e20b43cd883d0dee1cd43f980770ba2000c21881d28fd31ad411485e70bde1fa2541c4b90a4e06841998b53003e021402f870b0e1a20f441f86f30f8e1cbc88d85330a6e2a0c67d917119752a0e27385210972034406a8b6116d233d42758a8317a92da600f86b1038a0fec2e28aa896c3139c29080d101aa021465790af09d62f3c541c35b0165234e14f81a09193316c1938c52911f33ec1938cba8fd31abc3588aa116c62d841648431195d06867e281a08e933ffc06445d5864a3e620d0c1a119f2068400f85d50a0e1d242f08cd72082146469447498a0e1abc3a48f8f1a56146428a910911a51d262838cd68bab087c0d0808500be17543a48cd721e60324387882d0f5634a45418c830baa06843a4821f010a017c66b90f301921c3c41687ab1a522a0c2f0856d0b7a10dc8124749803e1ac463782d1194a18345518b6908522bca2eac1a1194a087c042805f03421d2466b90f301921c4440e87f70fd234a4693806d043e007c2ea856d09611fa600f86b111a61fa430688c915462da41fd86cd22de32ea3a4c21f0342007c042805f0d5e1ac406a80db0cba43cc064870b107a1bfc37987491a4e34a43668aa907f632e429c8a7b05ca0b8401b8c89003600b412682e721ae09dc04e818506fe04c40ef815518051fa600f86b11a564354180c3fb0d962aa20d0c7e90602325c0d08bd90bc2177466b856d0bc6437425c888f093d2f6600f80850a46149c28f8cf319fa33d4306846522aa2f643d4885d907e1eea180c3010fd3141c285850f0a12335c7c6430183420c042f08cd721e615f42f0856d19ae021410f805f01921c3c41687ab093e) (q (ReplayFast.packedGroup 6 0x35400f812d08a6454c28f88d30c2e343a603c0ed0a0e036c06a805f0d5e1ac43898f9703ba00b4081811705ca2d442618f53213a327c6128bfd010e0eb40c48ffc96a3141c00f812d00be223c04380c90e1e20b43918b5f0c2e32846138b5117fd2d7e02f8c2f180e2d44654488f8a0e036c06a805f00de223c6478c1501120eb4064900121291c4e076850701b6035400f812d00be1abc3588c4318963d4c85a8c4514f63eec170808918662f1417380c9007613ac82280a08dc719743898f970c32036435880d503ba00b406d8b5e8c331ac406d86af01aa077401682e5022e040c7cb801f025a1a1433d83d30dc6147c30c8223185e309c3eac6171829186686880ed0a0e007c096805f0faa2f9c04380c90e1e20b4391861900be18346178c0716a30eb484947d581da141c06d80d500be14e46918ca1111e309c5ff8253010e1f52371cf970d0a19ec1e9849b0d62036c35780d503ba00b417290d1022e040c01784b901da141c00f805f104e14a427184e7180a1b8c5a880870bc9320e6358fdd17c5301600f882721a2017c6958cbb194e30b460280870c1a094c3eac3ad03123fec53246e3a1a203b402f86e317ce021c3ea4be7997a183464746e3a1a203b402f8bdf010e1b8a5efccbd191e305436683ad14c91c4e0768507003e04b402f8c4b065e2f7c5a98ff3216a147c4138c4901921b34385870f0e2220f4416881d0f8e1eac3fb871322cd2f7e00f8c4b065e12e40768507025a30d43068bdf216a147c6248bd921e92f7e00f805f1f7640dc5e24bd9803e312c61a860d09360cbc076850700be209c2948c490d9a2374371c0c90e161c3c41e882d0f8e1eac3714b698d6a1acc046808b01222f1428088b918892d9e7cb8b6183ba00b45afc6850cf60a5414f83cc963f0cac6474a81811a3efc0ee8021022e2a0406e4aa3803e03a407080ed18ce2f7c7ee8c46952315bc88f8c029067007c29388270a42141c06a86b1106631146908ca11f2e0774613810315070eb48834a8181f203fc10948d59fa61bca442c01f0d5e1ac461e8caf011a2212469c01f0d5e1ac462188851965223e00f86af0d62311465a8885a0460772419c01f025a131c37648278446089c6168f9718911bb604484b900be1796064915b0e1514e602f80890dda455200fd0a7003d0b4664b8cfd0d5e33cc3068b66821f0f2c878407b86ae037200fc01f00f603ac07080ed021e1abc3588cd119f234a429c83fb154a2aa43218aa2821f01ec07680eb0cba334203dc07b1faa3e0c03dc5e505a2043c283807b003e1a1433d86af0d6233e487b83fb194a209c6898f531a3a144c8129055075a0f4c50e4827821e141c87b807b0a22145c68e8ce71a4d0b4616885e48fe7113c87247e98d5e4052262c3f307950b4608781c5195e131484e84c30a26440c65d41c58a0e452a087c10f1faa3e0c087c10f0bc906862248350821f01ec168808500be07140d0810f16a643fc064870d107e1d6c39787e919f201ec00f80850d620fec44081d303a2003c08381df059a0b9c17582e918062f7c64490f700b2034405747e996a632e230cd0891951043e08785e583423f1a168c21f19f1043e16881a121a6071403d801f0d0a19ec3588ca519f2094c10f83fb021e0ba464482b3079642dc53942d1838a01ec35786b1194a32e467c832b011e0cf417282e1043e0934173810e838b01ec0d08cd080f7007c342867b0d5e1ac403d85070a16143c28490e71f1a34147c182d11ea6411c67a8ca1038a440a168c50f0a1614247c68507003e1abc3588cf31a1e02442729151106611a41fd8d0109762a020e2c3d3184e07061fd83ad14390446357901a80f70684359807b0cc1043e042805f01921c3c4168751003e3e5414383a1216d01ee7c1807b003e1ac40878b5321ee149c29287e8821f01ec0e081c5021e087c10e87a719e6407c60f410f80f607040e2801f010a017c357810f19e6325c7a9914b063e33d465780c90e1a20fc32c872f0f76034c067901705ce0bac1748bd518fa015405980af09ce077c26882c703a1043e03d81c10c82007c042805f0d5e1ac419080c90e1a20fc39782d107f62a9455481d30222043c55185fb0d3a10c630790eb10190b4603d81c1064207148a58cb3086201b425d84ad08ce32c20e2c01f010a017c35786b101aa036c29385250f4e327c679832b01921c2c387883d105a1da43a8901706a20b9c85b82e107423e6465941c18c82068400f808500be1abc3588cc31992087c7a985252296333487b8cab17ce44445528aa901921864551870d0d3a20fc307872f101a074c4208111021e209a03dc1a10d6619840e086af00f6035e1a1865880f7070487b807b043e1e9c2f085dd0ada178c836407b838212e40d0808500be1abc16890d301921c2c386870f107a20fc41686f30e5e1eac3a881c507f6325c7cc807700f60e8400381850cb2128c06b856d02ce060460f42d183420b442f29111063e325a2f2c2d1038212e435791490863021402f80c90e1e20b43a8870d107e1cbc385883d0ed21bcc00f8c8f195e01dc001800503a60a1c213835085a306846618cab22a2440c2188cd48383068435981c10cc1071600f808500be45b20e0c1c101b61ac429381c50f4e3e2c7fc41c581b61ac422185210a4e034406a84b90342007c042805f038a) (ReplayFast.packedGroup 6 0x127c88885390d5e3d4c04886850cf61ac434184ad1f2e07741e9802f09ca186428f8c2b194a34a46938591075a1b342b78a52895b444429c84c3003e017c6258c39186a417428c80eb21fa12b45468469187e12dc88586e900160a22256c01f18961464261905d186a147c2568c4717b2232a29cc6af1ea6007c02f852122a22a3401784691f0e30fc61c8c431fe600f425b80eb00ee1bcc41e870b0192142c62344e18faa30ba24fc49f03b23f1a256c08f003e017c35786b101b60b941268f9d0512209c37484b917bd127e24f90f709c2127c0ec85391f2e1c4c0ec849f09c214e40468f970dc61ac40ee811721660cf4081911100be1eac2f0856d095a323c6098bed1942021c0c4816b0e4a207438880c90d0a19ec1e9801f025a132487847ab83b2127c2708539011a3e5c37186b103ba045c859833d2222017c2568c8f217e304c5f68ca7010e06248428fe6895b076424f84e10a7202347cb86e30d6207740108117005e44442568785984a1e145fe4539a222007c6228c431792007c0448c3901d6017c4138c4920264512270c49f21ee127c2708f970e26076437186b1011a077408b911121660cf429c8ca1184e2ffc3c2c3ad03123ec2389c01f044608644138fc918191b8e07480eb2042453a29cc4650a22022488886b1011a077408b81031f2e017c064870b0e1a1c3c41e883f105a1bcc36f87230ea214e43718c1317da420488f46e38d6202340ee811702063e5c02f8253002a00e45f283ad1f3114e6358808d03ba045c7cb8bef182a14e464744e1893e007c62290f703b2007c61c86850cf630d427085e10bba15fc2f58c0907a6311c61883ad0972113c51544e1803e30d4859833d186e094c2888089064203ac096805f0d62209c064870b0e1e20f441687690f8e1d441a68351050e311c163842b097214cc2638aa8893f076400f805f0d5e1ac406a80db0a0e149c2928aa3104e127c7cb81dd005a045c17286ed09c2343c6128bfd011200e40c48fe689c3076435880db01aa127c0ee802d1f2e036437184e08ddb434c87f8caa8dc71a1433d8295054e0f32270c6b101b61abc06a81d9093e077401682e5022e040c7cb801f0a4e209c551850700be4444447808701921c2c41e86f309c22a8c6528c2b180614e60c4906689c30764888801f0a4e209c55186b101b61abc06a849f03ba00b41728f970206045c44780870d0a19ec1e9883321e1127e00f8527104e2a8c292850701a2036c06a805f187231146238c4918860c8404486ed0972119406484e709d213ac385870f187e2f1441e882d00ae02cc3e387ab05ce14dc85c84a3214a178c618856f0892302412581af1875076600f812d00be1abc358865d03b230f43398cfd011a0774860802f022e2fdc0c4849f010e0ca430b8cf51ea6139467985070a3e2a8c67c8cfb097208943c2449f83b222141988cae83b3197435a86b30d5e1b8c0ec8b5306662a045a8809109c21394676907483b31b8c00f86af0d62076424f80911ea61394621802f03b9127e0ec865d21e61b8c00f812d0d0a19ec358849f011a3e5c0ee8a8107a6040c08b83310a7217843f487130c2e4582389cf97196a305411187128fd3017c6178cbd1952088c1d68fa516bd14e619886b11f2e007c09688270a721c4c84e87e91942309c36683ad14520b1c1aa899c8e271ac404681dd022e040c7cb801f025a017c04485150c2e323c5f78c1503120eb40b48725103a1c4406480e901c2314c7ee8bce8a73007c41386b1011a077408b81031f2e017c65e8d2b16be021c7c78725103a1c4429c80c8893f007c35786b118862d44036808f0662342a0ecc65d21e61b8c00f805f0d5e1ac424f85e10ada0764261809109ca00c4017845f1f0e312c61a905d0a3212a43d787f90eaa264c00f805f205230da0ecc6e3093e17842b685dd0cba43cc00f812d0d0a19ec3898f9715020f4c19885970bd62a8c0ec88d311ba12e483b861719712376358890d126610bc48a48d383b23e5c00f812d00be30bc65e8ca918d60eb4827471389363fdc00f805f189630d46228b510c1a119453d84a918661ebc12790ec893f197487986e3003e017c3578827093e130c04884e5005e117c2348f87187e312c624905d096e146436684a511ba1eac416870f1546032224fc67b0cba126c87986e3003e04b434286831fee127c5b38f9715020f4c2c883310e26021c5b0861720c6348461386cd11a52d86358808d03ba040c7cb801f104e30bc89f8ca9075a420c29cc0e901c2320a24fc65d09363fdc00f882721e61b8c096805f0d0a19ec35880ed0a7202347cb81dd15020f4c081811706621c4c602808701921c3c41687ab0e46127c5af856f1fe914e6076849b1fee007c6258c35188a183429c4a818d6e1ad43588a8096a3007c88c46e38dc62d4406d80d916ce3e5c35880d516c1301e043908296cf007c6234b51803e1b8c5ef882701b6035432e86af0d6243cc5b38c471f2e07740168103022e0b948398aa316a12f7e06d80d5003e04b435786b118de147c6238d1d03ba185c01682e519712d9e33d865d09361b8c00f86831a52311c6528d270c1a3e5c3668c2b0b22234e2b78b588e2732ec5f38bde8dc7036c06c80d50cba007c35886e311a6209c6038b5321a22d9c3894c07803e1b8c46988270cba43cc60348d381b6))))) (q (q (q (ReplayFast.packedGroup 6 0x426c33d868507a640b40428fbb0d621abc047833105ca093417082e714f60b4408684e51a4e345c6458be108ca010427580e701420054898870285a31acc35a85010d6244d46158bc309d62a24599842f14890ab600f81d9176508b601680230d0a19ec15b83cb035a05ea0ecc01f17322edc5ca8b850656010427580e703833e4c05040958d5e1ac404a81112232087c10e87a719ea325c6578cfd183e411c30b8cf305a218340e48ab08223044461e909b104d044684d87a6812b07647f9801f0d0a19ec08883d30382446411685c5012a2ea467a8c9719fa307c30b8619021a018c24d86af14aa44bc29185e10ada3e940b840958d0a19ec1e981d90d5e1ac41fd80951942309c691806304a604341d68a29144a1b343218d21051e148c2f087550ada1fe43938170812b1a1433d83d303b2126c1fd82ad01fa025418083ad156e30ba04ac3fb0d5e1ac4435886d143a289426485a509c2185c265810d195234ac22982530bc215b421b81710e4a1c8c40e882d0dca1d7c3988015059a073401a809505ce077c0578be28b8b08b40e086850cf604441e9801f0d5e17145d48cf5192e33cc67e8c1f0c1a185c30c8a608b8b19ec0e0822d22321a1408883d30d620fec2e28ca1184e348c83183ad1445171611681c122321a1433d811107a60fec15d82ac86032adc65442ad803e1abc3588b99171644545de422d83824464342867b02220f4c0ec801f173a32bc6478c15197a018c08683ad045a126c18085230bc215b40b88725103a1d4c1568c71049e0a1a180ccbb225a1b3452b422d997a32cc5f386c914c90706342867b02220f4c00f86b50d660cdc0e0812d187a31145c68c351812311c03380fd075a08b429280dd011617145b4422d986a30241d6867b0d06426c6218591189215bc3658a5283830444180822d00da126c2929153066e1a1433d83d30d6a1acc0e080fd01ba022c28087ab19ea44bc67c88b917a91eae35786b107f621b4440888910fe44d426383ad194108b6342867b07a607647f98683213616440e0822d19ea325c6798cfb183e15bc2d28a4f0c330eac15b8cda845b1a0c33d909b0b22335c35883fb045a43c489a86191942343c69083ad0ade286a38fcc13074e307230cc6b50d661abc35891350b4a329c1d68a25098e285c3c28500845b1a0c33d85910a0e40b435a85ef0c3244d4116810d1942343c69087ab150518663588a1d1192329c1d68c2c845b141c35885a5226a329c6348a99021a0eb40788a1f01921c34387883f105a1cbc39181cd045a05a20e0c6850cf60f4c00f86b117322e2c5d48f1f03810c0619b86850cf60f4c00f86b50d661abc5ce8caf196a323c60a806701fa0eb4180852501ba022c43c88770b8b140426388748603305433d8683213632cc2c88cbb0ade169452741118c32044488c82bb003e1abc3588b9917522ecc5de83fb0c2e2a9478f90471f822eba088ccd7022203fc00f83010a5e2e32180c527022203fc00f85c5060214bc5dd45c581fe007c5d9852fa0763cea180c525205a141c08880ff0c3207647f985a5060220fc38687a90e9e1fd4064852f034a17142b685cf0bc6092a2e2c1a500d21a1433d8181056e0f2a297c5a50a4a40b42838069003e1ac45cc8ba9176e2ebc1fd8465155214bc2e7856d0352417c0c0452f8b8a14ba180c5a50a4a141c3dd83010e3e33e46798465099a13ac5ea878580963cba180c5a5003e1ac41808ba8822307643c28c47186203c40888cd68f0b335c30c81d90a4e04443c287ab0e3e31a40788a988f5734740788c628a5f14bc251478599f203c462d471f8b4a1ac41804619803e0aec5ce41d983b20c9c1928c9683b32c7c65741118a4a40b429385071fe6007c064811103b2186461e8b8d186a0e9c15b8c3a8c33149c00f86190dc70aec5d446198742007c8788f1f056e14e42d28ca7074e33aa29ccca1074e338a0ecc5070a4a40b4064870f105a1d4406a833703b2229461a41d98a0e149481680c90e1e20b43a885270d0a19ec0ec83cb1f32325c6508ca709cb1694878449f893e0b320ecc5070a4a40b4064870f105a1d44386883f0e5e149c00f81d907f6127c15b82871731127e007825303a632842d28ca683b3007c15b8ba882231c4440e87f70e1a20fc3978507195e32d461b8cb91976314c2d285e70b9e15b4887401f803e42f43588443003f007c02f86af0d6207640888c3d0ce602347cb81dd0dc600b40178103022e127c67a8f5309ca138c67980db0a0e148428f84e7110a0b948958cfb010e089429c80c8893f007c0888673187a1ac404681dd022e2fdc0c481d90dc643040968089093e325c5a98caf0dda185c67e84ad0c32089467d87138a4e43da30cc05f1fcd12b628390f6893f022400f81110ce630f4358808d03ba045c5fb81891f7e077c0ec86e32182419c37a883f0e02127c10b8c5b19f23f745ea84eb013d127e0ec81111986007c3398c3d0d6202340ee811717ee062437190670de620f438f870b063e0224081805f019205ac28385130ada178467d411183b2127c08884ad1f8d14e602f870b0e1e20f441687c70e4614e46158a911a4d14e625c8532895b148487b4111893e007c08888270a3e17842bf87128223076488886af093e3d4c04884c3003e1ac425681111886327c0758f9703ba045c3c244ad83b2) (ReplayFast.packedGroup 6 0x114e04a8b53003e0aa45ce42d1812a197416882a1003e2ecc55b8bbc85a302545a9801f05422e72166c2a917510ab614d8310851b05cc093422fa1420b4a087c52521ed02563598095051a043c3418660821f043c61a8c450112025461e8c390d0a19ec62482cd18961b3415683cb1876112411742cd989230f44138c3500c6444461c8c47093e1c3c4168751055a30d40318c3d0d0a19ec1e58c3b08920e9c43988a51f320cf461b42ad803e0af45c6428d821e311404a8c3d222230e4618828d187a30d409686850cf60ab428884c918861fcc82383d2855b0224077821900c643e2146c095021e30e461880ef187a086461a8063188a02248888c49202643e2087c0950d66043c67a828d0cc21a0c6618c9719f616941448cdb19f61e9c00f8ba901f60c7c031808519f2127c386870f107e20b43978723055a307c08683ab039e05a40ef818504850ab607d852e851b043c04a8cf51986316c10a8c97063e018c042828919b6115467c8cc318b603bc83e82ac8513007c15e8ba8845f0e9c51f4111822210a4524408180ce0202116c2e9134d07660318288821f02547e380952222087c042801f0d6e1acc35786b103b2023c19e82e105ca0b9c0118259063208b407b81c501ba043c2928bb3199a347481682bd01e60b34671410f8d661adc04a86af03b2023c19e86b105c20b9412c8319045a03dc01182e72222087c04281c501ba149c292902d045e0a3415e810f0b4a2a6467580f3059b11247ca428d8d620cf4357808f05c20b9c7f89016845f007c1178ba0845b0764358833d0d5e023c17082e7012a444410f8085045a32846668c6300c6113c07781c51f2908b604a81d90d661adc357808f067a1ac417082e504b20c6401182e72222087c042801f038a08b429380dd01ea0b345d0422da222087c042828d059a03d406e8525205a021410f911105a21c2c41e8769045a31a407790c8859b007c5cc8b9120e2018c2278f94851b1ad43588c5519aa16942f78cd10bce2bc4550842916c5076604a9111043e021400f86b70d0a19ec35986b103b22ecc6508ccd196a018c12983fb051a0b3422985270bba171418882b10796338c29c84491429114e1fd8ca100c63334888821f010a3484229883f0e1a347424fc0f30a1a0322229c01f176603ec042872f0eb6127c173903d2176077c2728bfe859b32d466686b70d6a1acc358831517b60bac07282cd0eb620fc38680c91a3a14044d1852b13410a3665a83fb003e2ecc6668c63089e114c07a804b0b82149c2ee85e100ce0a322e0c6b114e629fc00f8bb300ce34842e585c114e20a3453a4453996a333435b86b30d624402180c711019108be66a822d8b4a0af408741d9812a444410f80850d6e1acc35881d9045e32946478c910a1203cc1fd822d08a6149c2ee83010b8a0b9c18882b1192a112443e8f94860332446478ca50d6e1ad435986b1062a14045e584eb05d6268a116c22f191e0fec04a8c9103b2019c358822d18a203d4025844f14e616941808ca6845f02540ec822f08a61a0e2938fc88c33142483d45c5809603ec033903d047a0202229c78508a5139608381cc88a71adc35a86b30d620c54280845307f617142728cd11a4e0bac2d289a68b8b1adc35983150d622f445f085a5134e41a4158810f8d0a19ec08744e58d6213ac4d18a8905d6169466a44538d6e1acc18a86850cf61ac46558bcf197632e42d284eb13822a245999069085e0ac41e58a44845f02540ec8067222208b407a804b045e0c0629385dd0bc20a362cb8080845f03d4031821f010a08bc1fd825305a21c3441f872f0eb60b34173903d051a077c0e881cd021a44d2168c2ad19a2319c69380ef20ad0ab628480c901e603c462a428d81ea414a117c6b50bde32ac6298cbb1972113c2d285e715e108b635b80950d6a1a1433d86b30a02083c11785270bc215fc1e9822c845f1adc35983150d6a1ac42f782ad07f60a342d2895f15122a8453989a7013608bc5e342ad8d6a17bc6558bcf18a632ec65c84eb089e179c56641d9a222087c042801f17322edc5ce8ba100c603cc28483fb04a603243868711107e2074397875b0f2a0b3417382eb05d22e145ca808b00aa076485d80f7170e02bc08381df039907661fd821f003e2e440ec844f0a4e178487083ad0afe2e2a116c6b70d6a1acc3588501041e0ab41fd811105a20eb46528c51045a2f2a168c6b1181a30ac1168bc2855b32e46298c8f179e305427581e3075a255a146c6b117c231a4693822d83c613ac4ae41d98d6a17bc00f86b11e3e2eec5db8b910bce2a82088c6af0d62289450e84c7142d025600f809505762e3204ac01f0dc6021408886b1012a1abc047833105c20b9c7dd8a7b043e0aec00f8bb3003e2ef428a8b9900c60762088c6b1012a1abc047833105ca3eec00f86b50d0a19ec35986830a020ab42938525022231246218c3d188a2e3461a8c47178a08b427583d3181216441d6856f1485044604a82ad0a4a149c35986b51f76140435886af011e0cc417282c1003e19ec3418111175233d467c828d19f633cc11684eb0b4a307c2c8856f16590ab635886af011e0cc4172802321d1044604281110d5e025404783310d620b8417382e51f7629ec816909b22420ab411682d11942309c6878d1d17b6348419583ad021a15bc073908285a3)) (q (ReplayFast.packedGroup 6 0x1c9641187b48e47208c40246e790861b9a38fc84310251c5e421880a8e271e6c41047118f361fea387c79b0fa11c363cd87a48e171fe440f4701903a1e0a37bc81d0e891b7e41f86de8ddb20fc3d046eb907e1d2a337c82b0cdd1b9e412866e82271c5c08940158dd60052372c6e500291b8637080148dbf1b7c00a46db8db60052256c0e900be12b2371c3fb043e0c9c21a45d580c61752364c10d00c23f7a359c4171ee11a0e0478f5e8ce7023c7b044dd8122137205bc08b016d02ce04580b287371a441cd439d8d220e7226fc09109bd138e04884e28c5f1abc317429580d60a52172c08f05c90b7604782dc85bf023c16f42e1811e0b82324c08f1e310b8e04782e2881f1ac420746338d5e18ca0bdc06902f506060348180830701a40c140b1811602c2057c08b015d02d604580b482ff01a40bf417d80d205f22b5c68f0ad518c635786308c5b1abc31643998d220e621cfc691073d0e5e3488396882b1ac420a44118d621042206c6b1081918660468f1083af02340eb41db811a076a257c06d095d12c603684b08b8b1a447a044ab88de12aa29cc0511e5d14be0358f0a8a57007c5d744e1803e2ea2265c31d0993021c83544b380d2069c0bd44ad94d201ca24fc069033a3eda229c5fd006510ce37b882d0eda0d42168c6370d890b3607b8242841701a40d2817a8413082c36182088563401c3ad42ad8c7e13ea118c7c70a6908b62e585c920ca10ea0eec5eb048d071603684b2838340143c9412d8ff21e5a088c3ab1f61043e3cd87be819320f43964095803e1adc342867b0d661ac404a81bf1f2e08b415883cd025a03245d98cf5199a338c61390c7089228540878b53196a0b1c15682cc821f02547cb82b1045a1ac40648c27218e333467a8ce30892088c00f8bb3011a043c6318fbf03ba07c40818bff1fda0ad4642410f819208b466682b119421a1433d80951f2e0f3461390c719ea338c2248a3f0d622854438822300c20c840df812d01de043c65a90c305ce400c32481c51a45043e7cc82c71fc1032604a81bf0d0a19ec7cb82b1079a04b404686b103ba00b4010810f01922d4c657861719fa0d0414a40c9812a03247ee810f17aa3efc0f88bf7007e06fc3398061045a330c1588cdb003e2ea4358808d03ba00b40ef8089192e0eac0888caf21860ad44cd4111863e03947cc82eb110d043e06480951f7e07c47ee8089037e1a1433d8f9705620f34096822d0d6e1acc27090f10992131c1188b530dda0c5408780610446044414d9069059a0ea463c8bf517a6011407281c0859b1ac44cc899708522672088c0951f2e08b415880c91fba3efc0f881bf0d0a19ec1e6812d21e21324263823116a61bb408786b50d6633041d48110821f1adc3598b53062a02243588c1d18322f945e18c15089200fc07282eb021e26fc4cf8433038108c604a81bf0d0a19ec7cb82b1079a04b40648fdd0d6a1acc22981118a020442064c089012a06fc342867b1f2e0ac41e6812d045a14bc064867318b6336c6618061042e08c464b8b5305361bb46578c7d0c2e0ba467e84ad200508c622a81bf0ce6085c0308089025a1ac41d5831f14662854264900305ce0b1c8618cae8193025411682b10a5e02240df86850cf63e5c1e6812d21e213241188b5305361bb41668f8704461bb40df86850cf63e5c1e6812d0206045c24f80c918b2313c5f4844907523fb2064c22300c203bc22780c91f2a0ea416890ce893f088c62a8cc118ea2fc41d4849e859b02247cb8c0d183214e4227810e84630254116852f056a08c2064c6b101de113c7ca80c9142a1c3c163882d17de1c8c29542b1845a02547cb801f059a2ecc67a8ccd184e0a94158911100c2328464283ad049e0a1c3aa87f90e0e132c7ee8fbf17b6077c2e0c08301ca0bbc020809c8997025411682cd003e2ecc1528ca1056232141278cf522223e5c6138061075a0a1c3a6883d0ed21a1433d83d3199a06fc09686b118c603bc2278a1506920b1c17390c319690b3615e852e84633e5c342867b07a602240df812d21e213242658f97059a444429c808d0d6207740818117046231446278be9075a093c0228287002a1b9c3aa42318d6202340ee81171f7e077c11191111f2e0b342e080ef089e03247ca870b05ce20f4861873f0462061c85482e917dd17061668c9117e231d4828824f1f6a14aa29ccf97181a3064608821901de113c7ca82e705d2430c60a452f803e2ea45d084e1064214ba270c0891f7e07c40ef8fdd1f2e007c5d08b8b21222e145c3832100c2088c01f84e1013a1c0441f870d0c322eda270c01f05ce0bac8618b9c821f2d4c35780651146309408784e08a5f3e5c00f8ba120e22e2c5c88223089e42ac5c38105030e007c7cb8b8b00c202247df81df04621d0c3a2882d103a1c8c388816b019215b428385130bc22eea295c105030e05a2088c11121e1114e229871e845b025415d822c893f112c7f64111898e0442229c3a9075a3252088c11114590b360308063182508b60df812d011a007c35786b1176619745de8617173a0cc486682e4812b007c04a822d05522e32116c095003e0b3404a82a904590b461748c78845b114c1fd82d1012a2d4c00f86b117423f1c24f822d05322e942248a72845b007c5d086b70d661ac45ca83110459139603583b702f5127e00f87131e3d) (ReplayFast.packedGroup 6 0x1882623c53f026e3daa622c7670fb930fe2a08f1290e721cc61ec8ad0da623a2201c2c70806187444bc7450f15220e391860290f7022c047808d1b9639640f38e0e90e7220c44b8c3d10f610a44394c3d884e10bc4594897987a30fc069843f187a220c62288969877022c0468c39987230ea622c02702f6060c0e38597011602346e780cb0492397c0f381a31c2530e661c8e1f03ca377244bc6d7112d30ee61d8e5e98871f943a14c3f8dae214a44cc6d5113130f6013817b011602340d181a90411220e013817b030622342cb86d5110530ee70981e71b9d30e60f081e31b6d30de7d7816884cb0994133868c986b1a3413384129867021c18e8718986317ac2ef44a78c1a129a617ce8303c639ba616c0890a261e12615c32b044e40d2613c24f04ed30960a5839e983f03e417d80b2983b102c0ed4c1981fe037260ac5250961304e027808098232d343698ae0981b17d43034c0989d613a46dc4c0387ee300c121841f08820acc1ce81f1178a104a602c72b102d300e1b7844094b717cc2fd8a5a94f729ec2514bff81ee36fa5fec50b09722a6425344c98c2e13225fbc03709d6027a5f8c5a50999073610e810d03992fbe886853297db023c19d80dc912301844484beb843a0734815816a97d301740194be7814e0c52158c31d06920ac44e64be5863a094417482ce97c704740c14bc38a3a2f0a5f0ce0d0afa38225efc36d083e0e625edc40b0ce52f662c9849097ab16e4056821297a717cc3024bd18a7a156a5e7c7170ffd2f2e0a38398979316bc3624bc7822e076a5e2c33b08892f0e2378f488f83180c3ca881689331f04278448f891e007424c4bbd80ae2eee279846909212ede3b3838497670dbc2094baf8c96200430186690ab12ea60bb8ba58d5216425d0c6a907992e76395855e97330db41cd4b959ee60b0a5c8c6a902ee0f325c6c72b0f111f0638f87c097171cac2ad4b6d86aa2db25c3c4190d892e1611f80dc96d304e40f64b67a0f21cda5b1c36508052d8612c82de96bf022404388db8bea1882450c8a10dae236a5a9c53f0b592d4619d840b088d2cce03187af20623e8481a800b03b12cb604580f701b92c7e36086c309f52ade02b80b088770fec21d4aa98ca22a2c2348f28954b41843d44aa381da03840758df09543129454cc8d500ed161e29185870c3208fc2ec4a919fd61bfa544c321089e10d2541c321089e1c640968434950316cc1094a7b91aa01d2534c04b0161298608e820a94af04740ed4a558c7e140a527c3a902d12926091836f03b512b62278219095929162bf81829487119c2c5882c9453039c02184ef0141289604280630656087c7d144538bfe114a50fca1f0a1a145c7814a1f9e12142c7824a1d830a3f9250bc5b70d89277607f8242938311cc238868c93471ec425149a1810e0c9c5f5499b883e0e5a117c087064e0fec1174993a0960b4a4afc5b109f51936306864c92bb093c86b89579f5a0a1a48ac36d072d2436286878491bb00dc25d84ef00ea234e4ee809e91971bf438785369193069c12148b98c6e18ca452c6350d8921fe2218445083621fa40cc32504a6021c0318818914701a406e488f81c200dc0394887865240d2442c3fb043e0732440c44510ff0dd4209415d82ae057408c839690fb118425148798caa037243bc58302fa21d601781c48e8308cc04f90610e8121b627c849490d70f141de868c90870d0c79b4841813a04f441fc71d0e0520f631a8632906b423411948338afa20b629181c49007200c2ea482b86ca0ff2414c4ef013d1b960b58f430dc9209e2338490904b00c424948238ade05c240cc7191f421d8440c4821874210fa40fc57f0301207623381c490330a1c3f982d2902716d4362480f84b609fa405d08b00ed08c63c28230900b04540bd48038ea61c041f543138a4a0372187c3130d820c3a185c05501ee0c2c3fec203015d1fee1a184448ff300b408f839904fd1fde3aa866e8feb3fac36447f387421fbe1fc843e8fd3422c86d4433886601ca3f2d08b00e51f6e23384948fab3ebc03947d18406081436244f988da11ac346430d80aa0c3427c80b28f8b08843c247c380e63ebc36444c9863a0ba412884c88f77039402082ef0f750f460be86a907950f261e4868107a11efe81784a48f77020c80547b980c63e723a4c0630e911ba603286e88f6f085c7f447b581da45923d5c50d21711e9e19090c8886f0cac21b47a58b723d523d0c6b11eb11e7e10b911c8f3b142c8af479b81063fba03bc05f00ed01ce02f807280f3017c03c407580be01d20e6c08503990a1e03182868143020c05040a38106028a167c087059d073e04281ce83a702140e944a580ca129204ec0830139133e04484ce8947019425144a980ca12a2253c065094d074604281d08517018c145428f80c60a3a0b8c06102e105ae030816a82db01840b6416f80c205ba0b4c06102d1133604484cc89a30224268409f8106027a169c08705a5134e04484d289cb069c2724797906a20a23bfc8350efd1e5641a88028227210408946e1905a1b8238ec82d0e391e1641e91048db720f436d4783907a1ee23bdc79f0f391d9e3cf877a8ebf1e7c3b3473d8f3e1cf23adc7fd0fdd1d563fe87e48ea31ff43ed474d8ffa1f123a5c7fd0f6d1cee3fe873a8e8b208c40c472f9046203a396c8230f85))) (q (q (ReplayFast.packedGroup 6 0x9601280d9151540862ae901f8ea2201a80ec521067a0b940188a8aa03704740eb501590621dcc32583870cda156a5c5cb8b102d404e019837d2017154c34650078a7e2d4c3f38558a0071b3c4bc4ba58aa605e45d250018ce21b127ffc5210cc1327e19d8c9e9ff71b4c36b8ab89ff3280436989e49fef1e5c40b8620955b10a45564b4589063d7256ccb450dae2b6257ec6d715f93fd61ed8a3a9fe71b6436a8ae09fe31b3c5704fef8d9e2c2270fc25f06720b9270dce1b0892387a7f6c0cf05ca00b40ed435986b20c627f4cc5d0bce341a7f0c6cf13e933360768ccc996b1ac465a49a1843e2682117c21f045d1fe608a87f89f3b14847ce474181c61d0267ac0ed19e9068619081a09973020c65c4fdf81e60d42615c06318552ff60768bfc88770c9c21d4fb581163ed27cbc0391f2d3e1e31c8f869e0703fc125404180823c0a658c221196132463478c90984f00ec61344a78a32129a414c0e710513f7619a8c1897d704345f54a4f8446293a46ec0e711b91eae07887aa8f4f03bc3d34fa38a123e8a5e5c41f17950bee07c82fa9e0b00fc7824d318b7234c2629c5b118a53f0608e8cda8f3703843cd4ec786de3f02642c1471909192619c86489b033b2476384b71b013f5e31e86350c763f5c06880b3003a138a7ebc6350c7619427eac05504fd3f46234856a9f9b18343744fc9810a021c5b144df819e034416f803109bd3f1e293833d01b9228630688a09f8b148c2be881c85e709cc1794fc1882e10323fec0f70ff92a86550828a9f7f1a2c1e746e995421ba247cc3e907ca23e27ddc48718193ee635186990d3e2dfa7dbc6a9095d0bde20982f70f4123f647e89e107ce247247ec3e507d223f27dac06701ea210a7d9c1ad19913e96127832b050d29a607a8a68833f013408a819f02ad3e8e23184e909993e763148a8a8d07097c3414f9986560e9c3a44f97832e01ca7c8c51f0bb93e3e08e90a29f1b18dc2fe84d90c5907de0fb81d69c1b16cc2108e0c9f17095c14a4f8785ae0c4217dc2fb1ee7015c0574f7180a20202668c60d19a13dae2dc82129ec31a3c2d14f5f8b6a15aa7acc6770ce216427aac4b51b493d2e0f980b09e8314fc2ac4741807e1d0279dc26b0c113cde3a782869e3f08cc3a3c7470e1e14d278dc1df18393c661d08b509bcf020c0448de69e2316641214f0d844a15bc0b54f0b84463572784c5550b3520d610b80e910693c160f380e3013d07d601081f5080e076a3a0c1e70e8120fe01f80e3107d37163568dc5097d35e62da854b0ad535b66b48d6d096a35aa6bbc4b51ab535d66bb8d75096a35e241ac18d106a01ca781c2ef01413a2e1d087489d13093c1434e81858e3c32731cd491c5e12e47184e5f81d60c7c3c288910de6000c0394e5984a61ee271dc273071a384e62786089c1f0c94824476b8dd61daa706c63d0d8938165468e01a14e02526d1cda309da34fa6f8c56d0bc1378674084b91cfd377674484b91d15375e2b484949ba718ec33048658ee621926e7c6ad0dce20ba6e4c7ad20623d0c81a800902d533f63488cfc9b8b1d2c41c4d5d8656451a6a9c7730719350e25b8ee6907f079c41f4d419a82398c0f28de09a83079c0f08dd28ccf19b4333857097c3064c0c68be09a6318fc056850499db093c6764d2f88ca1332695c2b90cc134a66948d451a5a078c6a14d299a5234c40f28d5c9a53079c0f08d2e9a4f09cc304483f813e20fc09f4d239a3a3632550c013000a2a82690c5f30c05347625c84bb1dc53466552809e9a2f435c37982850f09344e5db8bd29a1f1bb42444d0b831e3502684c1871aa534166828199031a064c7024d059a0a38740c88e009a0b06240cb8e3a9a030a3c7d9817097ab10845ea4cfd883e3c6a67cc13719f2311662282c299f71a8c3fb8f7699f304dc5e84cf58df21eb425c84a3000e01d2544c219151133b618f87b88223064408846e98dd20762675c2e505be339e1ba8ce38832103a66dc58319af06b40be4cd5849e334619681d8999b14c4405c80b0f95332602580f50101330e2928f4891d723c447783e511d5330606880cf0cb132f623484dc997717ac1244cb98646039481a4cb5815e02cc659c41b1e3532c62d281d2995f089c1979128995b08740868170995701841128718995303dc0f980ae994f1544652c4770d1906760ce817c9943088c0b84c9f970a322264dc7450fd920ee3b3883b0d59325e034817d004e037263ac09b18e932462a58c8f8d521a321c4c4830abe1f643ee87230ece181c3358388991b120c645c5f50c05199633286671ed532262d985ee990b0fc45ef4c838902180a63ec6c10d7e083c106805301651d363a688068f8317d43e0861a98f3108431f80ad062931d60f787d70ab931c602b80b698df35cc75084b71d4531ae74d8ea50c2e3aaa634c5f50c0a2ede5db880890d321a409c885898cf319c6e484e91b89319e27584ed1ca5314e048808b0056005c31b8c5298c7121c337c66f18b71d442ac4c598b72140262ac5b10c762152629c4950a0531463028c4f8e461dda43dc36302620e1a432c363070d2156048808b0a0121462fa86049097023c43d884b03c6079470c484b90f6022c0478db103c2375a424c85110aa212409c884a90ab04cc098886490a3211c428813710a90ebe35383ae989717d41638c49898e) (ReplayFast.packedGroup 6 0xe2609b83889e47024479150d588f6181a869c5f50c3930d63588c35208d43463af8808a19f3db487550cd84e631a285ac51f0bb142be2908ca51515424685a90aea0e309cc83840158e220052803c4c7090e3d0480387d9037e1d148488412a1931f8c3ff50c793820712861c4871e82430680f8608a17f1b5c566466f8d4614f433750bd8a3e19422a8c5510d1942e6261847b09f542de3f185a8a16b1fac395c72b1e812f162098bc5081d42ce41886aca15f14fc2d450ab841a084407b80b2a15314fc78950a787ca28ba47ec8fd13f224c41f18ac291ef408c47b88fb07be24124e9c9ff13ca0f7c4e9509b86f6103284ac08d0052411a811d02321364252852c6950d361a5c53250a1881e1044047837a86fb0234047841086f70dec1be8032a13b023404582109e033d4c780509b87ca0f5c1f1890ea12b28f41ec892aa0470f6c1f383e51215404619882de9fa301848084f6d8a7619b4811856a9e0f14940e24f0182f616426d2cf011e0e12dc6d24c9f8c7a2e1a1abc357057d00962af868f0d620244012861f0b5e17bc2cc8c9f0ca2138c06d8031005e007423a84691fa215ac20d81f10d8a18f416f887f1ed9420602980f9015d41b62da80ab091a1412823c413081e0cec16f4c9f8b6a18ec3478817170e16d431d85ef208e327a78bcf170d594196569809b137d411e06890379e2217ba7ebc6d715bd3df62a08dce8abf157c7f84e25888a103265ac53d18b7120c6468c5b100d2d3e29f853d169d32ce1f188f4995316e47be49c98daa1b5c57c4881852a0afa2afc55f0c76194435f861f0bde18f406d84e300620b7c00e827f08d200bc7eb86c1139240ac36786d3160e220482289bd047a121c1398159125604dc71249c98ca2036c271803105be007401784c313922204816823d02b208440df9007090e42124e4d08916f5157e2af8b748ab314fc2418558902f1ac4659455f8abe1ac426189c90c3e32a42d885ef193e3ffc815904905720abc20d823d0d8a32d481b86d3137a2c1c5868643102d40de5bd89cf162a253c13983e318ed32d636786d7161226fc496827307ce31da654c61f09c600c400e846904fe40ac65a90370da61ac482389bd208a32a458350378d622cec5bd89cf1952263a65ac6d70d9e1ac482489bf15a62c24654c41b0b66121c1398c7f0d8927262af902d0a7e412481b8ca9208a27248374ca98d9e1b5c58489c915a5327e012809115162aa400e80f70ffa32d465480af0cf2104c64f840e975f017424a4b9d837e0b042094b8b890e2eba4e4c4870b4f41943ec85588abf2dd44e48b8b0b4e40ac5ce86d30c3e16c409c855f160d2e764e48b8b0b4e2e74815504f89062b125cec139205a187c5bd89cf0a7e16c413985ef045241b42ad49c99716169c81581390ca2138c06d8031005e0b7c06d81df098622043619045205a187c2f7853f0452156c3ec87dd0e8a1cf44e4809b03dd2e2e5c5865106b63ffa2d3d02b0d9e1b5c5ce904f0272077c261902d0c3e26fc29f85b10bde08a42ad87dd0e7a07bc0498f2908f6169c58482ed2101413e36b86cf0986413a5cec1df098610645c5865109c6036c017888105822e72849c2df08192b7607b80ae9103075c440841093671b5c4d98adb15ba28bc139836307b6344a848c2c111b5423e36986cf12ed4236801898ea1131b5c5845085a0fa2cea840c13920a6303283ec6d715a541ee09b9050a0ef180c828d051100d41ce2438602902f17d413988168d4b0d8c35286e6a0e30d8c1c2455f937a09cc30f85ef045241b42af8483158541b63ec87dd0e461cf48368c0ca0df2c1c3698b7a902f186c40b87950c0941b60f7847b0126141203dc35f00f5415682a89f4a0d70d8c1eb8384a0d31b5c4ff50678dae254a832c72319151d36278874d1915418e3208660a0bf015405b4bb787b62edc7dd4ca588ea32924e4c9cf20b22722827d05d15a6026c5848273090e413a82ec6cf211d41662fd86430c350e2e3b3838a96e32dec3688b7092df1b5436b896ea0934124801c6d72005414e40388090ece1d44829838aa0af0d6c1884ff587ca3fd282ac64313dd414e336855ca0a31d442af504f9f761d342784b7388ee180257ecb730daa2bf2824c98f208f1b4c4bb504595a22f9e3698b3a973b1b3c36b902b15a625e458484870272236c5ce881697172e2c012904508322f9c82050458832103433c8b8709ea41125f3c0910a420d0c5f3488183ae2202822c35b0629410e1a1866097cf2db45f380dc970f1ac45c3504186b619827e8c091006605547e8503b902e1e546454b8ba0762e2a81ec23d0c3d40ee7f890378b72108405684c30c3e2aa469884d508f6125402d8211037e401c816d02d0da61b3c57a502d95ee1b5c5b74b8b97163fc67f986d31fe13fce57186d716992b667f98ad897170b04261902b16ea169e2d386d30dae2dbc5bd8b8b131d169e81686cf12ee2bd409c85a6a05b25e457b8b09171704e429f8b8b11b52dd682c906e8c3f187c363c6d50dae1b3c580461f8c3e1b4c36c8b748c3f2c543688afe8b4f14fc2ad87d90fa61d143f1861f0d8e169a5b9cb110db22dca815d0291fc31b5c7f0502994261b4c4f949eba0521b5436b89eaa053282c36c89f29423284436b89f0a04f00b401782e501b62a2a812c02f003a0562811c129070d)) (q (ReplayFast.packedGroup 6 0x33d27efc3231fbd10ee10f843aa20f061c8ad4a1f8b7a287a52ac0ad14a94076314901c9f0f10647c3404181ca01027fec417220d067608a819c9a2f018c68b4dc980c23ff2541c219150513fe0308dc889fb13fc35f84fca2bb0e9c7d247bf8c1a1efc668515b842e440a8acc4bb007a01d253dc18d19ea12e47a1879f0022000c53d5157a232187a8a7c22b0fad45360268080a29720043045147883a09ec1cb514582720b0a8a1c41d0d89450602d8490a27f0dcc1cc4f699ef63da416147d78a7e04cc2ad87d71ef5306619b8c1894771b5c51d450381160244281513da09e402a4ecc9d9147e0f6c4fa513b82e60f3a89cc3cd0526110a89bc29b079d44d633f8681024d44ce5358b1507ae284a059c0f5016544c636787eaa0471b3c36b83db147d275e4eb8775a0461dd24ecc3df07ca27624e8c9d113a522ce36788b2a25f2c3c2fd8b12a25b1a2433e83cc91671b5c459512b8b32187a894cfd90de944960d683c8a24314fc2ae49098852242288fc05b02b13b6676c8b14a23b00cc0ea90a08aa31aa42a84b599f722d62889c657222619826b2c6570c5d0bc616382f09a931b3c36b892c9a1334146b28d091a91446e8038094a2331ac420d8be6a22f12745ae4c478122311a4cbc42b0852265a88ac33105c1444e19883370c5d444619882dc880717ec32184029053010c414510f84b20b8a883c36f073126a608e817a841f26a41074c4788d200ca3ccc365188d1c4e32787130f31440e082816a943f144c50f50fb8a4a164287ac0f920a943c619d82e4951b2a3404a447588ea1372864c17d079d3b6e86489ce9db32ae42138a6a991f0db464743d187a20f226c3cd871db212dc76d4de19bc23592803cfff0ca1046e08d9006a1db00e403a50e788ce41aa872ca45037943561e781210d1943265c082c71571402e354900aa14f18cc32b82dca12b050c01941fb83f61b12835c37106e600ca827c377209d41566608660a09f0de401950299f06025272fc0631cbd401e53e842f147927c682a89f09feb05441cf4fbb8d52154c1bc868c9eef15042e58f769f6f1b142d9861e9e471aa47bf4e53815a3162727c17707911fae72787eb21aa284a727c92d162a0f9c4fa47eb87ca1faa5d4c5a31752166a50dc4290856286a48dc427123529be355868c944f29bc2178a2e823710ac2148a268233046408d868c9c2718e435786c49aaf1a548814c7d86f20f2a634c23b01b929562dc8a54845f094c1174b598d2e2d6261ac63908421abc5f3c5b30d892e1620d90f1072d28ce79a8aa909aa3cfa4e8d0a707b6274a4ddc6d7157526ce7098384920f394c6ab84b91c9d008e48389b30d1e187c87280230b26166436786d716ea24b45778ad3158a17d41f386991e2e320a483c9bb205523de2fa8c828fd727d41f489068eeb23dc1f483e113a110f61608ff4804726ec4d9868f0c3e164c2cc90e518d2008c8158fbb087a0dd47918b75037e1faa21ec61f18d20dd44d9868f21ca008c79189bb0b262dd48158fbb037e16cc3ba856b08f64374336843c8eeb2dd48158fbb0a7610f68168775164e2cec24090c91e25008e4dd861f1366164c34790e518d2008c5ba902b1f7607c40df85630b3216cc21e87eba1aa1dd681686d3146510f62f785bd20563eec3ba87eb205a16ac51984c717cd008e2b1841b06ea4254358861f0b661a3c36290e50b26103c8238c35087a008c0188fb709c631f42f58b850cb614a263ec5b3139631f2634c9bb0c3e26cc2cc90291f762dd44eb8c6906c628f43698a6a9f773eec13991069feb130c3104fbb93e609cc4de4f238c3e16cc20d9047003642aa67ec467095d318e01884ae93af408c4eb4bb78bea186a565c5211e45275e47b89f307ba275a4ddc9bb136528ce5768ad1162a2b0c2e590f4939743fc2f749bb88360dbc0a890fa9367272c7fa836f06ea26ec7fa837506de19e41b089cb0bea26cc36b90e518c628cc29f8cfd13323eec5164a33936e28cc5658273176d318e4f489d113c614fc34d8c6293673fd41ba836f13961b5c4d989e49feb2dd44e586d713963fd436789be9feb272c7f88ff50d9e40b48158273209e3d027fac6d70d22439420d86cf205a401c56949bb8dae27c44dd8a3b04e63fd41b1869b10760e1267ec5f521cd3046879839695cb14fc29e8ae4939733f433c90e506ea0dbc608902b139640b488482731e82299e24390449397272c59c8b6b14ce41ac5884cfd96ea3fc467e841b21da40b480386d315a1442e453853499fb2dd467e9109937a441e36989ce99fb3fc431d86b119fa40b481582731e82120c882cb27203f1b4c5614f41a03e3d02876d0ed16dd43d624090f4a2071a7c3508a50a20321743e450ff81a2178287ec8830fb143ee1cc82b3073943e629f85411679326e64d8f12a1bb43741c24f01a17a3c02873c69b21cd43de245856aa1ab2c541f1894e8eeb1e543ba838d070a04a433590d50ad543d660684c70ffe1f8c2d550f384f209f401950f18f4207c41cc45e98bd2321a877c6a907e63dfa876d007167543a631d8504a1a71e0c37f46638cc6181281dd03b21a5439e1b183db1b9d2f2e1fa8bcaa1cb18ec40b50e18986236a864d0c9181942de85b87709f7709cc2438fbb21b3436440350dd989e3032835c48704e641ac3bc90d98ea23d0280fd01f1819) (q (ReplayFast.packedGroup 6 0x120c848892486131a3c35d889484771a4447d80a981b204a435d86bd0d222b6c48283830a52084c11d8cc9061202a41578c8686130abc5c940a981b22b6c3488905070608ec4a380f1015212ec49840a98d222414347893b027601cc37983470d7a04a435d85290426024c097884d109e252405486db0bf22d5447a8bd50612123c63f40a9868e1af435d821301262524347845f0bee2d5447a8bd5061202a424b8c7e96ab0bd48688606928f0abc626423b8d7a036409486bb0d222b6c482852904261a3c49d813b1282275c11d83a116aa3e5c8e880730de63f4c7f591cf128e3194605858318be142c25c84a318c2118462e49478d7611546678c170afe17bc66985e7128d3e5e5c78455173d2d5635e81290d7614a4664821295b703640c5819518162b6c1f1823a95b71aec3478691140615fc44ac5ef0b4514a68e18137027223c211dc68f125604dc57040d981b21a4481540d981b21a3c56d823b1f5e24ea11dcadb030a0e0c44a80d90a520f5433886790d1e1a4457089d107ae08ea56dc0d9112a04dc8ea897192561b4c4a7496589862eda11dcf7f02ee0a74154823a912b03643478691167a2d54501485381f6304a06cc0d90d221b5c4f391d710931a448e6423b972647445c98f97181d03661f283db0706475c0c283d50ce219e4347823b15aa28bc44a8f7f02ee2e4419f829d055203645c98c0f01be3e5a11dc3e52046240409483e50272214c424838323ae0f5433886791efe2e4419f823b01b1214e35d86bd213a214a11dc0d1047603ec4b28483053a31fc5c98c871e3a227e25c8c8090930f941ed91d707aa19c433c868f15d228dc44f8adb1efe2e4409c833f01b208ec4b8455f8d22157c1f38848a3af1a4489848fb8dae23ea481c69123ae249c1f28902a3af1a441f383e913d943ee26b862c81b319c433c83d51efe01ac06e85290d7206a433080d90ce219dc42190fa9f5f0f8c5704f979f2e04147d7816ca39b165c4f54c6d820a08940b54b5593a604dc4a0823d16a924063678aee8a5314a448091d707060f543388679055e0a8c60783cf18da47341d58a50a3af0f5433886790d22280c4f383df05460f3c4ea49018a5206a448051cd87b60f9451849018d220abc2af8197239a0e0c501884987d2279a2afc691120225041f289228a53475434882a30ce219e41ea82bb055e14a41e589d68a53212407f83d50ce219e43478691066a275c12583cf0bd6160c45188fd23ae065c5da8bad096a2eac247852909ae157c22145298cba14a28ebc849066a19c433c83d50d22275c1e788a30d2223f419a868f0cba110c29487eb0abe135c24791d70706473464384bb18fd475e34886cf120947562cb861ea3a70cd42224d1983be34628e6c2bb17252d568e68b54a3a303b40758ccea39f04140b64255849e09541c2428b849e0a2a8e6c6d915d9472e335838491e71b3c47948d591aa458a7d3cfa70c05318602b868f18be2e3c01c80790de63f4c8b191cb18c213cc24b4d1981ce458c2758d18a397458c22f84690946142c68d51c78446440a525c0ed22b1274e34891c693a327444e98a4b07ae2b828e4c6750d7235928e3ca030d1e2cf409c8984a38b1a3c3ed51c38d1e1a444ff893b026226028e0c981026e254a424c1290d761af43478691213a21228dfc17b118300b414a486982521aec35e868f0d22427443488c0a37b1b4c5ae4c698d761af463480dd01f2084a8ddc68f0d222b544f3813912d541fe079907ea3731a3c2108a16a36f15f425550d58d1e0f3c86a8c9102f9209600d8824a35f014c05b513d81f6091260cd13d006529e62938c188ed726e458582c714f10d2602f806100ca356213bc0eb063a094401d82e906921dac13b47bb889e0c843dd50dfa1be435a059c6bf0d860c52025c04b0165397616b8411081a048c0eb4dcda35e37340f28e5ca36b1b6429b51b38b6e15aa48ac3ef122946c635e86bb041946be0f38dcc91db23bc47883df11d946b634883990d6e1a328d5c6cf125940be8178e0ea3532c3c53c842f14713f3628c8fcc9cc3038403b4e17867a0b926efc66d0ae937466e881e503c2377a6e8cdd103ce39826edcdbb1c46078c70b4dcd9bb607846e651a7807601d28d2c02b0925468e086816a9887099416e4239988608e28d0c51f1979467e01b8834a33b11b424950dfa1be0d228cdc32b0f09466601b8074a32f12e47045195803246521ffc36907fd342e0ca82291a0a342c684507f864641fa158c25105d20ac28cac02f0925238e10b88e302d1464e0c3818f1b693e56043831d05d23e528c8c31d06a13abe7578ea3075a3b7a757c3ab07523aba8c7c11d02f9463607d824aa31700640405189966612948c3c00d230b004c3dc51838a36194a8c0ccc9057d45fe08a817ea2e745cc4e1517d8a1214ca8bdc05d04fd45e6835803302820e628bbc417073945d60a88bdea2e71b5c4d851718a3e13722e6c5cd060145be32a862ea2db0174623516b83e6076c0108b2ca2d303cc299512780be449a894c1cf225201d28b3c3ab0ba94596047833901b9458e28884650945458617082dd04ce18b2411c2251045184607580768ae704142a28572850b0a1430847bf8a32093c3df46e786ca1b9a0cdc0ed01e2066a8afc68f0d1a158c1ce515b8ca218ec5544ceb867a09946754cf58a16) (ReplayFast.packedGroup 6 0x142404482bb1b66302c53090350436085c10a8dc1189b369c6d48c17823a06b47f24a61981640c48b1856d212e298410c8217042a36dc6d38da917c60e841e08daf1d12303e15a8dac94c3302c03280890a1203c43c28a6096e3454c6dd8b7114c236aa5b8c7bf16e12eee04482bb1b66302c3df8dab01e2142c032821b0f0a2eea605c31f16a92eee3df8dab057636cc0788a618ed20af41548db51b5e115487141bb849e0c7c285806501e6034429385211b8236f40448a611b56086c2f38785206a1cfc3e39031177612d46dc8f71037606146da8455046d2eee285853122c630242b78f71035a369a530c0890a1601943df8b710f5e40c47d09035050e089411083a11b4e29846d448998f7e01946d980f3007601dc3798fd31fb622646d7831f049e29941438dc30742149c2908dc11b7a30b48b18225044215b46d38be31b5122663df8db301e600ec03b86f31fa6141c52c8dc30a4e14846e08dbd0112458c2b6856f1b4e06a48df918f078236a46db821f11312ece07d8bff1a5a1efc01d8b089753060c6d34351857636cc1a88dbe972b0aec6d94b7188ca14448b184a5144a370c3068b55855236ba512c56d16aa2dc45128da696e315b42b78c311b81289607d81a5231e060464b8da907420cdc1a1833d068236cc6db8db11b5e36fc079825314492d562b685271b8215bc6d381b702fa2cf600c8f2e961303b403b43518a7236e423083508f7f12e425a8d2d0a7236e21a8c7bf06a12b6e174834c957712ac6dd4ab3810e3962557cdb116a236a2556c01319a12a7e5328a77856a34b2532c0f3065a297e25c8fcc9327142c6df48178452085c10a8da71b52047480d8f8508363daa05cc4e7177e02e46db821f044636a46d3901b023a205c7c240b98a3e02e406180d70886185431483f90a6636c44c987c886a30d446964a599b660d4619180f309723f346d7850b053a36b401d80770df61bf43b7870f236a0d423dfc32301e60af415482b51b6a36bc6d6860d0f7e335425a90971b721db429c835108aa36aa528c81f144606b46964a23897236fa0d3ca231b5612cc0d3811d030236a41108a4d8afe3702511c2151b5206bc4d44a2199a236ea505cb950269281620284210ce527ee2f58590815318f41ad80a893af27245b849d3955a2c1a4e8d1a91566109c53249ad94be2c242138aae933f267c51b842f14ed267e2158429144126768d4842b0852288a4cbc5810af21a324a3c91b1332267c21789be9237265c4ce84271359132e07984ca9223212448d892c90932124488411b82363b62490c0e9210d24265708977027227ca481c58f0d1923ee2dc84fa91c7373470e48c38896113c6e68e2a91330c84893480b81da202c44c48a780ae1a3c5dd415b80b6056a44cc4e922f9225645385329113015c8e2486988d21252426c89109fe212e00884a2909324244854765949a2a5c2138ae28bf32a7c529842715dd17a64fd86d313c1101e2038f888abf34146848d0b1a8a062c6a7455b8a7e04cc2ad452d858e0244045808f011a026c6f58dcb098e071c44443838dae2262104c08b011a082404783831a8d14a673e818d1c850e0e047884b1c32380c0c68846861337640f28e5a85eb35046ed412f825e0bd469982e91a6d0bd617582ed1ae108e6069843e84270244047883c8277023c0468417176504be69a8d6f05de35ea06ccbc30a0102a620e827b06210156094868f0d220f5406c80a90abe0c241f28055025e04ec2fc89d082771a3c56a412f80aa0d1c2af830907ca0f6c1c180a901b204a435d86bd025e46ec109809306b626d417a87650f2a2ba455d84831a4d04be2cb83d5025217e41eb40558d7a036409486bb0abe0c241f280a907060f6c29491bb04261a3c56a8139025e04ec57481851576120c296805518ba331407782b50b362eac2f1823880ab1af435d821300aa1a3c348848f092a2f540188fd48a5b06143478c73189a321c63f80f30b36015c8e285e31902238c25c8c0f035a2e4a294c3d50b2e14a41ebc6d514690c262af8383015203641ea81290d761af434786b90d220c245768b0715c2165c09c8aff12ee084c56184830a520f5c02a852d1a062ef424a80311faa394c247452d8d7a1aec10980550d1e2b845838ac309061a442968ad117aa3f5415a802d006206f452284951fd10f5e2f48c4c8613036409483d50152157c1eb8309109a212444a8383189a112c63d83350d7a1aec10980f910d217e44618c6911862d5c35d86750d1e1ae458d859b090617bc63f88430a3e110c247862d1ca6008a44ac2af061121361ea868f0bf22cf2424c1290bf2274a184c3d70abe0e0c05480d9061221241ea81290d761af4347884d167a2d5c4e98b1b0426120c02a88951f2e12e447d845518ba1f6c62f48fb8d1e33143ed8cc6912b19c433c81ad226d213633886791efe05dc14d81bc909331cc22a8c4c87af157c1eb80a914a2165c36c8a588abf02a4348855f1406165c50586d90d22157c4f945f98ce219e47bf8177054206f22afc55f0d221b3c502455f909202a2294c6710cf23dfc0bb82a903790c266328455199d08ee2438c8a81530364054823b0316065460586bb0d1e1a4433b89d70abe160c2bf85ef175108ee05480d902521a3c348823b07ca248409c88eb236206fc18485bd0d1e2484481869111fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340481a90310b9e15b42c18dbb0c1a461425445cf823a36a404280bb043e0a846d780631a021c64385802f0bbe37042e7860d095e36ea2e7c6cd0176460c30a85ce8bbf0a846d7811d1b52021410f8d01005e20b46dd860d0bbe3e646da45df8bbe06bc0c045df854236bc306811d1b52021405d821f1d15173e08e8da9043e10941508daf023e02ec01684351b623404559443585ca338c16f42a185420a966e68dbe85430a946dd8065023a36a446083c11b6e087c1db8db5023e04845e08bbf078e1a341d080850176154c6e18dbf0a161c6409684350892112c6d98dab052e0a843df8dad1a5a00ec8934435843e02ec01686e3086a36c41fc86271c2d154e6df8405855234b41bdc2a314b10a9608e8da911820f046db821f076e36d40b981790742021405d802f1e0e12ac0e28dc31b7a141c2918dbf1b8237342d286cd11a2251438c812d16de0fa421c40bf89a60fe468440bb863600b405f80bb052905c6411816902e237042b685df0bd636ac0c680c1a3260a9469640bb86f20e841bd8dc3018202fc05d8bc1177e0a8c6d9831d064236c46db862707820f0c1d9868d1b4e36d40928da91bb606443e1803b1ae10ed60178f4886f72d5405f40c1817e03045aa8dc2818302fc18d8103005a030429285270a4236fc6dd8dc11b7a0a541d080c706f6369c2b788231e8a458a1bdc02d017e0c6c14a8bc1177e047409083c7078236dc6758ed8818f12e45dd8d2c81830c6c32c40bf86360084013802d1b5e0c7c1928db31b6202fc0608b6d05bd03066d783251b620cac6db80c1081600bc013802100320dec05f832d1b8600b45e08bbf0c4e031c6e085e10aa6404c2c68126818f36bc1928db1065a370c3148dbd0c2a0cac6db80c1081636a41fc831f1b66009c05f80211fba36ac6df80c70186040c2f385a519621cd4087871109a613442e7846518120bde2b6881d1b7503066d7832b1b6e0c947f18db0817f36bc1958db70636110c1968dc30a4236f42928dbb08ca149c6e08021064a36c418f8db3065636dc06380c1017e040c0178019004e0fe41bd840b080a36a42d28cb10e621cd408784d30c2a0bdc6d6824f0dc200ec15d8d2c853f0c6c5e08bbf1f1e0ed48518da90302040c08f85530ada160c2c28dbb0d1a12e414f8dbd22c61ea47ec8c638fde32c214fd0a3005e318c6d98f7f1b860cb414f8dae9eff14847b5c6251515318e191831d1b863e746d8426198c62f045df826104c6265a7a6d0d71ae13b661938db09cb70a8c6d744ff89fe128a72cc70f0a61373607680f11b9938ae25a887c9c3b0af48c94e19857a36d2707c51b0a26370c6de846f1985380e1578dac9bd709941724ddb855234b26ecc0ef01d637366d582391a59372e2978db09af703ac86b4d71853a36b26b7c2a71b5d353e2588dba9a03146428d85151b7637048db8dbc995b0a9c6da4b558646216a512c29f1b69170e40e8db88697142423184ce8473170c6dd8239069636da2e1cb550b86370c661801d1e5d170e15a8dad0b8636dc15e8db522ba425c3b682bb1b6611241a8cfdf1b7d0d2e154834b1b5d08e61a88dc3055236bc15a82bb1b5a36cc11c81bb1b7d170e2e1823890b70a8c6d9434b856a36b415e8db522ba425c3b682bb1b66112419583511b860d2c6d8833d011e03ec0338dbf037603721a5c2b51b5a0ba41a5423981f60ad46d6824f0502019c5f68db1064a0aec15e8db3061e340417482870e9e1d4c8258f43139a0fe46a78dbb06a2370c1a1899301ba289404680170472216c6d4808102ee32b26a7c06701f62fb46d882b51b5a0aec6d98325049e0af41408d01050e1d3c8258be51a9e370c30b8cab978636f22e1cb550a3a148c283806701f6353c6e18b95065a0ad46d6824f0502018c6de80891b8236fc0798cab1b72302415e8d01050e1d3c3ab909710ba1c3c81a8fa30b863cca655cdad049e0a0407d8f71057a06946808da7050e3e846554d4f8686330c292802b01b934061d080fb1b5e36d41d58da7041606948c5428f844601841d68d01206a420c84b800f051d3406004800b1a01351e079831b067e0cec6d78db1153e36b47078f4d15b535162be8dc09a83085c10c8d379b4e0f046db4d35863a2b6a699cfad00ed31363fd8dc2975306140c68ba582f6369a5b8c31d05d21fbc4e643138ada15bc5d4416d867e2f045df802d024605b4805829482db040c017802d02be02342b6833f00d62f045df867d052a0e841d98d331b6a36c4189816d0e4e1ca43b787b1198636ec5d288431982037c1af86251b6636f462691631b561efc5ff43139b4e063c0c88dab1a5a2dc407d83130b2134ce1dd833f04be102c172862720163e120b7cfeb0a5e0e841e083b31b4e36d40c8816e995b32b46d34d0b9b6a0a646d64d098c2a0b92682c06701fa0372669cdbf01fe36ac06f80d11b7230248ac84bb0dfa1c3c29885e30bce17646e04c9784320c843c24c819b520fe40ed4c7f8c5242ba63dc087064e40d2639c1771b7e142c2848dbb18d312ac6de4c6183523f925f4c4f917d100d60358bc1177e435c0398dad006a095c01e803309f236e262ecdb5076e369a626c7a71b6e464422a8445076636d25b8c1b70bd64632530c0650a1202240788a611776370415d8db31816313481a878520622dc2626c217042a3132530c0f100ca) (ReplayFast.packedGroup 6 0x2fc6d3821d0176018420a83011e860a846dd8103005a0d0414a83a1104637042938170882b0a843d441dd854236ec05f8da7010a087408180bb210615bc6e08dc9030a01847928fd9110a0fec0ef8a8303ba36aa1dac3ad0ff636da150c02f05423d221a8c03d1b9a202c2998dbd09ce3c82158c40b1b610a8615883a1017e369c05d8103003200b406d80d10a0e148c28e82951b8236f46df8daf044a02246e683ad075636dc6da82a1112206140408c031a5a06346d542a1805e0a82158c0bf1b4e02ec081802f076a141c291851d1b8236f46df82250112373484182a18ada12ba117c22f00ed0a6e308822f800a0a1a0e4c5230a3a37042d28dbc82eb0eb414340bf8176040c0178bc1177e047408f81211b52021405f822f02ea370c19b8343067a0d046d98db71b6236bc6ec83fb00c607246dd87311b8223446de8cb10a263f3a0e4c0bf02ea370c1a08daf03920cf46d883371b660d0c6db85d5074e36d41d0811d1b520fec6ec811f082a0acc6d6830f05d2246c15841c9817e05d46e183411b5e018c08e8da9068636dc19e8db107f6094c19b8db31bb208bc06d8085017600bc3a79097209640d416985110c2a0a6a0bac2a10e9e02fc0e48db3066636bc1988db104a605d451042a1823a36a405f81c91b660cd46db83311b620fec1998daf04a6036c05d802f20960b4c30a861705372a2c6de41c9839205d46dd41c9839236bc14d8d2d00be04746d480bf067e36dc19c8db11bb208bc06780850176040c28c871913421dbc0ef8351089e11246d588c91b690a6e08e8da9017e07246d7833f1b6e0ce46d883fb1b6e08e46d5844f1bb20ac414d8dac8393376411780bf01b604746d48085005e07246e0851b054234b42238f491b75111e6ec860d19da303a150c22f00c604746d48085017640d481887191f4205d46dd860d19a21d240098005074212a47f3856d030a06020bac0bf01b621dc01781750389072668080631bb208bc05f811d1b52021405d802f0e323e841508db7045e04746d48085017602fc06d802f039236ec30687491f320e846da81af103d0a8606d833b1b62094c66881c91b7508be05f80db019e04746d4802f0042009c1108215043e37046d58db7108608e47ee833f1b8634b46d98daf039236ec5328dbe8393162c0e240bf817e07241da8dba8393111c6de81c91b86009c01080bf01ba037c1178db7054236bc031811d1b52021405d8103005e183428c84d31b56085418087190b9e1d2459987b90e661c2c6e08a8b0742004c30a84a90ca6172c3f781d289a7037c11c8bff09a31efc7e68d2c888f07246e18515004e008405f80dd01be08bc6db82a11b5e018c08e8da9010a047c05d810309a236ec26981791eae111c6e083f904423f3c65844d389a236ec05f887489a307246e182a11b5e18342c741c9804e008405f80dd01be08bc6db82a11b5e018c08e8da9010a048408f80bb005e2f045df85df0c2a19346de84d111821a3431384451b620e840bc82530baa1d3c84b904b10ba40d416981c909a5134611784d11b6d193631284d10d19177e05f822f01ae36da2c7c027004202fc06e80df045e36dc1508daf023a36a405d81030a22163c6e085cf042a36ac11c8bff0f7e1ba469645cf810a1d248c483a114a1163e031808504421d2418083a10e66318a269c61509a63c1c2328dba89a30f1422240bf854236bc15280bf1b62141c1178db7023a36a42688dbb0a4614742928dc11b7a370c1108617103113466df82a11b5e0a9405f8db10a0e08bc6db8063023a36a404280bb020613446e185270a4237046de822106021c643998fa119621fcc2ea44d184a6141c08e8da901760064668860d0eae2acc3d882210b1e3704232851f1b7902fe28382a11b5e04746d480bb017e088410a8dc11b56149c29182391b8636ec6df8d2d0c1a1efc37440bf8a0e0a846d78063023a36a404280bb00320c0438c90350e2a1ccc7d09031021e02fc6e184d10a3a36ec6df860d155a163e068879d1a5a06b404044d1823a36a404280bb0a0e0a846d7806306021ccc38a810f017e370c81a903101a2040c00c802d1b7a134417283f9196237042918dbb1b7e18342329155094a34b45288173010113466de8dc30a0e021405d80630e2a043c38c870b0c2a13442d28dc10a4619346dd44d18a0e00bc00c84d309a2118c27384931b7102fe2838103005a149429385211b7637046de85a51962119405f422f854236bc031811d1b52021408f80bb020600b4212821f0b9e0a943718733045e141c29285270a421c546dd8dc11b7a043c2d28cb108ca0fec2ef84d2845f00bc2e7858f054a04746d482a11b5e047c09088c10cb2018c5e08bbf0c2a240c3468627045d240e2c685e08b1f173c152811d1b52021405d821f054236bc031802f023e04844608715021e1b8c3998425020600b45e08bbf1b82240c6de85a519620fec6d884350c4e185434684d308ca36ec2c78f06920736a454580630c2a18a4117c22f1b6123065e08bbf1182370428b85131b7636f4468cf071efe240a460c7310f53264c6dd47318b163c1a371c5cf054a04746d4821f054236bc0318085017600bc18086e31b8236fc28585091b7636f42c584aa8dc7145c6618dba8b9f0a942e745df8c2a10d46d845cf9b8604746d4821f054236bc03180850176)) (q (ReplayFast.packedGroup 6 0x5f40bd90a30ada0e846db84a3089e1eb481886f720b640d411a8a89010a077c64040c79b7636bc0638dad049e06ec6e18a6519a234b484b82390eda36ac7ef84551c31031e18f80651b9a141c0108a9f1b8614842938dbd1b82022423280c7024a1c643c290351f421bcc81884a306260e841178a76824b008410d82251b56369c11c81251a5a458c3d787b11f421bf486d822f030a05b20ddc31f068e14846de85271b82031c0448dcd0a0e036c0dd8d2d00762264893821b1b55082611282271a6d07761fc8a8883ab36cc0478291052636d422a81c11bb207546db832103ba0b7417390df1ae107760e08d410742376401083f906ea2a243c9812d2116403401a83c71b4d07566da84550382350411483a11bb201bc01083c107860eec6d381bd201a1dbc0ea8db1041200d437986f91fd61bdc36489211e3636a20eac4551bb246420e0c18d033231720b8c24d16e236c20b6c3a102f505962338cc2824b00842b680c1835205f205fc05f0a5e3e2c6d88dad010e0c9c01d8fe6817718e418c40b99aba36ba010c2a11b76264c6df816d1b860ed41528125054236ec05f8da70176040c0108dab042e29ec4488e1d1a5900860b68dc3076a07046e082a5024a03046d782a11b7602fc6d3806101760084013823914f21efc6968db3155602e43d787b11f421bf414d816321b502e61508dbb0f7e05b46e181c11b8208e469680bf1b4e02ec030812502ca0a941da8aab0cb6149c0179163094636f400980b909b905b66df82a11b7603046d7860d054a049405f8da701760aac10b8dab047213420b2c125018236bc1508dbb017e369c05d82a502ca370c306828f1b6e0cd46d98d471b7d059609280c11b5e02fc6d380bb02060d0c19e8db71b62088c1d68c06824b0a941508dbb017e369c2b680c11b5e07046e080bb024a085c6d58239082a34b46e18dbf0f7e3f32092c0c11b5e04941d081651b6e0a846dd816d018236bc0ee8da901762acc5a88db082db0e843068c4c824b05946db80bf1b4e15b40e08dc10176040c0108027024a370c1da8415108637246d5865d23260af40804165854236ec05f8da7018236bc03080bb075a04946e183b5206a422c84b8165093a3e941178a771b59059605d80c10e9236ba092c0c11b5e0a846dd80bb0c1a1d241508dbb018222846d740c18382370409283391b62021c05d83331b66376405f8da700c20cfc6db8223206a401406d810302ca36ac6f888910f3e03020b2c2391a5a049419983411b860a846dd8a591b7d04960e08dc103ba36a409280bf1b4e02ec0818021004e00b4152816509a6370c1da8527052a03741d09083044636dc0b690fe82cb36fc1508dbb02ca10146e14165817e369c0ea816502ce07046e082a5054236ec03080bb02060ed429383011e8605c20eacddb017e369c2b68dbf0382370415280bb020600b41d481d5042e36ac20a8dc31b7e0a841bd8dba882b149c61843a9854236ec25c81c11b8200bc04480011b7a01d428f84dd0dfa1764273870f056f178c29841d5875237220e0c02d038236bc0ea833f056e0ea61d08294856f07046d781d5067e02fc6d38225054236ec2b781dd1b52049409180bb020600b45e08bbf0a2a420c04380891b6236f42058e1f052a18ac1e1868c83ab07046d785151b6e0adc1508dbb020602fc6d381d5104640140e08daf044a15bc0ee8da90246018405d802d210631ec6d88339076a0a546e18ba10d9a231a15bc1c11add07560e08daf017e0ea46d341c1854a0a846dd81c11b86183405f8da7044a15bc05d82aa838307046d980bf1b4e08941508dbb0ade07746d480bb02060cdc15283b51122420c15b818507420eb46d58db701fe10fc0ea8242876b00bc20a42b7838236cc15280bf1b4e08941508dbb0ade02ec0818891031a464c15b8d2c838302fc6d38225054236ec2b780bb020637641da8d2d047236ac2548dc30382387444841c1805a021c0448db11b7a070428cc6291c2d12a66ec80bf1b4e08941508dbb0ade02ec30682aa838307746d482a11b7602fc6d3810307f2102c6db83ad1046070454443b59bb202fc6d38225054236ec2b780bb005e0aac3068dc3076a105604380891b623e746de43b5817e369c05d8225022236d41508dbb0ade07746d4812302062244841818507420eb46db83f7068610fc159917685572ccc8c384a883bb07741558dc3082a36bc05f8da7043a02141508dbb0176040c0108027066e0a9428c80dd1a0a03fc6968dab1b7e06342858dc907420ed228cc2ab1b8602fc6d3821d010a0a846dd80610176141c29085270e2a36f46e08dbf0f6211942b780c70945077605f8da7082a36bc28c83ad1b6e0e846d981dd088914661508dbb132636cc6ec82ab1b8602fc6d3821d010a0a846dd80bb0206420c2b6856f1b82111e29385e083bb37641558dc3082a36bc05f8da7054236ec1a1833d1b6e36c41d6899303b90aae15282a11b76146420a8daf0c1a02fc6d3821d010a018405d87190e2a3e843d88553055636cc2238cd11a5a004c00284a902ce3f9a155c0bf1b4e10546d78553075636d41508dbb0a32087405d808500c21c647d0860d055633546d64553854236ec28c80bf1b4e087405d8085082a36bc3068748882b105428acdd910b50ea61d48cac882b10546e184d38542154c6dd4415810a) (ReplayFast.packedGroup 6 0x436a0b1cdb3017e36bc035856d0742293418f80671a5a01a428b8111043636ac5ff87bf06020a6c00389a30ead044603480df00ce34b402f8dbf097205c205fcdb300d615b403480df0196019c696805f004202fc0bd86a907820efc6db8321022236ec0b186f3006a28740e08dc11b56145c1048bff0f7e05c655580010601058e0888dbb1b6602fc3c780671a5a00840bd83b71b6a0f046db844906420efc03586a9074201a406f805f17822efc14e8dad1fca370428b82091f2a30b421c8db11b7a1b3463f8dc28223160c03540bf80d606840c2806901be019c69680bf0de63d3205fc06b02ee06140888dc11b66427c03480cf017e36dc14e852f052a05c46d640bf8a2e01a406f80cf00ce34b411380be82230084522406b80d60084034806701820402035c06b1b7600840c1817d18e606141d0806901be019c6968dbf097204446db83c11b5e436c3798fdb05562a82088c0690042060c0be81850742037c0338d2d054636bc195895d1c0501ae010818302fa31cc0c2806901a2019c69680c1103a04046698c6880d300840348dbb02c601ac2918dc1043608946d58da703920302035c0691b7604440358daf02c609846d382231b6e01b45f68db1063e37640e986f30df63f6c3b7916715b636d41598dac84c307246df80691b7604440358daf063e019c696802103060e840e986f31fb60a1c00284ab103a36f41508db883a707246df80691b76019c696822f0b8507260b180691b7607246d382251a89072603481a18b0636ea0b1cdbf02c601a46dd811100d636bc18f80671a5a37640d08db9007a12ec8938089195506860b180691b7604440358daf063e019c6968dd900be119c0d0903500d236ec0448dbd0a3a3c720d0c0691b763d2484b80691b7612bc0338d2d00be04446ec816300d636bc18f80691b7614746de80891e4a3f6406d82611b6215b40d08db7088a3f8c1d083f908160a1c6d4800f0392074a0d0c11100d636bc18f8dd900ce34b402f816300d236ec28e8dbd01121c5438885231b8230b43b485251b861b340d087a70ba636d46d585e30372448a130cdbf02c601a46dd811100d636bc18f80671a5a376402f808704a630cc81a87610e16422c1178db908ce2f0c6618f491b7a370c06d861720fe0b4c3278429103236da117c03d09762c220d3c2171b55058e0348dbb02c6383c6e041639a02370c0348dbb018f15f460a4077874200840c28163174901a66df849b022201ac6d7831f00ce34b46ec8a65018e12e42858dc300ee36c4047833d01ba01a46d381a7108a07d602f8785206a449c55586f3212e001486d8167050d069e11181f51b6d01de0358daf00ce34b40888a651b86126c063802100ee36dc1a181a703ea369c451808d1b52088410a8dc118c236aa0fac34300422f045df821d042e36a46d5808d01ba196c0fa81f70d89069e0358daf04a6021c28580671a5a12e4088831f1bb2017c0108785206a2aac37990970ada436c143818502ce069a03bc06b1b5e094c043850b00ce34b425c8111063e376402f802100ee1e1481a8aab0de6425c2b690db050e06141d681a782fa369a03bc50b00ce34b425c811100d636bc18f8dd90042088c6d38077050e1d5c7ed86f30c22436c003818502fa15b44d140778446369c0358daf07420e9c0d3406b82220d1c0338d2d00d60d046e18dbf00ee29646dd40779b7e01ac19f8db7067236c418d80db0222019c6968f1d1b7200f425d807683ab454c6e040779bb2019c69682a7053a01dc6da8dad0df61124174834e80d736fc1178dbb02220a746d680671a5a00ec18086fb0ede37641538d351b6214bc0358111068e019c696916503aa22646d5422f822237640338d2d00be008414e91531b5a370401d850d045e370c1308323052a0a9c1d082091b6a2f0c6de8089201e0a2c7f3422f8a4a08ba0eec03d054104466df8db3022207746dd8dbf051e36c40479075062636ba0d3c1a71b690a3e1968dbd1b7636fc72d828f00ce34b48179154865b077404890751b5e36fc6dd83138cba370c196831283bb36ec14781dc8627019c6968dcd14bd07760338d2d055e0a8c6d68daf007607746e18cd51fb61bcc6df830189722c220eec0671a5a00ec01085271b7e37046e68bfd09720c4c1d081dc851f0a8c6d7828f1b760aae30682a58cba370a147cdbf0223019c69682af1b5a00ec15c8db5054636bc6e6828f0a4614742928dc11b7a370c19682a11b72119c25785831b4e089408842a18976202a147c0671a5a0abc6d6803b054636bc15c8db51e3a36e425d8b090de63f6c8ae8db7066a08ba145c185024a369a11ccba91b5508d64658b08845f01b406e802b1e910776145803b1a6506ee1919034835707740ed4067847236ac0338da71b7e373415d82a9056a0af46d98daf1b5a36d4605845507561b7474440679b7e06ac11c8dab00422f045df80670436086410a8dc11b6e36a42c5858d1b7629846de851f102e13747c28409194d06ae0108cd680cf2e540338dbb035a0084092c58302f9019e70c82391b5629846de8021024a36e40338051188e142c0328dcd17822efc22a81ad056a05f46d685850af63e541328db0824b142c0328c0b047236ac6e68021096a11840d68fe502fa37042b685e7094604948188db5206a1154449412580ca08e46d580210356))) (q (q (ReplayFast.packedGroup 6 0x246dd84b900020c7c6d780131b4e037c86d8bb30322342a004c001064236dc18e8db1063e36bc06180131b4e01a406f80d10196019c696802117822efc29783b307760f0c6da90c7032215b401a816f0de500160808068800300046df89931b7614340ea4001800a36bc00780131b4e01a406780671a5a00040c281911b6a0ecc14c843f07ee000e1b791768003004c6d38003034e000c0b186fb0ede1bcc7e980131b4e08946e0821d1b52003c0028daf000201ac6d9802100120eec1e1800b1b7601cc6d680771b62097c2058c1d17b6387c50280ba80ef01a406f8d3480e701a45ff80cd0196019c696802117822efc05f8db909761184251856d14b210546e1400b8026369c11281d4801301a400181630de6427c0098da7043a36a400780051b5e00040358db3019e2d446d880091f1636b2004c25116e1000e00780051b5e00040098da700d2037c0338d2d00be3f9c001803b1b9236b41d081a08003004c6d3806901be033c0338d2d010e021405e8001001236c46d4807308161bcc7f5882102d100160338d2d000a36b4127806901be033c00781110de63f6c14383a10016427c05c8db316e236c40ec80131b4e04b45a88d17043a36a2005c0051b5a093c08886f31fb60a1c007806901be019c696805f00ee002c3c24111800a36b40338d2d0076004c6d3806901be0344039818d1b562ffc1178301022236e2002c0131b4e019c696800503220acc6da400b810e02140058db11b523c641434005817236cc00780131b4e01a406780671a5a04b4002821d042e36a46d58bff02c61bcc37e8fdb0e1e05b46dd8a651b861fec1d084430baa0ac20b6c0690026369c10b8dab17fe08946e0821d1b52034406680cb00ce34b40108bc1177e161c0b6817506a236e20bac05d08ce00cc12d8589103905b603480131b4e085c6d58bff044a37040338d2d09763f146dc416380d2004c6d382171b562ffc1128dc101be019c696915921b636e43df8fc51b75001605c8db30026369c03480df01a2019c696805f0f0a40d47f38e5f0de6425c002856d21b6076424e8d4e825b004c6d3806901be019c6968087010a02f46d88da91e323ec205cc00f0026369c03480df00ce34b407f8dab042e3ec41d0806b010e0214557406b8026369c03480ff1b56085c6df80df01a2019c696805f0f0a3f9c3798003007a436c4488db909720bda007c0131b4e01a406f80671a5a36dc111800f1b6603fc6d5818d0172004c6d380671a5a01a40078db301fe36ac0c68db701be0a5c6d6803b0f6e01cc00486f31fd6293c512400f80d2037c0338d2d00be004c6d38db7044604b481a9097200a1e14379806b01a205b46dc81631b5e0eb46ae829b02ea36fc038800f06020bdc650416380d6019c6968163007636b40d0c25700d2033c14a416380d6004c6d38db70446019c696805f00d2037c09687850de605b46dc80211fce2ea40c88dab1b6a0a640b18dac82db019c696803d02d904b60358db70026369c03480cd00ce34b4010808701120004004800b1b6236f40968dad04b245b46dc816d0de63fac7ed81751b5e0a646da8191149d05b603480df00ce34b4010822f00e62ffc11c412d811236f400480131b4e36dc034812d1b5605b46d783ad1f4a1d4c7ed8f430de632845d9856d157505b603580871b9504b60338d2d010a36a400080131b4e00840c684ad03be075a035cdb700d636bc0b6812d1b7200840438db104be02246de8069019a45b46d680090742004c6d380d100ce0a8c08081630de63fac650856d103a36ec4118dc102e317ac85a416380d203440b1412d82da002400083a10026369c111806901be019c696812d1b6603fc6df8dab0976063461b8074825b05b40428da9011236f40438db100120e840098da7044601a40338d2d004205c45ff8dab031a113c0b489170e4e077c09681aa82e30e840098da700d2037c06880671a5a2f045df84bb02e23fac0b481911b6a0ec41dc81a10df61bf43b7870f0a660d3427382e709be18ac23a868c8343019c1178d2c82e3019c69686f3045d05b60098da7044601a406f80671a5a017c3c286f31b7e05b41178db882db004c6d3822300ce34b402f806901be1e1437983a101a20334065802117822efc1518db30202403c6da83b1077202fc6d681639766044678e8dba817f095c5f4406b8026369c6db822300d2037c0338d2d1aba0e840098da71b6e088c03480df01a2019c696818d1b562ffc07f8db300d602fc6dc881d1b7612e40fa80010016255c30840bf807a08bc25d91270de6002c7ed828680d701a40098da7050236dc06f80210ada1aa421b83d31b520dd47c24013802604446d7401380d6068405f8fd3002636fc035856d00ce34b425c84a7054904461518012817f01a400980ff1b5636fc03580df00ce34b401086f30b0636ec25c80bf1752436a05fc069002636fc07f8dab00d615fc6e085e7017e36bc39f80df00ce34b41e083b7038235046db8db5089608da05fc6f300d2004c07f8dab1b7e01ac2b680df00ce34b42c1857f1b76370425c850b0436436c088818503320cac6da829f1b6d004e03581a102e2058c3798fdb1fa636cc05f8daf063e019c035856d00d200842bf8dc10a2e128c0098101050e06a40b6417180ce288c696416380ce34b403480df0042058c0bd81851446) (ReplayFast.packedGroup 6 0x114a420c141107b1834608483b8c763ca2411c1f104852086306814f2129207e08a817c84b7096c69d4819896e3aca40bc4610911204e31d870a901704cc36e4795896e3a321a7c4830be60d3a39cc7950e711fe628584a28fe71a2c2b547ef884202b43e2c63f06311f0e3ec87bf8be6220a3dcc21b04651ede0a8841f23661e7634583988c1b18343ce47af9d5e392a3d6c18f1ad11ea631e80768f3f17cc36e479d91521b3c4574799882e06823c9c62d0c660cf4621478f94d242b42d882ac8edb023406e47618a1e41fa264c0f309911d5e3ab8dfb01e637ba3abc0e501ce3b4227fcc3906130c2446188e2801b213400684fe8ea7020c0448dd48ea302147e847498276110a2c2c6990b091546787856a8877154460c421f843e10ec1fd87911fb2074239ac54115ad055611e85b302a91c16072803f0e09095e63382571b8e13bc72b42cf8a1e14da129c253064a0b3a398c7311b12062c6a5473183120644716472b9c0e390c0cb8d548613230c21284490612386a393c6491f360f2a38ec4df154a28a238cc08f1f8d1c5e04287c48e2b3a446f182eb1d251c467bc86ac8e171a3c4094705820e079442046ef883a09ec1cf46e984e6344a371c3ef17bd1b76243905120e51b2e2808f7309f51a9e31f8504853f15040e3829e8d2b17cc64146538842262420e89530832258c1b280bf130a1b041ad866112f619044c686a30be61274199880d21d615044c3464f893a1a8c36087ff0e2e418c199464d86f20a322e1cfbd0b8518ae2419076817f02fc30f40cd8d861b0406646278082402481f410f821e198230ec78909061caa30bd04f006617fc6484611802e4692306c6d30dae239a2efc08b061d176622183352085173e61d88588b871a243438179024d16a647c85c307c6246205fc597017d163e02e87da817f02fc36980bf0b26107420c858f0b52173c36b894f1572453c5b745cf8b9e1b5c49d45cf87c608ac09886d7152a3da45a045a98b5241a22e1c8f913bd16a62d486d713bd16a636b8a07229e24122c7c0bf08421074833841d0842163c05f8593083216a436b89808b5316a436b89868b5316a436b89628b5316a436b85c28b5331147b740bf8b26108420e84190b5202fc4b6858f12d2256c4a8879911dd02fe8158593162a3fc409c85cf14e6249405f83e70ba720ec16145cf82723dbc3ee87510ece20e42e7891307ce199435645cf8fd60b0a2d4c421083a0b9c8478ff1205640b436781390a7e3c9c7b781c70fa61f8c83c85a90d9604d22e1c5c3238204cc09889fe8b8724ec47881391209163e475858f12a60fa44a8458f91d60f9c1f189768b1b28444b0813915250cae19583271d35162e7f6830e8b13267c4d645878d0219e4342868b1bd5060e08f81828247048c0ed45718a82172c2b845858d361a5452945539aae1a9c53545298a82172c37745258832397228ac50f22d1141e2888d2e89e713a41a544df8a1638aa269c1b5229913462da90f6899b18ec4af44a981c24662253c0371cc1126e0d2918c838307f40e0447583e20722238ccf3012a1abc7a944378836447220ac635214d083e35b820e88170dbc5c2440980321fe2202c691191d0fc631a911287a71a545ac43c788ce11c42b543c1895614021dfc0f7156d0eee07b8f4a877333242ca8bbc876f08748d1422380c2088c38c43b580ae11a4279849287670cf43148b60876319fc7df43ad9a463ba21bdc5f306f50ea62338492874f18f48dc437ba1fa3d721a8c369075d0d3e87e8b44868f18fc5c3433f8d1e2f2219cc5b10bdd0cce2f9860e865b121c29e813318e90c4e247849500ae3cd217bc9d922650ba62948d8885a72b8c09c8978847315a411c42b180b6375a155c6d3135d0a9673b8e3f031a35ca150c1c70456109c7bd8b6707fd0a7e2638c9b0c350a6e1b490ea8533142c299428f84e60a2e400877323961812143c45310790a062858a7a84c3085c119425f86ca26ca061c51f018501b603690e684b736742758d9a84af319c728423980b6409424a4237803600b40ab420d819e090a104c05b10d907d602b886c83b3144c5f841d5819609220e9c61d112e0ff20e7d14901ae10320e4c11703ad070607b81bb80a602c20d5ca1b1461069e01882dd05c60cf47c641a18c763c520bac6af114905be32b887882db12347af416986da0fc40a5839a82c70db41f88b9082ab1084106412d86da0fc47914111883a09ec48a410f8c7e0c3c18c86c30832407428040cd8a0a1404061c469151502fe34b86d715e502f6017801d02a902ee05d8e0b1c8e065c6ad40bb817635340c88e308177062c0c48d8e817318d48ce862c80ef1a448a140738e3a04fa035c1bf16c501a620d86b10d1e285a033c63f1ca500d6344867d0795008628682270f09004e1a180dc801f03bc0dd400b90922444215842f1225002628680e709d616940e787350e66043c38284cd000e027a002c0f1121900060008daf0546019c004800480030004010832b064a36dc6d8800b1b52102c7c2400b8026369c0058db507560004034831f1b66019c69680091b56063406f87c30076380a005c001063e0ae46d94009800201a407f8db3064236dc18e8db10646370c18f8daf0186004c6d380671a5a00246dd800b0de605bc2b6856f082a3702005c06917fe019c69680ff1b66)) (q (ReplayFast.packedGroup 6 0x27ac34d8363135a20042fa8c8b21d6155c56c426f8c9621944f28bd113cd05b60b6839883df12746e241c3817e1b120cdc63d019e0d742c3831082c31dcc1b190ce802b1b5c4dd801516e904ae4bd8156802b258c00a812b07be0f848d5412b8d361ab44188801191a246a00acff1002a044e2c9861e80e30d6c31e88408093083444c4015802a167a011c691131900565ba86d50dae00543ba8023146a15c451b8a39146228ac24e890b0b0a012423d8cfd1916201c3a584bf032e06442b481811c1101265188a2b093a1dd41ea87b70f5201244068801102a322c47b8071145a19044b284cc809326640898a31145612742fd890b07aa184c30786410c8e01c40248c8b0f66201c25f873b032e06640f741138126026c41d8a2c80e326645158481145a18ec41d84cd0f32198466484ab142a44541638ec9097635fa024c87110de20044288c8b144a09ac024826f1d1217143a78a150dbe1514095816103860dac08940238b0a26cc36b891b07c2248c24e85fb0046203440880710eaa19b41d2857480470f84491849d0bf6184c1d183ab00e21f84011857480e343ac011c541124900562c286ad106e1cbc41888010daa1b5c00a8a39146228d451b8a5b191611ec515849d11ee183c51686410ea500562c286ad106220042d080231236258c645847b0b0a1ab441787df0efa20dc3978831102a200436786d50dae214464588f7144a012400a85710d6900565af85f50ae200544da8ac9099a1e64261890d14e10056250849d0c26183c03182830c8200543a9891e802b059c1d785750aee15142a08227002a1742011c5850d5a20e4378882f0fbe1df441b872f0e4a20c440086d7004611ec6458abf124e2ba4581889d113627b424e84bd02ce17ec14284a10d4a0ebc30984bf0aee066c2a28543050601c41138fca8047161435685a10b5e20c43b986d7087a17d401186450ed627bc4b983d912511dae41b872f0ed6231c4f0443d960621ec4f640238b0a1ab42d085af10621dcc36b85f5087a008c4a2882113de41c44dc4821906e1cbc41887870ed62084463c49d13e2183a21ec80110a209ac2fa8815087a274243dc5fb0ed5191649189e707b225aa250c5fb0c8a128430742858bf6191c142484186220c6429791808f530fa4476476b90621dcc4178f6d0d491d4e41d84cd0c76198466484ab05720eb235acacf0f3213343b590e08ae318f41ad868f0b5e327c22087a90cc105b6345816c8aa70dbc420404b990a012a167c0f3059d153634c855289a31a7c2b8428181d20a021ecc3d910f5083e35a820e877b02143a94183877a060a256c54d09a100ee01d84ac81df03bc64b400584360012004c221001111de23b8f6a86fb0df4463443d862e10f452a4a2588fa17dc3014a2380a61412510c4191c49287631e833e86b318fc0538358942f12ac04a4a058d9e422436b8ff116ea32d45774a018d16153c2a688a50735276e2da856b09a205b423d8f3b073527562418481150d213636b86cf1fe2258c4ec892d15a61a6c1f0884c93a31b3c2c2891b0dae258c5ba8ad3125a17d4641899d87c23c5a461c3691ef91d2620f8ff481a7034c3a4416d86e2255c0b688a8875f059c6ef83ae8e6b1cd456a483d87ea22a4461802d107921061fa841710823ff24c8ce0d0c3d25564ce89d0904328444f389db13223a044ea414f829e09f413c8820829f107c4cd839f029e22a2410c41f104222a41cc43e987c20fa44aa440d888a0dbc20b85c516c2103207cc37101f10f5e36b83d692d31b5c4b449d98dae26ee3678a3e9347026c4d149b387be0f8449449af87ea1aca385c63f0e151ea63d480a922a202524d6c6d515f1268e0998000828f068430f404b87ea1a445e5841f028e1a1402541198232055a4cfc1b30bdd264e48185ee931b107c5f349878dae419480149858b5e149c81b498194020f94571497b9ec604624b6c6b11105258e36b8fee8f331ac43cc49619ec63eea4afd1610c612576026856a92af054c4ab41f589f607d4280495b835217ba4abc14500650de61bc913a92a709f40b44951822e055a4a2c91b2209012e1b985b3047a2a0470681a1009643942f7491b8d9e246a490c63d0842415a48dc6d7158921d62d88874906b00ec41a426584ca0b8a489c1c70a82244a48bc3631a25244e64d8c4a92230b0c2a081c7216d243616388da920b26ec58d490381a2090a47ccf110491096e12b825b032223ae47588ef91de13ac2748df491df3b942778df884b7096c6d184e909de34f2475cdfb1dd613b477348e782a21b8a471c1511ff90c5e21083168c1b03f4040439d8a72332454040f9846e0e7205ac0f90169154630685508e33183438c476d8c1a1db221dc60d0875185e306861680f7183403d42878c1a0a1a0b7c60d02dd23463068be8919318348b640138c1a004a463c60d2135230e30691789183183453c44378c1a10da457c60d188d22a6306906a914b183487948a18c1a428244cc60d1659210e306884281bb183406e40338c1a00ca44bc60d1e1d1e66348879891270abc33048838b66106c7068175004521e6602855c90ef0dbc1fa914690eb18fc03b485b8d22107c0ba484d971642ca424c84915861b6459048498dae1b5455e455b838e156c5c683fe8ffb015c3fe43178c7e02b418b48459632299c59144538c1a) (q (ReplayFast.packedGroup 6 0xa741578d911d5a3b4c01b8457086506c62208599091e25140c886af0d220e7c1cb83af178e1a2c34086890f2611bc7f89049090637f461781b104ed06464a2895507ba064424190d92059102600a906e83ab3afc04dcedb20921b4c4de809b15a105762cc83db0c26314c0ae883d04f217f40ea43dd8eca289c214842b14310f6e13e8c2482bb1abc1cf839702961a2c340868902b90ebe1cf83970282052c3448371042600ca168c16d04b72f4c6068b7c83ab18dc45c85850c59066623f8483166d05b624084831655057634886130c6e1e4a091c1d50b9d02ee204817e80fb1a1c109889680e3114c537406d80da164403e8071056a0572038c06d0b22187c2c985af0aea272a036c06d06de3ff42e2827d00e2055c08b8bc480e3187c34885af017605d403840bb80da3ff42b4861f0b5e0dbc40285c5228e1a440ba87a1017617bc8a983da817711d47fe406d80da005c01384410196090c1ee878102ad01c600a897080db01c405d861f024605b41cf839904f209f41b980330de22b742f6868b0d221a2434089030452167c4a289fb00da11040cc82d1075e005408d419984d6417c0ba80150332456c12d866d127625244a184831e8105b630f8123017642ec2f684410d2225140b682d1002a046c1c183af89fa3d4c13b416d8c3e048c05d86910bda240c85d849f0452123c0ba80150ca2096c4b8412382da0e641b9861f02f60e64342839f08821a442af800b0246068482f8c390a750b4635782d0832317cc3018695090627545208427158d05b605d8383088220140b68015032105b605d8945100a167c34886af0c6a1df42bc87750b022f0c2398792817702ec2b8861e82cf00542ad40bb8c3e16bc22086910b26059c1cf83990c6209f41b988a902da119c4a2817f02ea005408d855b0e6202ec72183af1aa91e7661c904882cf187c2c985af088205142b4917f0f0208340ed90bb0f3a0054170811b002a251413b84ab0d6a13f42ad81670cd91e7634881748f03187c2c985af0d2205d400a844122fe064608d819112e10d8e2f790bd06c50f76439808b011a157c0058c39108d0f6e00a83db2209063e1ee818f096a30bc6fe418f9d0a063c72542e99dc239340c78e868333160c17a847883230ba40c88199031e35520c8ce3d0322359a038c27b00e11df6220827707b6002a3bacf4919862f0c06d895e882b18d420a862c817322bc20a80b887d3075c5e243dd87d225641ee89768ab725344788941128624644a48939122623d2196cb6f14d6156c5a6425b84b62a3c4bf8b2b0fae2cc212bcb5d16762dec5a6832d131d059e12b825b02ce2cba2adc98f0ab62ae23b5cb6f16762dec8618b4c8eab084c21d475389b222e22c8cc13010201341cf44a1968611fc59a43df8902120c59443db875a0f7c1ed43eb834616421d5c43d075a0f641d583eb09411bc624f913f02f50bd6780802f09c509de13b86f1096e12ec77a42779de2364425c8eec83c71964330400185ea34a425b8dd1000209dc0f18e148e2b12ec25c8ed684ef388425b8e22825f04bc38a84bb09723b5c76182771d311c560978d871b0209dc38a474b805e12522bac8530ae91cd617082688e5f17842f746f19b2612d46ca46efa2de137235ac4fd148e096c48746a596ca172c5ab45d18ba235ca12bc25712fe2a3c4e18b31058e071c71b464587560f6648383d90c890fae1ef83ea8cdb253412d8b388c8f2cbc59d85cb16610f6e6b683db031e19166bb8d588c631e742b546138122136441e45d19d4612e475345879b3e3d546d04585867a0b722bbc62f0c62024422945759e8e0e7a08cc05b0231155e02d84948a7723cc4784433863e10ca250c3ab09410fae40183eb0e021be44478de9097637b2219c0eb086510f621e8d74897b00bc00e815682bb05741cf44a187d6200c3c08d510fea357a21ec43d097612e4758443d90323ad2218c039006e00021f0cd83096a36121efc19107b2241a1edc7ad120d0f6625d84b71ca90e962a083a4875f065c0c89196875b0eb41d78d431b1d05b62b4848b02d90f5e16389c4875f347425a8d8a874b12742184059872e0e6402c8f2a8747120c8608b448707016c158802f02ad0d8e8a98478850b158c3464283899a2a2c79f8903067105864008815191642e45db401582c228ec1b18161002a0a0c36b8a37145e165c1428a3085070a0c1b1c16107ad0bc622482f082c31b5c0b08015160a2bf41b18aeb0b322b7c585834f15810dae2da868f068d058600a91d502c10d8e2cb801482c31b5c0b0419b87ea066c342914686bb03b403a429b80f619820b0c16112c5066e348841d0c7a1bbc43b827b06b6451c0d0814b0632066c0584285996a246a0b0c161050a3fc462d891a850b2b9439a416182c20a0e2cc801482c3058436a89c912362b64137ccb515cd058614183d5002a058434d89450daa27241c18ae70bea2bec24e826f0fc2203430983ab0aea1504578426f829a200413788f70a76276c56642838d361ab441888010506272448d8c8d15b10a0e34d86ad106220040b08015029a1b544e4891b04de322c47b853b08f63d7c566426f8bea1a6c14d89af14e90586141869b0d5a20c413789eb0d360a142da86ad106220044e485f5191611ec0b042858d5a20c440086d51392246c47b8acc85070f6c4f5426f84de) (ReplayFast.packedGroup 6 0x110436080b500fe065c104866119821b2c7ff84690cb212541a0827d06ad082602580b700e2187c10586ab082e11044a2818b016a065c67e847b00fe005432e83db08562d3c20485a716e901fe20e84170d6e1b04348817f04ee082403f827d071e02ea104c6b70d220e4410440b58096105c20f841d00e202dc30f818b128a061422086c106fe123c05a825d002a05b476e8dfd1b22223c37a86f90dd61c041f6826308ae3b4a131c2af0546445474b8ead05da309a12ec04b082e110420e8071016e187c0c586c1128a123c0bf827684174754038419582de0a6a0c5c9450b2e0d3a03fc69107361a2c340868906e20dcc0d382130f2600cc26b807f00f60afc2978d65052905fe5e18775006206aa065c50305e902de895807182fe032c05b804b083a107c360861f00e242b402888691e6901c603880cb0c3e31540258417083a05fc05b841f0d82062c10689030ffa3cd42348495003609f414a807b057d062e62a85e3128a098c22083390b3e15fc2eb807b1f7a19841688057015e1254660846d034d05fe05b807101961234256847b0096105c22086c30d6e1b0434889450c3e164c62a8cfd0d56060450088a90d1a0e6c12e86011126195c3128f8b0a020ad4185800b0abe3524487894b128212743d740cb816e11ec038804b082e110420e841f0d861adc3608611104a4654247800b1402187c2c986ab02ce032c29c89cb1ee1059e34888d10735032e2c9817f08ea31c434886890196240c0b38cbd0f25032e23a85e304ca292461c40b78096105c20e80cb128a098c20f80710c3e1104360837f016e42b415a82bb10760e6c14283731c6606546fe8e971da6076c10582ef1cde062c38240b7928a098c22080b7032f13345e18276816f25141318441050a3b747198d91016a065c6fe88ed03ca3ef473740b5816a02dc3308277003a330a142c945109a05b20cacdfd1dba38cc74181950805098e1ee85890906002a065c0710096105c220841f0d860e4c17a8015011a022c065811b10b223e461c407180e2012c20f818f8ad20e0a005c9550236002c2c48d21214a26744ec407184c6012c20f8071046e12f41ca8129082e110420e86c30d82251422a90ad009a3d1c036819f010225442f780cf10660b74142818f109a109a0c7c2e9031e3b7425a8ede88ab012c20b8945083e01c411b84bd02521104142859f082e25141c8841d0d6e1b0434884550c02265c13b44558eea09da142c95507ba16242f9862a84c7168c038c61f0096105c36086c3083e25140a9844100e2005408d84550b260ebc13b40718c3e164c0258153028a0e4435b869104c60204065856300e1098e30f859300961aac20b86c1072a25140a981450722110435b8691050a158c131868d0aee023c22942858d5611fc229828488ff22cc08d44558576415404042638cba10cc15f834104c60a52219c277132e3052213c8f5129224e424082ec87270e4c2b5827904fa01f2206c015139e00545c08ab9162a3a04535440383ce23b21d7d153132612c205dc86d0176123a1a7c58912aa0f741a7815c818711a4061899315150e5e4e5808087271fcc1cd42f5940215aa168c55f18720996476843283333a1476a84551dbd0546106872e8177125433e81a6812b01f42b5406da15a1412025c69100da187c2d98175012a327c20685b30d2205d464f836f0b8a1e843cc80db0ca2033c7fe81f90d62102c025880511c600542478591053a1ad42f7859f0afa220c0cc8b22812b01b430f86910096025405d81a10d0a0e640a8859e83173b740c58e488177187c03685b30d2205d4132827b0096025405d827d088200542d9811b0b3e05443db839921560e741b081bf08ea24644a6894f11ea100c4a5409580da187c2d9869102ea005408d844100960b4431d81a118aa0254270814f09aa332455442d18c3e09944a2806d0b661a440ba80150236164c13d910f04d61104247816d1d7e0ebc17a8399025205b4204905105a10bd613e827b0b660dcc1c98f8521550996036861f00961d242cf806d0c3e16cc1cb86850e921a043488175002a046c0d08be71c1a1a2c220804b05ea10247f883970d161a44342868104ca1d2400a848f128a299c74b8ebf1dde196c32f8ef1084e132476944758e621caa176cebf1d2e0bb46fe4473906a3622219cd891cfa390c8cf8df2885f036c222442b96962d243218b4c884f3bcc7608483075d0f6e77c8efd097236621ebc5f30c1e2f3c30243af96960f5c54a439f8bfa069e0d38752835717f420a415d8bf206ac2178a1b14e101b6036861f0f3205720cdcb0d0da62dfa036c61f033605741b786b10d2204ec03685531382165c355419b80da057435985c51ffa0ad414e848f0252068c0cd894483ab1b3c80f419b83323fc44ec8a63148e1e7c52e4199875a191421e41919b2e3bdc25c8efa82bb05748a386850c3e21d430f815d228e0dc413d806d06b6066c31e80a906320b54534888082db05b40cc8b4682bb187c220806d07b61a440c88c550342057431d883d012a005426a8aa9023642b4270419180da0f6c30f8599128a123c05b844103220054204811b02da37f41cf910f03a90e7e0b68cef0d220e5c345868104ca07520c8c1910363258c8374191928a01b430f8599091e18d41ed80b7088206140c881b11fe2120c6fe8edd056a))))) (q (q (q (ReplayFast.packedGroup 6 0x97604a8003015209748ba863b006a187c2cc835102a6063c137883a86a316d400180a922ea18ec01a82f50d96130c5cc80cb112611ec32089630f822dd21a7c3570e69036e3488153028a036a12ec59f012a18ec01a8003190a254c12e83418b6201c6137807105eb0d7c82a426fa1ea02ba12ec0350daa1b5c56c8afd13ae09bc48d4095806a000c054825d22ea258c36786d716ea261c5698ac5090202543a6425d806a000c17a800304ba00d4096904912c61b3c36b8ff1225e2b4c405892c825b04b4196c29302310bd637182ed8252258c36786d71fe244bc36e8ad284bb00d4502891a82c717641e441198886058a04ac6cf0dae40b45ba84c715a500d604a82d10232000c0548035034f0a740bc4035812a00d408c827d04f2000c05481a705d2051412e42e983a6099a12ec119055e02540d38003015216d413586351eea032c23d86cf12c61b5c48d860915de193c5874095806a046431a86af000602a412e817905d2025420b833f0b41025608c827904fa0ba400180a90c6a1abc0d58095072a0cfc36342e98152000c08c825d02f2069e01a859e82f309f413c86af06da1a443548755079e0f2c2fe817901a6229204acf750d86025201ad12b034e000c08c80a9006a0b463cc861e806b09f413c829d05a20e540a0861304ce1054069803485a318d47ba86c304ee099c0b98379226a0f2433e840717b60a260b7862e834f000c08c827d04f202a40d386b3029a3dd436180950357124c8ca88af035509960b1812d04ca034c149802f0aa6110a142cf5b092e23240d5425d853a04620d3c11904d61b3c4b186d7205a3fc48618ad2823318d4357800306da02a43488b99122a1b0c0d3828504ba1aa40298153028a02d442a861680a71aa41b6899b122a2e6434881cf053608dc35486c30d5e0a2404886250876046402990e884bb0a140d38003122a1b0c1b680a9133617145cc863504ba054c0a281d304ce114c148826904264074150c65d057e42b428042898d8618d43578501163e014c4364285800602a45cc836d0d5e0a241428153028a32444598452850b000c14486a9034e0db4054899b0b8a2e641bf81cf0536195425e823702ba18d42ec8ba1033e3d2425e914105090a6e31a9098839f0db44cd81ce8513000c0548b9904ba05140a981a703a6114c1b685c507e20a24148829588860f42144c00301522e6412e814502a6069c0e98453122a0fc4361836d1336171431a837f0066105416e846908de15dc144827b0d8e3cbc1cb428985520a1648d91af0cba1b3c36b812f137d09ee31a90c9057e19f432e862e84bb167c0d3c003122a1b0c0548b9906da266c2e286350d22254c0a6814104ca097405dc27708a6099c0d3829104d202ec80e8495163d02ee36186350d5e198484080bb21d109de01584950a05099e22981a7006509964a986af06da1a440b1812d01a60a44229843a84bb02a40018b99122a1b0c13380310bfe18d412e82650c5909768b8825c84cf02a42e2800306da2e644cd89150d86254c0a681410c6a05742bb82658caa178412ec99f0d8d05763248673222205741e442138cc242042b490e883a7034c109817d2259073e1b683cb173217147e183cf02bb067c15f4133a35a15ac236860081f3170c7dd40db8d861adc36080b50c0200cc34685650a0502d62458ca5163d02c62d78569075e11e2054c3ef000702a4001811b0dae000c054811b0d9e28fc0018a7f032e02a42c4861f0096046c4aa85f3214a0f5457b811b01623fc42c988c302b902c629f8dce8153187c001844100960fd405480b501b618f42b880f90da602c206dc0b50152187c00184410096036c55c8b7b139e04cc2d980f910b618ec2068b8116761e2c3a28c4b16dd04ce02583f5129e263c535800315720f5481682a1038e04cc1ff8ff10f12164c3bf835116b903e6144802281b71b4c05440b58dae02a630f800301b62c1c51e8a7d06d202d4054857105822bd457089450c3a0ff205ac61f01f21abc31a8023016903e606d8b07137a28f40018a7d06d22c5458885f5058e074c3218b0c816b036c0258977160e000c53e8a3d07ea24ac30f8b0d0be640b41b48b150d420f540e383ff0f121dfc3cb83510a7e02d457640db8c3e000c02583d5002a1abc31a80230d9e28fc4bc8a7f01b61e241ff81c72059036e51f869b0e361ab205ac5931fe102c6196894e800702d400186910d622642001c0b504f6000c20b863d06b60c6402980db0c3e1e6482a80b0816b02d407c861f0d221ac4441840881f302d420b86b10d2218d47db40b581f209741b78417039e02d401683e884bb18d420b86b104ba098e19f861e84bb187c3cc804b07ea0acc0018129109a41bc7f8902d0336299c3e18f6e81f3012c1fa841706de1ac415c82b30006097430f80f90b261aac8af825704ce072207cc00306de105c07c81c98392411a12ec6350cc1095e0e48412841735b46ee84bb0f2908265928b17098e2c720cbca7f06d228fa0c5c487204241ca06dc36f04f60b5c7c383531441030e4d48bc4816f253c4c789cf162a08ac12b40b581b610bc849407f81861b2c79a80f7139501c679488690d95012e05b807f056a01c4025841d083e187c20b818b215a11040da81b707360dcc0ed879c80ff01c430f820b0d56012c3618417083e107405b818b128a) (ReplayFast.packedGroup 6 0xa5c04580d310b222b41848122806b00d40a6806d04fa032c0018111000216d431d809504de01fc2824095829a168201ad12b000601b406583ef1eea0a74000803508f609f4088802b0b6a18ec2d082f504de0abc44986cb0c822614261865901ae08341e48a5701361f0404a8b2481372c1c27f898880db032c0018111000216d431d836d07de2e6448a814502a61adc04d867d00da035408b82930b6a18ec84c863b19822b2c36541178c760afc1af90810d9622bc28240d585220d3a036c5b50ad201b2065c003022200042da863b06da0fbc05b814502a605340e982e908a609e41488269042618ec31482a0816f000c1f78b99000209ac088863b02fe0db401582b51126190432a829d0bb217841e58693016e066c1eb80cb03aa1b4c24e8aec8197445c59340b796f609ec59186a5032102c602d8a2281530464001407b800216d41b683ef00f62e6204dc36d00020534409814521920a4406d407b84f204ca025c6c30d8210ec019826716e611b427d40358b6a3dd436080ca80030004054809b0b8a09f413c836f228e04ec0a786b10d22012c03d843b0bfa00d203dc0a90056026c1b780011ffa04a447186b1083e1a4403d81170c3d026e03d80a900960444000841f122a09ac473802b025e058c837407b8c3e000420f86910b6605d2000c0010152012c1b7807b0b8a09e48a38ffd082e069c0e4407b800202a42e2827906de451c7fe84170392095c09d807b0136123c025859f0aa617f435f81a3112630541d98479053a0ec204dc07b015200042b38ffc80f702a4348800106de171413c91471ffa105c0ba81c880b3012c1b681cf079e0e5402c40018152012c000836d00f60cb4791407b805602c4247812f00f602a4025811100021aa41b6872701aa46bc25e84e3013501ee054804b0002069c054804b0222000435480b101aa00ac132836d039e0a6c31a8237097a057405b85f10caa04bc8d781290d5217641e68115033e055c00b816f00f6040411490491fe240b4822853f031631d44e340d58152012c0888b9900023dd436080b10056069c0a8407d88a601f205cc357009502c60898001805602c400080a90096044405c812920de05a47f880d5169e21e2058c02b000202c483780a900960444135816902c7096c3ff871f01ab066c5ba902d208a131c82c8edb11b502c605c814d0b4200ac054804b022200041058163122a02c414980d482d341bc82284812209035636082f501aa4262058c0b90ac605340a980a900962454360800105ea0204361814506da0444864867d069e255c0588363120619420b1c0b9029a063a05cc0010152012c0888b991eea1b0401580b902a3443c82f848f025e026c3288521112504be0b6884481372dd48169045098e37fc04d8ec4817302a4025800117323dd430f85990172168206ac9850cb102e636082f511261b0c4c281510cb1000606a829d0152012c08880b901aa000431a817f0d5e1a441ca86350d8a16ec0258279022200ac61e859f04fa05042298185091e2f1c8d7837f0bda06d40d183f105ba44140fa83ac81ab02a402580b901aa05a42cf40d58152012c48a86c3022202e4000802b187a167c0a0845301aa00cc20a84db0c3e17844cf40d58b3e06d40258291006200ac61e859f0282114c48a86c30d820afc32e862d22e2267c30f40b78dde1052000c02b0152012c088836d173209f405c8c3d20be02dc000867d08a605cc89c8378800302a40258b9904f23dd436086af06da044434884150002329426e865511250006054804b02222e6401580b920be0db405b867f00023ef414640018152012c0888b9904f200ac05c8f7504fa1b0414e828504d6417c15a81db016e05fc3b581630352412400081d4816f035436980b6817302a402586af06da1a440d58145029a054c0e984530c6a01f405c839504c501f635790d50d1a0a4403e40b98152012c48a86c30056044431a81ab02a605340a281d308a646bc1b68295006602e420a84db0b42097432483c30aee4414054804b0222192415482a3005602a402581110c6a05fc357836d0d220dfc1d68433089a04bc4de427b93a62dea12ec15105ba097413d4295852209a416c829484bb3d1c1cb41ab8152012c0888f7517321b0c13c827d03560e4a105c8e110b2223443088bd0a5a233a0fac20b08b20eaa06ac0d51255045e4418b47166e2d5c5bc8b7716ca131c5e885fb0fb21f4c3a287e30c422e7485440d5937a25dc56889a315c102565be8b5b0c9e3482015c02b0222000a01ac4170d520db42e28ffd0f42045c642840b0c3e32247f2829d079d00ae01a800306da00ac20b80a90b8a09e47fe8691012a18ec8ab81c8812b02a4001802b006a0db420b85c51ffa1e840df812904d602548ba904912c61b3c5ba898710a21ce40f64095806a00ac05482ed1ff900ae01a800306da02a404a825d03ea02bc014802b01aa18047028c90815f0d440a281530b6a45d4354863b06da0d5c018848b01b643a448a80af053a3e241e543578d520db401982910bb20f2a1a8c4ad06ad07d6001825d012a00d405483510d5218ec1b681f513360a0e01188931f06432a0facc550b6218ec2cb81f5031e12f4141435186a2168a0fac6a906da1a447ba83570d6e329c0fa43578d223dd45cc86b712c222921a9c01704ed0d4612e812d0005)) (q (ReplayFast.packedGroup 6 0x1db44518126819b1b0c51989930199059e23184ed03b2434c04f41638d0e1a2409341618ad2447a0aec0012055054e043888682a30cbc28d8caf0d9a1c4a0a7c43100e905360c68a4a82970c7c744407f8b6218ec03f8660828f09cc1b282c7181a43743ff880920f21d7c17883fc828b142427487b4828712d414c41418f063e8a09dcfeb1fa615bc28b884b1e1904ce00c874a8257358473684b91cd1048e6fb8d39097237ea08bcea30a2e3aa2088c0811ee2257206ccda50b0e12e425d8efe80fb036403e896281b301f483740d5814e0402069c57b10d502f605e83c6816f02f4256407d80fa02dc06a800101b21fac06988fd090640ac3698d2120f624aa06ac61f0b26045c03e80b70c3e00042d7868f193e048c06c87eb022223f406a8f770fc220045e982732055045e05b807d0002044406c811701aa23f42a080010fd6172c2f98cfb06ca40aa091c9bd1966265208bc5a914f90446501894107c62bb206cc94b161a0f8c50640d5940e250c1f18af481a724ec57083e313fd02de8ea807d220a01f48958ff10002120c0cd902b018602dc2f983810cdd02de06180b707460752061d1bd15d902de59383a316b902ae8788e4e814b0354330407d800201f4898409b8c760294519407da3aa01f2047c37705223c8a03ec0011236026c36b86cf0906023c03e409b8d9e44ac4c0408f86f62bba03eca0f07ca2c3a00ac08f0bbd002e005807d002a0d6c3f78c790c6e019c31488928017187c00080150c6e1abc03e809b07ee02ac19f814500d2246c3ba80b70b26002a05bc23f0285002e3558069088241b434785e303be0ce40c090ff010205046f0847b0ac2002c0698e9508e6390a055c001013601f400a861f07ee18dc05b841b223219e433a83f11c4a14bc16d80ab003a40947c684d904fe1974266839d057d02ae2cf841b0c6e446433c80c30cee16e40998111015604ec06c89fa822318dc88c841b0cea315424a8117195210bc08840b7802a000404d83f7073e18dc3ba891b0882429430a86ad106204ac3c3864b051e048c4a3871110563b8476f8271099612e476582bb1b11026e30f8001214a1ab441787df1062165c2cc812b051e026c05b41458c6e122c26c88fa828718dc1018c590122135c0ca414191f612ac1d6413b8b72141411c8a80826719ec800412d8c6e177485890fa824726942ac89a6822f048c21b4111822e037203ec07d0d9e000417b407d8002187c088801f002a18dc35785b1025a429403e870b017e246c8208641205a1b3c36b8b0f032e2bbc2f983a4825b106416b8c9f239219e4712412b9062192c0958ff90ab217a2095ca090da627a2091c2db06f9044636780b681370aac36989b713723ddc4da407f8c82058200fc6d71fde04ac30f807f0b32007a03fc6d70d9e00047f8807f0f3e2c3a00fc6cf003e00043f54071890e157200fc001003e026c038868f003e16bc36b896713c616642c9891f1592044409886991362174c64f8a6c80e3007c36b8967158e000403889e2803f000400f86cf00fa1a3c7f086d70c3e400c2d78c9f137e048c71d81310b3224b2091c4811235007e36b81231fc204cc3678a7f16260d9486689bf0c3e18f4096891b0b26007c2408b0f15de0f4c0f741338dae1b3c53f897915c62c4c11d8c4f2289048e36b86af024618e403e812d8d9e187c19f835b017e246c5778b0f0c9e1a52091c6cf084604b409989f506ca048a099c6af0daa29d431a833e825b1b3c4fa89bf15c601fc2438e3a82571b3c83e4123961e1ba44df40b78dae27648158b0f016e26fa08ccffb14fd045e31a833b0511044613983e702620a3c1c688310eee1ab4391866281f315b42a640db8a4211da06ac0d11309034e000880e819708743a840bb898e284205cc131122102de1398916816b313c69340b1864608c2057c3df094102a61e986ac81371b5485f40958a821b9a03fc2d313e901f68158ff100e2400a03dc9eb12de2b64038c1390cca4054356406d81fa0c6202cc24102dd014e54784c7154d012e2ea904d04a500d64a184c7127100ae48e86d7126100a631e83550cc1008e3ad8f128007361c38a83e08003000416880290056008c0018c850d52168c000863b083e24541b683ef0505008e00080290006187c31d86e30286107c48a8c8506da0fbc011829d0cf64322015c02911ce000a014c0010d22000c088836d0c7600a4015803500a609e413e804b025a000c1b683ef07321aa414e8058809718ec35b86c312c209dc025405380061aa41f780010d222e6448a81cf0d6e1b0c14980a9016204aa01ac003005600a41f7800104ca069c029402b8052000c0888001005600d413e861f0c760d0201ac06d005600a400189150c3e000c08880010b3e052c01a406d805600a4000800302220fbc7ba8b9904fa187c01ac6c30c7601c2015c0010d221abc05b802b072a051a015c0b70052000431d800302220db434889150d8600ac0a0814b017500ae2cf8029800600d4015806d0052245414e80030d5200041b683ef02220f2c06980ae8053054c0a2800100061aa431d836d07de1a4435b80db016a00a405c406d8056054c0a28001006a165400186a906da0fbc348807d18aa187a015c0350a9600042ca80030d520db41f7802b0d223dd45cc85931af201ec35b827902f203e47de824702ce) (q (ReplayFast.packedGroup 6 0x399404f83b703be3cb471f40d3807a04ca021c05b007a1f6a020c1f1049100f6753803d09ce01042ca8042807b3a9c2b48ea1013a155400480d30b2a06d46b9803d14961bd4376881709123a8c231819681a73a9c2b48ea1013a15540048005125e45346b9803d14961bcc37a8feb0dda205c2448ea30022118c75284ab236e24cc2b685831d52171c0b58e3e813b001425d806989a635ca021c5691d4200242778de5199235cc25d802a808315a47508ea70aaa002400280431d46134c2558d731d4a12ec01e8a4b09d2118c02040438ad23a847538555000a12d423085a10292068c0d981b5037638fc73b8d731bca00f40a684ef0083343c37a40099d4e00240698e77030a0014121400981a639dc0c28005049600240698e7703fa389c0218d730bc600e402085d11d4603b4285823480874314004404180120614664800901a639dc0c28c93192a35cc02080431c4e070485d863f00d212ac27a81c280d342ec0e087a50559010e6b980411d4212ec07680d31cee06140c48e3f0b0603048c7802f1cca20b42558f071d523a9475585a509d23e8c88080de8083005c7138189008238fa00bc4670561002600b8ea1008601a404e8e3f00c2379407380d31cee06140028c93192a3dc46b981891c4e016c8e98e9f04863c0c41181df03fe08042f58e650d8a3aa4086850d001226847528e9b08d2188c19882fd11420b8204ec3c91c7e061400280d31cee090c7e1841b1e0616cc6498001066a32547b88d730d8a062431a8e271046058443f802d05fa4042034c043002e3a846f280e701a639dc0c28005022a06740c0817d231e389c1d0802d004e040c08f8e65007e038c0f2817b1d4601940c385d1120a167c2d085af0bd63aa400482211d4a059c7558195078a3a7c0c586cd066210d44be809d0c4601a20cacc7d1f86090c20d8210830f034c29c8e7682f7034c73b8115033a389c6f28185231e39940f2817d0206005c7508a4309563aa40048ea482cf0cdc29088a2822b379400b8ea10086034c73b8185000a3dc46b985830afe174408b804f9e06164c02784e7091d03ee6b9803700b615b464a846b08da11a423384051d4a3a8c2e88d191ea1010e00b8ea101a639dc29c804281a3039c44a809e8087005c75082bf00ba35cc02180011bca034c73b8185000a08e471381891c7e0104751850b0356013e01b8b090dea4184073809f199a077c2f182448083119c0204043830a00147b88d730ba20afc233858f0ad2389c0c48e3f0083160c25740179bca039c0c2800509de005c25a84bb1d4635cc15a808105763a3c00e8e9d05de010466187071d561dbc191834c802f3794277804308f6013c06880fb022a024475284fd08c612240008555004e005c0c2886302b204dc71341159ae613bc07380d31cee038c5f7822e81f7013c6b98de50e1a0652068c04f1ae63a746f280d109de1c0c3de87cb0f36010428a82e705d63a3c7558e9b04b20ecc19e82df1d4a18541a5404f9bca03ec00e804f022a3a3a092c0c11c7d0456277804301ce061415d8e9d00821c0c38490310f461c3c28a8eab19863a8c285881709be14c42aa856d0bc6167207dc185000a0202071c50f0a1a3aac4608ea881a7061400280fb1ae6034c71f8187229a389a069c0fb1ae606140698ea7000a3dc4750918f0ada3f0415a82bb1d4633247478e9d1bca0bbc38e40d381f635cc0c28005022a034a06dc00501a7462c7f28ea91c4e00147b88ea1008e39940f08c93192a304c6648e8f1bca038c0b38ea505763a743dd85c11d3e1bfc0bd817d19b6034c751811701b6019438b83231d55045607d8d73030a00148a640fb845206140378193054a389c08a812500de08a407d81171d46064c71382a5022a03a40c2817d0ada00040b08ea118de00f454c887c83173a6c195818a813b020c16e851905ce3aac04e832f1f25065e2558ea4832b1bf4253418b87f6021411683fb010a074410f87330b99060e10c82171d3e060c71f40fd8afa03f47514005800a25120bfd1a11d4903f62b6857f050238fa07dce77032a35ca06fc50f0a65034684584a6800b065c75380d101be059460a8ea10b0615f40c58bc31c7e3aa407e80f501f63a944778de700c23a746f28e77033e1bfc3c1800509e60c7430a91491d35037e0cb80d11d5605fc0d38ea91d4e143c06f84bb1ae603f407a80fb1d3a379473b84ef033e179c88541a79d4e143c0cb80df01a23f148db857d1d423a940e284bb011213a4017801d1ae63cbc07e80f519b639dc74e8de51c7e067c1918061042e3e4a0cbcea701be174475180fd01ea03ec032850b096a3a746f28e771d42020c0d386ff20c2065c75583231e4a001410a82171d5207267328c171c7d065e07e8e9d1d4e03ec73b80f51bca069c37f87090e1e014406f81c903aa3aa40cb8ea52162178c799419781fa3a7423481d31d36073c0cb41d9835a38fa0eac0fd1d3a03d46f280511d4e03ec73b81a703921c24387850b01be179c29a41d38c5233020e7d09f01a22f9430a8a8a83933a9c0d5c4e709d63a942348492834f01440cf84eb1d4a11a40c7419f8082065e15a8e8e832b061415281930afe207c71341918afe38fa0c7c4930562139c7828e26831735cc75385d1097605fe78e8ea082f309cc3028c4f080105a6108806b858201aa093c903041a) (ReplayFast.packedGroup 6 0x3ec00480111d42037c6b98a4b0de63fac78680d281f7001c7138103020a0492073c0111d42002407086f3149635cc06fc1b701bd03862b680111d423f4c7f584df1d4615f40098ea881bf03146648de4818b004475080df0ada03140db8bc31d463a9c02780e709de137c28584b503be40c43e582b72279031606f856d0126020c0038e27001200146b980e1009e079473280c50a3a11bc2be85830eda3aa471f831b020a0894448851b19863aaa062cd730ada004475080071c4e00247518c6f029e1bcc7e98feb10fa031408b91030321037e0038e2701be39940f2804e81bf034471f81711d52001c713810500223a840048ea701be038e2558ea281bf12d42858f0d0ade1ca43d8887c8023001c7138009076a379400884ab1d463a9c02780e703ce079473b8e650a7235cc2e8814f0de6034471f813b01a705c475440d1823a0302039c4211c2501a646a8074809f3a9c07380071c4e00fc002804f00d215b40688ea300e63a8429c8f71002239dc0d68ea51c7e13ac8838a91013d01ce285807281a3039c0038e27007e00242be85831d5238fc00981050e4241847d58829013e04fc75084e70aaa01444134069809e3a9c07380071c4e00fc04980691d4612ac75284eb0a12027c37f87090f061c3c29a80d10a723f1473b85e71d5103462558ea51d4e002475084fd1f46454c75485e70b7e39dc0db893680d33a9c0038e27007e142c0348ea100e713bc25a80d080d33a9c02780071c4e002400285391ee239dc0d68e3f020a085c0348ea509d61d0441f85e31e1101a60038e27009e00147b881ad1c7e041429c8e7700a200fc0048469031e1254381855500e5013e75380071c4e00fc0048d7311ba3a8402784a901c61bcc37e84e709d61c3c752801109563a8c03491a11d5101a6073850b0a6e00243d5813b1cee01a471f404f9d4e00246b988dd1d42039c2e88bc31f8a3a947548bf70e06401467e8013800e389c004856d0b0631b471f401197863a9c00280111ae6037c2ca8f708023039c07d8ea30a16001c713803f08d215b400480750de61bf47e9870f0946004407e8e3f0afe3aa402780131ced013e0038e2703ce179c06940138ada11a475180fb01ce00240038e27007e01d437e870f0a161bcc7e984a3002203f471f857f1d5201940418091000a06a4027852101ba004c18d80211d3d013e751850b00ca3aac00480071c4e00fc07380750dfa1c3c8458005009e3a741678cb90b8e24ca07ec00919ea3d0c2858f0d1d5240cc8b840df977a379407d84691d46142c2b6800500a2020424884e7000e389c0048539035a39dc71f8f05042e037c37f40fb88d215b40038e27000a174402883b90a723dc42ca84911bca39dc0d684e71e0a38fc3819005220d01a62f181a900b7001412540438ada15bc01e918f1c7d010671f81051e1900de75382bb000a0ad40288081006e3a8c482803d1d5201042f1850b1d1e3a7407980050a6e1f3c3b78d350e323a6a020c6610c76123a01ec56f03b100de01b8467007a014424a403d9d4e00dc23384ab1d4a00f46b980ed000e389c01c85e300123ccc3f287ca807b139c275849100ae379201bcea10bc63a9c01b85eb1d52143401e8d73036e167a01ec0090976292c07688ca806f3a842f18ea7001239dc01b8d73002e065a01bc007095600dc71f8fc1035a036a01bcea11d4e3a94274850901e2178c0038e270012085c3a08de50f1e077c3a38260802f292c8868144800f001c01b80171d4100de7538007000a134c6b9803d0a1a142475491b71d49001e002800709a635cc2f18ea31d4e174428580ed007a3a842b4803709ce14c402187ca806f00f475080ed006e001c2f18009000a2adc8a08de508d212a475286fd09d6396201ec037000e178c004803d149644343da4037800e178c004800503be00dc6f281fd03f239dc732821500823a8475380f104661d0c8458a4b00d10106002805b008235ca02dc0371bca07f473b81f91cca085400385e30012077c75380f104661d0c8458207000a324c64a805b234e3a3c1868be680b701bc01b8de503fa016c0034037800e077c2f180fd1d4204546b980371cee3a9c02d80d381c2002425480d30df23aa437b87b880b732247e285d0806f04546b9803701fa3a8402d81df000e00240f88e65021a38fc24f819d1d4e03ec0a480e309ce2f620a4c5830ba10436086821d1ae6038402f808300123a9c0a48feb019205ac28585090ada065c75141499d4e35cc01b80e100121bfc3798bf7013e12a475284e70ba211a45ec84aa819308740048feb01921e1436481cd063610b41d083f9087e3a7a08ac0fd1d42001402040fd83be002400284d31ae6237475340e38952038446940799ae6002403c40df9fa63fac251801102d5034e0788009006e12a437a9061013e2fdc273817e813b03c400487e90f95003e002800f06423aac4218e9e808735cc00487e8807b001427384ef03763792003c849000e3a8404e8ea6800f001c01e859a800f00f40028041000e123a020c1b51ee1001e6b98ea70ada010c75180090972001c73b80fd05023aa471f85e7034624ba003c00900863a8c2b68cf51e8603b425c850b01a6016c01e81b3000e055c3d881fd0dfa12a46f2400789ce010c751805b007a0024002916309463a940038bbd00ea379437a804120c2)))) (q (q (ReplayFast.packedGroup 6 0x13ac1df8de4804f00f42b6800f1cee00440038005018206a40138121023e049a01ec56d001e39dc008800d1d4a001c713800903be00f46b98039035203ec0688e65008217ac7548ea70ba208842d280ed22510106007805b1ced00f62b6800f1cee004400281a5231605f2008cea3001e39dc0028e3f007a00442b78ea9036e4062008c03d0022001c7138e3f020a00347528ea308ca1444032800f1cee0224020872110ba418428384cf0c2a010c75485a51cca011c0ef81f31bca00fc04f80e501461b7c74e82e7049a0b148088e9a808f003c73b8b3d03ad010e71f801100821c848308fd90086011c045408d8a4e035a023c1df011a011c732408d83be003c73b80071c4e02340f988c11bca3a7401f80e5013d011e00287191d36001c713810500122fac44283f91f023a7a021cea3001a3a9423285111c7e0044020872110ba133c30a8fab20c200f40038e27020a01940078e77011200246498c9518d60ad474780450dbe09340238e650116077c09e8beb04da0fe405182e300863792045c00f1cee001465d404780ca00347528089000e389c0828465008a1b7c0078e77000a32ec0038e27008a3eac830800f1cee00240ef81f3027a379413680a2808300347528ea31c7e00442328511007a001c713810500ca022400491cf1e1a0edc8e383a11d52399474f82b51d1e011402084cf0f7a1b841288b511d35010e18287d0808300140468843001a2d44635403d9ae600442e880071c4e00e40068ea51d4614440048ea701da2fbc03a40119c7e3a9c273800d1d4a003c73b84eb09d237947508057077e0eec0ef8e65002203b429c8d728023001c713800d1d4a3a8c2888065001e39dc04480090a7235cc2e8803900ea0324379400f800e389c0048005001e086c753801101e2179c6f280431d42011c2738ab703be08cc3a1900501163a8c01e8040811700446f280431d42011c27380570751011e0088de5008e018402f8e3f1f6635ca023c00f1d4e179c078800d1d4a144c10d8089046200446f280431d42003c75385e701e200347528513043600240238e3f011600f40488eab06460ca474e8e9b05f6077c78f403d80223794751803d1f66174201ec00d1d4a119484590311d4e03c40038e2700121fe401e90ed1ae5024623385831e0d022e0078ea70bce03c40068ea50f963cca023c0071c4e04140218ea1001e3a9c2f380f1001a3a9428980090a6a1f2c80291071e1a15b467e8ea2808700446f2800f1d4e179c078800d1d4a144c10d8089000e389c004846309d2005c6b98cc9008612d475181ad057638fc74e806101623aac60a80130e521c3c79940438002011c23d80f10a621f2c3e687a30dee1224119813903be1e3c4fb403d801e001c021856f007a036a007cea9001a3a9404491531d460194288800f1d4e00442e88de5018a0aec74e808b1d3e3ed4755845b0ec1022e0068ea5011200de3d380ef0ed1003e00480071c4e3aa401b8d73007203a403a86fd0e1e1bcc845809d22a63a8c75380111bca015c0458e3f042e003a045cea9013a00446f2805701163a9c048890522a63a8c0068ea50a22119400480071c4e00dc6b9803901d201d43798fd3094a1a8c37e870f211601940448005192632540078215030608647328e9f023a2f8c42183c51d5613e43058033049a1b6c084810b0fee15ca007c08b001a3a942888065011200143c2831b001e037474e85271d56054c74d81030a6500de04e80910bb600147b88599006d0276048809d0bb5031610a821703910276750800d1d4a454c7518511000e389c00485e31d4e03c427480170a6235cc3e487cd20c21bdc7828de50f1e33240ef81ad04c238fa048d1531d46003475280071c4e15b42bf9163021a38fa006c0c51cee00346f28011800e389c0f3804e801b031473b809d1d52086c06f8ea7013a13dc27a80111d4200246498c950122077c00680e10de6292c6b981c32159003600680e2813b00348db8ea28123031473b80f100123aa406985e7046500360628e77001a399410a808501ce037c75384e700223a840488005013a0c6c06e409d896a142c03280f10bc9003606f84f709ea324c64a81fb01ce0014048809d01ba0c6c75380111d4212d428580c51cee03c4004901b1c7e085c6f8800c813b037c75380111d4212d428580c51cee03c427380071c4e002475480d30436179c119853103c21f2c04e8e65206235cc02184de81cf037c75380111d4212d428580c51cee03c427380071c4e002428f8ea901a6086c2f382330a62077c0f087c71cca04ec80d8e3e81bf031473b80111d42002475380f101ce147428f8ea31d52034c25a821b0bce08cc0ef8a6901be35ca073cea7018a39dc0088ea1000e389c07380fd0ada15f42bf8ea31c7e142c25a887d021b3d1488340fd8bc2039e0628e771d4e03c40088ea100123aa410d85e701a608cc0ef8a691ae612ec06fc09d0f55034e39f80e101c61cfc07080d30012004475087432116292c6b990311d52031473b800709be010c01e813b01b7036c71f40d380223a8425a80e2818b3a9c07380e30012004475080df1ae6292c37e870f211603b402f80e7018a379407e8e3f0182034400c8e65010a043411080d2821b142c0088ea10122001481a831b01ba1484755815306463a6c0a18e9d0207139c60f40fd81ce) (ReplayFast.packedGroup 6 0x3d644a2816509763082010c7c706420082054c06101161ae433086bb0d1e30540548b890b3e256c2cd40a9928a1aec347859f0b3617bc0d48c290972308a030c08b0d721984347894500c2305403e80b1010e167c35d868f015102c603e80610d761a3c5d1859f0153166c0dc85ee813333fc68184b9175501860af8f59178602640548061044a34945dc81dd1a3d02a60458ccf173e077466540618d72022c0af8f591786198404c8cc3003a00bc2b6894500c202a45da8bb91762028c27480b101730c7c5cb82a7011d02c628680690bc6187a054c68f0d2212ec6928d1b0a26025c651806d030a06240ac8c00812f0a9c04b409981161ae4330815f1eb2330c00e802f02ca15b46818bab198a341c2868225015201b464c82a7013102a63478691030a06240ac8bf88147022c8e880f3173d028644f8c86813f18a4341409d8116331c6788c5f0f762f5a04cc07d19b9025e03e8ce4812301f466f408f80fa2e8a045c2bb00fa0ae435d868f0d722e8c6728945097612e466e8cdf091e2f0c44485008113251434784bb0972337c67f805508d2155c5fd408799ca12e466f4079842e01e200dcbaf003500d60cc80350892112c73d40259f220092042c6cf152d020e36786d70daa2c0403e80a90b261b5c03e86cf0d5a2b8c000902b0106165c4964083826e1992023c05b1e6d0036023800c806f011c01b4079808e1b9203bc047044501d602380ee8043011c010406d808e397a034c047046101760238c2a80b7011c36f4053808e1b82027c55f037a25c2024c129000d011e02386d7008e1b3c45840479156014c46688ab0092215c0428083009e1fc439e81eb0456213c2cc88bf16d2011a024c0850112016c2d9805d0ec61f8c83c871f009223344458b53083622fc347817511b22d7c46f405d80ba217c041808711b20bcc023405d80d222ec0448083119a01743f6872d11b213c424088b680d301a4358805b0106021c05688d9119a01743f6874516be237c16b8bcd1c1901a644580490f1a1d6c466805d80b6013e042808916a6013a02dc8ab00a71b6446b404f8b5a22fc2a08593118901267e480478002219a020ccc900da020201fc0eb063e3d3c0a540359d9e3b7c2278e7e80572fcc5fa86c4804f355c07c8b5c8037123c24a80570f890036031919a80071b0435b91b90d8602fc03b8903000602f40e2400380061b0435b91b9041a240c123800d00363154266848d0ad23cd4181802701ee18cc14388a302c5006e36086b723720d6c00f841900fa1b0c35b86c100ee02fc329819b003641bc88280bf0d2a193c061401b927227f45978647166202e4547400d801a0be400186290d821982009c2bb061d0036006835b00920c3a006c07d00060b9c185830705fe214c1598757128a18541d6812300ba15a423484931cc6139c01f80a10e061bfc845909f053a00141298ebb1afa0c0475e40038d821adc8dc800312060c1c10681e280071b0435b91b90832240c1068047048e1b0c03b80bf009200340668aa9003e0ef403e86530056277412385eb1206083402383bd05ce0c3c70f82e5003600b40188f2f0182071421e800307b20d2406c8041063e287c1129016801b1b0435b91b90a72012420c8903041a011c1238aa9077a033400f80bf0452207400683d50d821adc8dc801f08f610643618077017e194c015803500262dac503894302620b0c3bb872319162d9201aca9d156a014c48c89df026200d424e819a806b15a471a4013838e00d40278013026202ec4fe404f9ac639cc25c8e70806b071c0f48f690e6e27f45018a110fc630fa015c8b500562c944fc8a85162e2c740988034801b1b0435b91b9019a106403e8653009e15a40068652809f08245428b1d038e39aa024c6c10d6e46e416640478eda45ac07f858a808704d40f082c280832a8c07980e51a7d009e01381f3120500f631d8d2a801f1a5c007403987e6023a014c343005100d626381c71ed2282c16182190eee1dc43bc87450fc641e439d8f130b562d8c0f686690a8e152416482cb0132025c30d851b1f95009e0f98048802f16c41a34013806a2532008c4470cc1003e34e86a316b90036091812b03ca398a004c9ab139e10a44de40078b7210840568169062d00160028d73001e3a8400384bb1d4d001e0068ea90012001c71380051ae600e400880131e861be403c400d801215f40084009802212c40078ea1000a35cc008800d1d4a00242918ea71d5212ec5258017120a1bcc2df8140801f001c71380051ae600e400880091d4e03b40078fc51d521f54009400f99fa0042002c00f1cee00340038e27001200140db85391e5e332400c8de511d613f4000804f11fe077c0f281391cca24d430c81f7022100460138ea3001a3a940038e2700123a9c02091630f621bf40088d7300720d72008c03d03be013c6f2800f1cee0104008823d1991010601e800f1cee077c0278de5040608140f985d120723cba008c00f1cee3a9c008804301da0102021c00d1d4a009c75191630f621bf40078e770022001c713800921da010624d8d72807b009c0088ea3001e39dc0068ea5000e389c0048ea7007a3cc46b985d1007203b4034403d801e39dc00880050bc63ce4753800d1d4a3a8c2888d730ba2003c73b800d1d4a001c7138009007203b400b80751d421bf4387853109ce)) (q (ReplayFast.packedGroup 6 0x20c43b9815d000a04a416180070226354c135806f128a20dc3928801002611ec6458017097d004e02681b50061001e04188310c96251481685590109001600a80770c7e00140168019005e001c24a8013199218340408505019e0b940594013800e002c002802f00ee006424a8d31002500c631f804119921b0c282401387e605cc15483791f7a44d2003c00b000a00640168015010620c403b863f0b6a02242a7847b1e5e452c5ea826b000e33247de864c800f18fc280902700250016037902d128a020c41b872510622004002847b00a2322c8a580330062125408984bf02ba00544a2800b00ee001c00bca9b093a2ac2003c29106ee09ac04188310f0e1dcc4178007058600e413485f10cfa01e44c18131038e24fc00b813480730b045b181c7130612744c54033810620c44008c8b0c9625148168559002a01dc7eb863f0b6a12b442a8032800b01dc04580ad03b601dc00583a1010620c43b9815d128a0dfc00a80ad19920fcc15d902d106e1c943c3804b0582387c002825500724494212882b00b60e1c7088367008d016e1f981ad07623d7c2c6807f0b3500e670f83f3007202aa023c18500de011c76684c1097e0c7c28580f3035a032c722404780c6061423e848500b6011c390831f0d9206b4720404b801633241f98077010620c44a2815d0ee620041d082e705520014031825500963ae47148eb71cce11f4242831f020e011a025c06300960c942ea8c8b0e9e2894242904b00b6273416181cb020a06b471c408b82ba0dfc04585b90b6216d403d408b8d4e01da00ac0831062057400a826b051502262da85030aa1021e2ac8ff0802b01dc1ad80150c7e410404386550cae029c06e40878c7e043a03cc699012901de82e807d010620c4147815c80eb165c03e903d0b2a000403d40738b6600aa036c0110c3d01a6139838c80931004161826b009101964808aec801b003461a4061801a01ca02fc00d1ec901760068e1280af00347064045801a068201dc00d02e900de00691188057003464f4021801a25b200ec4811289006e2418944802f10942624011802e0036006808b0d721982006c011057a0032008c07d0022003435d868f0d7225147b08ce50036337c0b28c1519ba2f0c2be84fb036e33a405785e718ad006e6728f61030a2514006868f00ca166c0d6856d1836006c25a8cdc8037003435d86bd0d1e1ae4028848f092a117c234850101ea134c15a82a90a7200ac63b800518ae0114127810500f1004600686bb0022337c6619153003a3cbc2f74011811600344a28cbf19ca03cc2f186bb0d1e1ae4032850b096a3374247853900a2125427385ef18ae11a429a85010f8e3ed403a8cd8801b00440108bad128a00345d584b517690036008800d0d1e04cc00d8b891fca06bc047401b8d1e123c0088021175a01940458b9f0d72006c02b88a70cc22ed424a80a3006e02e45c98bb10a12022c5cf800d0cea1ae401d805d173618cc69a808d0ede01dc5d3405d8062003429384e70cea0cf416f8899025a2e3c2f1821700d100ee006808b0d7a1ae41ac8719062100de159808e8037004404586b90cc22e0c347848f09ce022c5cf86bb0d7a1ae42808469175e006c5c98627063e0c745cb809f173500460088021801a022c35c80c70cc100464a28011006e2514347848f013100464a28011004200de25d84b71a21008604c8944802300840458cc701d61a3c35c86bb06a600343308d110022166c2d1856d0afe061461180370a023434284803b193a3c2c0368cf1042e210c07b8c5e80770a9c04840378d1e166c2b68d1101161ae43308945001a11a445380890aae2ebc5eb8f3d17f6028462f8101006d004604586b90cc21a3c35d8353128a00342f58c5f0022343423488a70aae2ebc0808bd717f6028401bc84303ce0272008c00d0bd6317c2f18d1101161ae43308cc701d61a3c09986bb06a6139c02f85bd0d22130c2848f3306261f2c3e487c708be401442e8075099e33c430a88430022026c0eb856d0afe056c6208c2317c20eda010c68f02661ae435d835300be2514006808b097200842f58dd318ca00ec1898d1b0062117c2888037190e01740c2818d1fca30a201bc03118ca022c667800d0d2245ec06a8037108633da02ecc650116333c8e884e700be00346bd80370de61bec67b87830ede210c1a184cf1a6a035430a82df196d00ee632808b199e00343478469114e155c5d78bdd0202300464388430326079c01d8cf680431a3c4a284b9001a166c2d1857f1852251425c808b0d72198404591d1030a19e404b8ca321de3c2c3fd8cf6801b00840478021015201845c48583175a2ed40068bab00ab12d44a2400d804201845c481af176a2ee428680a30d761a3c2d1848f0266178c2f784e7214614d42728ba70f8e2e5c113800c804302a4030808b0d721984347805f23a202c402a807d00ba251425c84bb0176123c099816509ce021c68a8cc70b46428c28685e319e2008429a405d8b0634444a28d250a2e01f4672808b199e474435d868f096e168c68185ef0266139485184b3194633dc1d0805d212e052c1598c8680ab022c35c866100c202a4058856d017a160c0d781a3128a021c02a8c00817b251404586b90cc2018405480b10ada19c433b84b9097602ec0b283eb17f606bc02a80868177160c04c40b19852) (q (ReplayFast.packedGroup 6 0xd6c88d8045143a015c05284510962000c0428ece8013004400086af008a16bc01d8061000a005c005863d00b601f41d08425000e009c02e835b014a12c4001807b07e6002401a400b800e012c2148012801309041ad805901ba0a4c011400385ce061411580031cfe39ec15982a7057a39d473c803f1ad50006002801700b601f41d0800b000e003c000800d004e06c400482730032185403c802b00a200541478809003a1f843b3825f070a05443334019800a005c004800716ea1b4c00280170016001c00681b1210a046400e8146802f0004815801900fa001c00681b100ce1b4c00e8017004a097a00bc017002200142d780270c7a01841d384711f3e035c8204019800a00a200bc0050002001c8158ffb00fa001400080110b5e001c00681b100ce1b4c00e801708463ea401d814716e9005e00386d3008e06c40068067003a412402e807506ca005c30a80791f7217cc12f8d211f4e09c413a87ff101215142a190790ef61d9c029804310561d745f2845c802f18f40d8800d00ce412402e807516ea17d400b86412081005e14f902c800b000481581b1000a0084006904900ce007400d8016800b001403b4007800201f400f81b1001a00bc0188005003a001c01c802d06ca006403d8131070e00dc3bb4019803200443688599006500c600f800d005e006402e8065004e108400885b70d3e00ec816852916e9007e00f8021001a00bc0d8807d000200b400e804c803f000400681b1005e187c00f802d0022001c00e8599002f01ec03e81311c750036006861e801f017400b8429008100360088599009e001402a8c550c7e012400885b5004e0174000902b016e00341ad803d014a2a3402f82bd00f2000c06a800f02de00c2006c07d00f6004402e8063008a28740988003067220b47178ee90ad220ec664800c80c7285c67040558c7e1762027c001002216640274051804e06c402e8079001e0f5a027c077205606c403e807b009201e42f9808302624122024c15d0c3e01f4028805500920094027840080931b4c024405580423fec0244051815a20ec008805d0c7e16d405683c1004e015c2958539041d0126010802700ba019400c803900fa014402487e109a240b2028c07d004201bc01c404f8eee1c8c015c02b0361013601c8365003e09cc05a8384804b3ea40d882730111002e000800b005a10a4012402780ba01e4027807480371664008c011003600048158ff10da6009c03e87d30fba06c483c8767009a3fec002802100ee0204034404d8c3e06c402e807519f24514161840100f64124094826b04e601dc490806b02a9004600d80011fe2006401680110072017403a853d0d3e06c401387d30dce17cc03c402780ba3d7403a40119fe2001402e80650a7a007c000802d003606c4010827300a2414c008855c8037006c7f8402385aa0d12006c00d1b1601fc771400d80aa018c6c64005a05a009c0df808d16ea00140d884190d6201c476382c100da019c2fa8c490c3e003440d8a1d009a008a038c027037e06c40468b7500e6022c043806d00ba01347f8806700e21f9c789408b88321ac4045408780a21b4c0434027800a106420882c1081e0d8467381b1011a2dd42fa86b10c3e00340368a1d004e013403384c71fed023600280730a49022e50e861e81130004005408781023fca010c0210c3d02161f9807a80e701cc30f408384e63144034401b803606c2040c00b0272423203fc4b91289018e25d894480632dd431f8079208206c4320865d066601fc4064015802a00c4031917280df01e400f81b100c717cc0bc405d801a06c2027c49d1289008601081b0808b017450e400d801a187c4a285931fe2165c03d807d07120572014cffb0071004630387dd0cd60e2a006c61f128a0044357802900ee02fc2c9800d008a3fc4824902d00c6057409c91210fb200de3df807880232dd4135861f128a00a403b863d017e40b41ad831106320b04049801100ce01146e99151205100ae5e98078805309cc0ae4005800a187a008c5f5098e31242408498800b0d6c20c863d006e00a43588a1d002200ac037804f062a0c44534800506ea1112002c41304ae406c1598004809f0d6c31e81b105820b5c5ba9063207500ae30f863d0bb217b401540498ee61e1c0244005800a013a03dc00512e1009e0028026801300140044079800a066a03bc005221101d600280c280df00140974067800a4112031c00502d90176002865280b7001408d4051800a2422026c00521f1012e00288e8808f00144724041800a2a7201cc00514f900ce0028afe806300144fe402f800a2b42016c00513e5009600289de803f00144de4019800a2c5200bc00516b900560028a8e80270014446400b800a284a003c977000b258c03e8007000a007c2db80770842017431e835b074e401c7004007810620c43258945010e40b2002c07702ba0dfc00a80050d6210640038045004a019c03d400780ee0dac002c01502ba002c04188310eb21e1c3b9882f0742139c03b902d000e012400280790a8217d42fb86cf0dae25d40e38f6716c604d42d685c9044e0c9c21c84cf10ba1e42002c00502261b5c03240058016020c418877302ba001c16181290f0e01dc02480050c962514816855912d204c4367893d167e0fcc0bb80750379001e36b86cf14fd001600a80770106) (ReplayFast.packedGroup 0 0x30f8007001a009c008805d000a005c212805b074201f4000863d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35437 : (runProg 6 (evenMask 217) (s35437,get4 s35437 0) p35437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h64 h79 h84 h96 h104 h108 h109 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35437 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z691,(R Z5381 u127 127),Z691,Z691⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6150 u104 104),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7038,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4392 u109 109),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z917,(R (R Z5524 u100 100) u109 109),Z917,Z917⟩,⟨Z1724,Z6374,Z1724,Z1724⟩,⟨(R u121 Z2957 121),(R Z7448 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4790,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1108,(R (R Z5637 u96 96) u127 127),Z1108,Z1108⟩,⟨(R Z1974 u104 104),Z6604,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3373,(R Z7809 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z544 u79 79),(R Z5019 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1290,(R (R Z5871 u124 124) u127 127),Z1290,Z1290⟩,⟨(R u108 Z2223 108),(R Z6824 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z720 7),(R Z5425 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1546 126),Z6202,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7074,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R (R Z4451 u96 96) u115 115),Z270,Z270⟩,⟨(R u84 Z1002 84),(R Z5559 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1782,Z6428,Z1782,Z1782⟩,⟨(R u57 Z3031 57),Z7589,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4828 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1137 7),(R (R Z5691 u100 100) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z6664,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3424⟩,⟨⟨Z575,(R Z5223 u100 100),Z575,Z575⟩,⟨Z1341,Z5988,Z1341,Z1341⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u124 124),Z6866,(R (R u108 (R Z2293 u100 100) 108) u124 124),(R (R u108 (R Z2293 u100 100) 108) u124 124)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z802,Z5454,Z802,Z802⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6266,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2825,Z7238,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z312 7),(R Z4584 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1023,(R (R Z5594 u96 96) u100 100),Z1023,Z1023⟩,⟨(R (R Z1844 u44 44) u52 52),Z6496,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u126 Z3208 126),Z7659,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z469,(R Z4874 u124 124),Z469,Z469⟩,⟨(R u71 Z1174 71),(R (R Z5766 u109 109) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z6731,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3470⟩,⟨⟨Z602,(R Z5260 u109 109),Z602,Z602⟩,⟨Z1384,Z6032,Z1384,Z1384⟩,⟨Z2404,Z6898,Z2404,Z2404⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4248 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),(R Z5499 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z6326,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7299,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4716 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1073,(R (R Z5615 u96 96) u124 124),Z1073,Z1073⟩,⟨(R Z1921 u109 109),Z6544,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z3321,(R Z7736 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z497,Z4975,Z497,Z497⟩,⟨Z1235,(R Z5819 u109 109),Z1235,Z1235⟩,⟨(R u108 Z2164 108),Z6769,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3524⟩,⟨⟨Z653,(R (R Z5340 u96 96) u100 100),Z653,Z653⟩,⟨Z1404,Z6092,Z1404,Z1404⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6939,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z699,(R (R Z5396 u109 109) u127 127),Z699,Z699⟩,⟨Z1485,Z6172,Z1485,Z1485⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7046,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4408,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z940 u20 20),(R Z5534 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1734,(R Z6384 u104 104),Z1734,Z1734⟩,⟨(R u121 Z2962 121),Z7461,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4799,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1114,(R (R (R Z5642 u96 96) u114 114) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z6620,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3380,(R Z7834 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z548,(R (R Z5045 u114 114) u124 124),Z548,Z548⟩,⟨(R Z1312 u58 58),Z5962,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2232,Z6839,Z2232,Z2232⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z758,(R Z5430 u127 127),Z758,Z758⟩,⟨Z1557,(R Z6214 u104 104),Z1557,Z1557⟩,⟨Z2761,Z7108,Z2761,Z2761⟩⟩,⟨⟨Z290,(R (R Z4462 u96 96) u124 124),Z290,Z290⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5565 u109 109) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1791,Z6448,Z1791,Z1791⟩,⟨(R u121 Z3060 121),Z7594,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z440,(R (R Z4833 u96 96) u115 115),Z440,Z440⟩,⟨(R u7 Z1145 7),Z5710,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2024 u104 104),(R Z6688 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3430⟩,⟨⟨(R u108 Z579 108),Z5231,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1347,Z5996,Z1347,Z1347⟩,⟨(R (R Z2318 u46 46) u61 61),Z6885,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z808 u79 79) u96 96),(R Z5463 u127 127),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1611,Z6284,Z1611,Z1611⟩,⟨Z2839,Z7257,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4630 u109 109) u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1038,(R Z5599 u96 96),Z1038,Z1038⟩,⟨Z1885,Z6508,Z1885,Z1885⟩,⟨(R u64 Z3220 64),(R Z7668 u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z479,(R (R Z4892 u114 114) u124 124),Z479,Z479⟩,⟨(R Z1203 u20 20),(R (R Z5781 u115 115) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2102 57),Z6738,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3488⟩,⟨⟨Z615,(R (R Z5305 u115 115) u124 124),Z615,Z615⟩,⟨Z1388,Z6048,Z1388,Z1388⟩,⟨Z2412,(R Z6912 u104 104),Z2412,Z2412⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4308 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z859,(R Z5505 u127 127),Z859,Z859⟩,⟨(R u65 Z1692 65),Z6340,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2945 57),Z7355,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4732 u124 124) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,(R (R Z5619 u96 96) u114 114),Z1077,Z1077⟩,⟨Z1925,Z6558,Z1925,Z1925⟩,⟨Z3326,(R Z7749 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z514,(R Z4981 u96 96),Z514,Z514⟩,⟨(R u57 Z1248 57),(R (R (R Z5831 u109 109) u115 115) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2177 108),Z6785,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3545⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5344 u96 96) u109 109),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1413,Z6112,Z1413,Z1413⟩,⟨(R u64 Z2474 64),Z6974,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3791,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z703,(R Z5413 u124 124),Z703,Z703⟩,⟨Z1497,Z6180,Z1497,Z1497⟩,⟨(R Z2635 u52 52),Z7058,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4420 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z945 84),(R Z5541 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1760 u100 100),Z6408,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7507 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4812 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1124,(R (R Z5648 u96 96) u124 124),Z1124,Z1124⟩,⟨(R u7 Z1990 7),(R Z6634 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3386⟩,⟨⟨Z554,Z5199,Z554,Z554⟩,⟨Z1320,Z5972,Z1320,Z1320⟩,⟨Z2241,Z6848,Z2241,Z2241⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z779,(R Z5434 u96 96),Z779,Z779⟩,⟨Z1568,Z6236,Z1568,Z1568⟩,⟨Z2769,(R Z7132 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z295,(R (R Z4467 u96 96) u127 127),Z295,Z295⟩,⟨(R u84 Z1010 84),(R Z5577 u115 115),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6464,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7605,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z452,(R (R Z4847 u100 100) u124 124),Z452,Z452⟩,⟨(R u71 Z1158 71),(R (R Z5730 u109 109) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z6716,Z2052,Z2052⟩,Z3445⟩,⟨⟨Z583,(R Z5236 u96 96),Z583,Z583⟩,⟨Z1369,Z6006,Z1369,Z1369⟩,⟨(R u126 Z2388 126),Z6889,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4060,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z817 1),(R Z5479 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u64 Z1615 64),Z6300,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2850 u56 56),Z7266,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4645 u109 109) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1047,(R (R Z5606 u96 96) u124 124),Z1047,Z1047⟩,⟨Z1895,(R Z6516 u104 104),Z1895,Z1895⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7692 u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z485,(R Z4939 u96 96),Z485,Z485⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5795 u109 109) u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2123 121),Z6752,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3501⟩,⟨⟨Z623,(R Z5314 u96 96),Z623,Z623⟩,⟨Z1392,Z6060,Z1392,Z1392⟩,⟨Z2425,Z6924,Z2425,Z2425⟩,Z3696⟩⟩,⟨⟨⟨Z156,(R Z4319 u96 96),Z156,Z156⟩,⟨Z873,(R Z5512 u96 96),Z873,Z873⟩,⟨(R u65 Z1700 65),Z6356,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2949 121),Z7377,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4749 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5625 u96 96) u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6574,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3337,(R Z7771 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z519,(R (R Z4985 u96 96) u114 114),Z519,Z519⟩,⟨(R u121 Z1270 121),(R (R Z5841 u114 114) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u44 44),Z6795,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3563⟩,⟨⟨Z679,(R Z5348 u96 96),Z679,Z679⟩,⟨Z1423,Z6128,Z1423,Z1423⟩,⟨Z2507,(R Z6987 u104 104),Z2507,Z2507⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z713 7),Z5421,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1535 126),Z6192,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2738,Z7070,Z2738,Z2738⟩⟩,⟨⟨Z265,(R Z4444 u96 96),Z265,Z265⟩,⟨(R u84 Z998 84),(R Z5551 u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6418,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u57 Z3021 57),Z7539,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4824 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1128,(R (R Z5670 u100 100) u124 124),Z1128,Z1128⟩,⟨(R u7 Z1996 7),Z6652,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3412⟩,⟨⟨Z563,(R Z5209 u96 96),Z563,Z563⟩,⟨Z1337,Z5980,Z1337,Z1337⟩,⟨(R u108 Z2281 108),Z6855,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3612⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z784,(R (R Z5438 u96 96) u115 115),Z784,Z784⟩,⟨Z1578,Z6252,Z1578,Z1578⟩,⟨(R u126 Z2807 126),Z7178,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4524 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5586 u124 124) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1825,(R Z6476 u104 104),Z1825,Z1825⟩,⟨(R u126 Z3204 126),Z7644,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z459,(R Z4857 u124 124),Z459,Z459⟩,⟨(R u71 Z1167 71),(R Z5748 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2056 u56 56),Z6721,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3454⟩,⟨⟨(R u108 Z591 108),(R (R Z5242 u96 96) u115 115),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1376,Z6018,Z1376,Z1376⟩,⟨(R u126 Z2394 126),Z6893,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4116 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R Z5492 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1625 64),Z6312,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2877 u115 115) u127 127),Z7295,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4687 u114 114) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1062,(R Z5610 u96 96),Z1062,Z1062⟩,⟨Z1903,Z6534,Z1903,Z1903⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7707 u104 104),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z490,(R Z4964 u124 124),Z490,Z490⟩,⟨(R u84 Z1220 84),(R (R Z5810 u115 115) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6757,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3517⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z5326 u127 127),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1397,Z6076,Z1397,Z1397⟩,⟨(R (R Z2449 u79 79) u109 109),Z6935,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3712⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4356,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z892 84),(R (R Z5516 u96 96) u115 115),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1706,Z6364,Z1706,Z1706⟩,⟨(R u121 Z2953 121),Z7416,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4785,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1104,(R (R Z5632 u96 96) u114 114),Z1104,Z1104⟩,⟨Z1969,(R Z6584 u104 104),Z1969,Z1969⟩,⟨Z3355,Z7781,Z3355,Z3355⟩⟩,⟨⟨Z535,(R (R Z4990 u96 96) u127 127),Z535,Z535⟩,⟨(R u121 Z1277 121),(R (R Z5858 u114 114) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2217 108),(R Z6813 u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3569⟩,⟨⟨Z683,(R (R Z5361 u100 100) u124 124),Z683,Z683⟩,⟨Z1447,Z6138,Z1447,Z1447⟩,⟨(R u57 Z2516 57),Z6995,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z692,(R Z5388 u124 124),Z692,Z692⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6152 u104 104),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7041,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4396,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z932,(R Z5528 u100 100),Z932,Z932⟩,⟨Z1726,Z6376,Z1726,Z1726⟩,⟨(R u121 Z2959 121),Z7453,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,(R Z4793 u114 114),Z387,Z387⟩,⟨Z1110,(R (R (R Z5638 u96 96) u114 114) u115 115),Z1110,Z1110⟩,⟨Z1975,(R Z6610 u104 104),Z1975,Z1975⟩,⟨Z3375,(R Z7818 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z545 u79 79),Z5025,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1302,Z5954,Z1302,Z1302⟩,⟨(R u108 Z2224 108),Z6831,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z722 7),(R Z5426 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1547 u96 96),Z6206,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2755,Z7075,Z2755,Z2755⟩⟩,⟨⟨Z272,(R Z4453 u96 96),Z272,Z272⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5561 u109 109) u115 115),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1787,(R Z6430 u104 104),Z1787,Z1787⟩,⟨(R u57 Z3032 57),Z7590,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4829 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z6672,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3425⟩,⟨⟨(R u108 Z576 108),Z5224,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1343,Z5990,Z1343,Z1343⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u124 124),(R Z6869 u104 104),(R (R u108 (R Z2294 u100 100) 108) u124 124),(R (R u108 (R Z2294 u100 100) 108) u124 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z805 u79 79) u96 96),Z5455,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6268,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2836,Z7248,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z314 7),(R Z4614 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1025,(R (R (R Z5596 u96 96) u100 100) u124 124),Z1025,Z1025⟩,⟨Z1871,Z6500,Z1871,Z1871⟩,⟨(R u126 Z3209 126),Z7660,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z472,(R (R Z4881 u109 109) u124 124),Z472,Z472⟩,⟨(R u71 Z1175 71),(R Z5768 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),Z6732,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3471⟩,⟨⟨Z605,(R Z5266 u124 124),Z605,Z605⟩,⟨Z1385,Z6036,Z1385,Z1385⟩,⟨Z2405,Z6900,Z2405,Z2405⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4272,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),(R (R Z5501 u115 115) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),Z6328,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2939 57),Z7300,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4720 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1074,(R (R Z5616 u96 96) u127 127),Z1074,Z1074⟩,⟨(R Z1922 u109 109),Z6548,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z3322,Z7741,Z3322,Z3322⟩⟩,⟨⟨Z499,(R Z4977 u124 124),Z499,Z499⟩,⟨(R u57 Z1239 57),(R (R Z5822 u109 109) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2166 108),Z6773,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3527⟩,⟨⟨Z654,(R Z5341 u96 96),Z654,Z654⟩,⟨Z1406,Z6100,Z1406,Z1406⟩,⟨Z2454,(R Z6954 u104 104),Z2454,Z2454⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z700,(R Z5401 u124 124),Z700,Z700⟩,⟨Z1487,Z6174,Z1487,Z1487⟩,⟨Z2625,(R Z7048 u104 104),Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4415 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z941 u20 20),(R Z5537 u115 115),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1743,Z6392,Z1743,Z1743⟩,⟨(R u121 Z2963 121),(R Z7463 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4800 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1119,(R (R Z5643 u96 96) u115 115),Z1119,Z1119⟩,⟨(R u7 Z1984 7),Z6628,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3382⟩,⟨⟨Z549,(R Z5047 u115 115),Z549,Z549⟩,⟨(R (R Z1313 u30 30) u58 58),Z5964,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2233,Z6840,Z2233,Z2233⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z770,(R (R Z5431 u96 96) u100 100),Z770,Z770⟩,⟨Z1560,(R Z6216 u104 104),Z1560,Z1560⟩,⟨Z2764,Z7118,Z2764,Z2764⟩⟩,⟨⟨Z291,(R (R Z4463 u96 96) u124 124),Z291,Z291⟩,⟨(R u84 Z1007 84),(R Z5571 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1813 u100 100),Z6452,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z7596,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z441,(R (R Z4836 u96 96) u124 124),Z441,Z441⟩,⟨(R u7 Z1146 7),(R Z5715 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2031,Z6708,Z2031,Z2031⟩,Z3437⟩,⟨⟨Z580,(R Z5233 u124 124),Z580,Z580⟩,⟨Z1349,Z5998,Z1349,Z1349⟩,⟨(R (R Z2319 u46 46) u61 61),Z6886,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4012,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z809 u79 79) u96 96),(R Z5471 u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1612,Z6292,Z1612,Z1612⟩,⟨Z2842,Z7258,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4631 u109 109) u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1041,(R (R Z5600 u96 96) u109 109),Z1041,Z1041⟩,⟨Z1888,Z6510,Z1888,Z1888⟩,⟨(R u64 Z3221 64),Z7688,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z480,(R (R Z4896 u115 115) u124 124),Z480,Z480⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5784 u124 124),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2112 121),Z6739,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3489⟩,⟨⟨Z618,(R Z5308 u124 124),Z618,Z618⟩,⟨Z1389,Z6052,Z1389,Z1389⟩,⟨Z2413,Z6920,Z2413,Z2413⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4313,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,(R (R Z5508 u124 124) u127 127),Z864,Z864⟩,⟨(R u65 Z1694 65),Z6348,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2946 57),Z7356,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4735,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,(R Z5621 u96 96),Z1079,Z1079⟩,⟨Z1928,Z6560,Z1928,Z1928⟩,⟨Z3327,(R Z7754 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z515,(R Z4982 u96 96),Z515,Z515⟩,⟨(R u57 Z1254 57),(R (R Z5833 u109 109) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2187,Z6786,Z2187,Z2187⟩,Z3546⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5345 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1415 u20 20),Z6116,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u108 Z2487 108),Z6976,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z704,(R (R Z5417 u124 124) u127 127),Z704,Z704⟩,⟨Z1498,Z6184,Z1498,Z1498⟩,⟨(R Z2637 u52 52),Z7059,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z247,(R (R Z4423 u96 96) u100 100),Z247,Z247⟩,⟨(R u84 Z948 84),Z5547,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6410,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z3018,(R Z7517 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z410,(R Z4813 u96 96),Z410,Z410⟩,⟨Z1125,(R (R Z5649 u96 96) u127 127),Z1125,Z1125⟩,⟨(R u7 Z1992 7),(R Z6636 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3388⟩,⟨⟨Z557,Z5204,Z557,Z557⟩,⟨Z1322,Z5974,Z1322,Z1322⟩,⟨(R u108 Z2269 108),Z6849,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z780,(R (R Z5435 u96 96) u109 109),Z780,Z780⟩,⟨Z1569,Z6240,Z1569,Z1569⟩,⟨Z2770,Z7137,Z2770,Z2770⟩⟩,⟨⟨Z296,(R (R Z4468 u96 96) u127 127),Z296,Z296⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5580 u115 115) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1817 u115 115),Z6468,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u126 Z3197 126),(R Z7607 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z453,(R (R Z4848 u100 100) u127 127),Z453,Z453⟩,⟨(R u71 Z1161 71),(R (R Z5731 u109 109) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u56 56),Z6717,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3446⟩,⟨⟨(R u108 Z585 108),(R Z5237 u96 96),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1372,Z6008,Z1372,Z1372⟩,⟨(R u126 Z2390 126),Z6890,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4072 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z823 1),(R Z5480 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u64 Z1616 64),Z6304,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2851,(R Z7267 u104 104),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4646 u109 109) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1049,(R (R Z5607 u96 96) u127 127),Z1049,Z1049⟩,⟨Z1897,Z6522,Z1897,Z1897⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7697,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z486,(R Z4950 u124 124),Z486,Z486⟩,⟨(R u84 Z1209 84),Z5798,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2125 121),Z6754,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3503⟩,⟨⟨Z625,Z5317,Z625,Z625⟩,⟨Z1393,Z6064,Z1393,Z1393⟩,⟨Z2426,Z6925,Z2426,Z2426⟩,Z3707⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4320 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z882,(R (R Z5513 u96 96) u109 109),Z882,Z882⟩,⟨(R u65 Z1701 65),Z6358,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2950 121),(R Z7383 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4750 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5627 u96 96) u109 109) u115 115),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,Z6576,Z1957,Z1957⟩,⟨Z3351,Z7775,Z3351,Z3351⟩⟩,⟨⟨Z522,(R (R Z4986 u96 96) u115 115),Z522,Z522⟩,⟨(R u121 Z1271 121),(R Z5848 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2212 u44 44),Z6808,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3564⟩,⟨⟨Z680,(R (R Z5350 u96 96) u124 124),Z680,Z680⟩,⟨(R u84 Z1428 84),Z6130,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2509 57),Z6992,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3808,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z714 7),Z5422,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1536 126),Z6194,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7071,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z267,(R (R Z4445 u96 96) u114 114),Z267,Z267⟩,⟨(R u84 Z999 84),Z5555,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1765,Z6420,Z1765,Z1765⟩,⟨(R u57 Z3022 57),Z7568,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4825 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1129,(R (R Z5678 u100 100) u124 124),Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z6654 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3413⟩,⟨⟨(R Z571 u44 44),Z5218,(R Z571 u44 44),(R Z571 u44 44)⟩,⟨Z1338,Z5982,Z1338,Z1338⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6857,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z795,(R Z5439 u96 96),Z795,Z795⟩,⟨Z1579,Z6256,Z1579,Z1579⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7192,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4547 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5589 u96 96) u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1831,Z6484,Z1831,Z1831⟩,⟨(R u126 Z3205 126),Z7645,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z460,(R Z4866 u124 124),Z460,Z460⟩,⟨(R u71 Z1169 71),(R (R Z5752 u124 124) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z6723,Z2083,Z2083⟩,Z3456⟩,⟨⟨(R u108 Z592 108),(R Z5243 u96 96),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1378,Z6020,Z1378,Z1378⟩,⟨(R Z2396 u109 109),Z6894,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4220,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z845 65),(R Z5495 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1626 64),Z6316,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7296,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4703 u115 115) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1067,(R (R Z5611 u96 96) u114 114),Z1067,Z1067⟩,⟨Z1909,Z6536,Z1909,Z1909⟩,⟨Z3317,(R Z7713 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z491,(R Z4966 u96 96),Z491,Z491⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5812 u124 124),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6759 u104 104),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3519⟩,⟨⟨(R Z650 u109 109),Z5331,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1398,Z6080,Z1398,Z1398⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6936,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3713⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4368 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z901 84),(R Z5517 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,Z6366,Z1712,Z1712⟩,⟨(R u121 Z2954 121),Z7437,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4786 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,(R (R Z5633 u96 96) u115 115),Z1105,Z1105⟩,⟨(R Z1971 u104 104),Z6592,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3357,(R Z7788 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z5000 u100 100) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u121 Z1279 121),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2219 108),Z6818,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3570⟩,⟨⟨Z686,(R (R Z5362 u100 100) u127 127),Z686,Z686⟩,⟨Z1461,Z6142,Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z6996 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z693,(R Z5389 u127 127),Z693,Z693⟩,⟨Z1475,Z6160,Z1475,Z1475⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7043,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4402 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,(R (R Z5530 u100 100) u124 124),Z935,Z935⟩,⟨Z1728,Z6380,Z1728,Z1728⟩,⟨(R u121 Z2960 121),Z7454,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4797 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1112,(R (R Z5639 u96 96) u114 114),Z1112,Z1112⟩,⟨(R Z1976 u104 104),(R Z6612 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3376,Z7820,Z3376,Z3376⟩⟩,⟨⟨Z546,(R Z5027 u124 124),Z546,Z546⟩,⟨(R (R Z1310 u30 30) u58 58),Z5956,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2225 108),Z6832,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z723 7),Z5427,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,Z6208,Z1553,Z1553⟩,⟨Z2757,Z7087,Z2757,Z2757⟩⟩,⟨⟨Z288,(R Z4455 u96 96),Z288,Z288⟩,⟨(R u84 Z1004 84),(R Z5562 u109 109),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1788,(R Z6432 u104 104),Z1788,Z1788⟩,⟨(R u57 Z3033 57),Z7591,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4830 u96 96) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),(R (R Z5703 u100 100) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z6678 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3427⟩,⟨⟨Z577,Z5225,Z577,Z577⟩,⟨Z1344,Z5992,Z1344,Z1344⟩,⟨Z2310,(R Z6875 u104 104),Z2310,Z2310⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3927 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z806 u79 79),(R Z5456 u109 109),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6272,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2837,Z7249,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z315 7),(R Z4615 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1030,(R (R (R Z5597 u96 96) u100 100) u127 127),Z1030,Z1030⟩,⟨Z1876,Z6502,Z1876,Z1876⟩,⟨(R (R u126 Z3210 126) u128 128),Z7661,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z476,(R (R Z4882 u109 109) u127 127),Z476,Z476⟩,⟨Z1177,(R Z5772 u124 124),Z1177,Z1177⟩,⟨(R u57 Z2099 57),Z6733,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3472⟩,⟨⟨Z606,(R Z5275 u124 124),Z606,Z606⟩,⟨Z1386,Z6040,Z1386,Z1386⟩,⟨Z2407,Z6909,Z2407,Z2407⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4276,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z5502 u115 115) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),(R Z6330 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2940 57),Z7322,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4729 u124 124) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1075,(R (R Z5617 u96 96) u109 109),Z1075,Z1075⟩,⟨(R Z1923 u109 109),(R Z6550 u104 104),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3323,Z7742,Z3323,Z3323⟩⟩,⟨⟨Z500,(R (R Z4979 u96 96) u100 100),Z500,Z500⟩,⟨(R u57 Z1242 57),(R (R (R Z5826 u109 109) u114 114) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z6783,Z2171,Z2171⟩,Z3530⟩,⟨⟨Z657,(R Z5342 u96 96),Z657,Z657⟩,⟨Z1407,Z6104,Z1407,Z1407⟩,⟨(R u64 Z2462 64),Z6961,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z701,(R (R Z5410 u115 115) u124 124),Z701,Z701⟩,⟨Z1495,Z6176,Z1495,Z1495⟩,⟨Z2632,Z7050,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4416 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z942 u20 20),Z5538,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1756,Z6400,Z1756,Z1756⟩,⟨(R u121 Z2964 121),(R Z7469 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4801 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1121,(R (R (R Z5645 u96 96) u115 115) u124 124),Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z6630,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3384⟩,⟨⟨Z551,(R (R Z5049 u115 115) u124 124),Z551,Z551⟩,⟨(R (R Z1314 u30 30) u58 58),Z5968,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2234,Z6841,Z2234,Z2234⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z771,(R Z5432 u96 96),Z771,Z771⟩,⟨Z1564,Z6224,Z1564,Z1564⟩,⟨Z2766,Z7128,Z2766,Z2766⟩⟩,⟨⟨Z293,(R (R Z4464 u96 96) u124 124),Z293,Z293⟩,⟨(R u84 Z1008 84),(R (R Z5575 u114 114) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6456,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),Z7597,(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩,⟨⟨Z443,(R (R Z4837 u96 96) u127 127),Z443,Z443⟩,⟨(R u7 Z1148 7),(R Z5717 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,Z6713,Z2041,Z2041⟩,Z3441⟩,⟨⟨(R u108 Z581 108),(R Z5234 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1358,Z6002,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),Z6887,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4041 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z811,(R Z5472 u127 127),Z811,Z811⟩,⟨(R u64 Z1613 64),Z6294,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R Z2848 u56 56),(R Z7260 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4643 u109 109) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,(R Z5601 u96 96),Z1044,Z1044⟩,⟨Z1893,Z6512,Z1893,Z1893⟩,⟨Z3231,Z7689,Z3231,Z3231⟩⟩,⟨⟨Z482,(R Z4899 u124 124),Z482,Z482⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5788 u124 124) u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2117 121),(R Z6743 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3498⟩,⟨⟨Z620,(R Z5309 u127 127),Z620,Z620⟩,⟨Z1390,Z6054,Z1390,Z1390⟩,⟨Z2418,Z6922,Z2418,Z2418⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4316,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z869,(R Z5510 u96 96),Z869,Z869⟩,⟨(R u65 Z1695 65),Z6350,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2947 57),(R Z7357 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4736,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,(R (R Z5623 u96 96) u124 124),Z1082,Z1082⟩,⟨Z1931,Z6568,Z1931,Z1931⟩,⟨Z3328,Z7769,Z3328,Z3328⟩⟩,⟨⟨Z517,(R (R Z4983 u96 96) u109 109),Z517,Z517⟩,⟨(R u121 Z1265 121),(R (R Z5834 u109 109) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,(R Z6788 u104 104),Z2189,Z2189⟩,Z3547⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5346 u96 96) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1420 u20 20),Z6120,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u108 Z2493 108),(R Z6977 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z707 7),(R Z5418 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1499,Z6188,Z1499,Z1499⟩,⟨Z2719,Z7060,Z2719,Z2719⟩⟩,⟨⟨Z259,(R Z4432 u96 96),Z259,Z259⟩,⟨(R Z969 u115 115),(R Z5549 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6412,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u57 Z3019 57),Z7522,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4814 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1126,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1126,Z1126⟩,⟨(R u7 Z1993 7),Z6642,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3390⟩,⟨⟨Z558,(R Z5206 u124 124),Z558,Z558⟩,⟨Z1331,Z5976,Z1331,Z1331⟩,⟨(R u108 Z2272 108),(R Z6851 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3610⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z782,(R Z5436 u96 96),Z782,Z782⟩,⟨Z1574,Z6244,Z1574,Z1574⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7152,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z297,(R (R Z4505 u100 100) u124 124),Z297,Z297⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5582 u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1819,Z6472,Z1819,Z1819⟩,⟨(R u126 Z3198 126),(R Z7613 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z454,Z4849,Z454,Z454⟩,⟨(R u71 Z1163 71),(R Z5732 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2054 u56 56),Z6719,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3449⟩,⟨⟨(R u108 Z587 108),(R Z5238 u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1373,(R Z6010 u104 104),Z1373,Z1373⟩,⟨(R u126 Z2391 126),Z6891,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z825 1),(R Z5484 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1623,Z6308,Z1623,Z1623⟩,⟨(R u120 Z2854 120),(R Z7273 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4648 u109 109) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1053,(R Z5608 u96 96),Z1053,Z1053⟩,⟨Z1898,Z6524,Z1898,Z1898⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7698,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z487,(R Z4953 u96 96),Z487,Z487⟩,⟨(R u120 Z1212 120),(R Z5800 u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,Z6755,Z2136,Z2136⟩,Z3505⟩,⟨⟨Z631,Z5318,Z631,Z631⟩,⟨Z1394,Z6068,Z1394,Z1394⟩,⟨Z2427,Z6926,Z2427,Z2427⟩,Z3708⟩⟩,⟨⟨⟨Z163,Z4328,Z163,Z163⟩,⟨Z884,(R Z5514 u96 96),Z884,Z884⟩,⟨(R u65 Z1703 65),Z6360,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2951 121),Z7404,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4782 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5630 u96 96) u109 109) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1959,Z6580,Z1959,Z1959⟩,⟨Z3352,(R Z7777 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z523,(R Z4987 u96 96),Z523,Z523⟩,⟨(R u121 Z1274 121),(R (R Z5852 u124 124) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2213 u44 44),Z6810,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3566⟩,⟨⟨Z681,(R (R Z5351 u96 96) u127 127),Z681,Z681⟩,⟨(R u84 Z1434 84),Z6132,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2512 57),Z6993,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z716 7),(R Z5423 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1544 126),Z6196,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7072,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R (R Z4447 u96 96) u114 114),Z268,Z268⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5557 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1773,Z6422,Z1773,Z1773⟩,⟨(R u57 Z3029 57),Z7578,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4826 u96 96) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5685 u100 100) u109 109) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z6656 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3415⟩,⟨⟨Z573,(R Z5221 u127 127),Z573,Z573⟩,⟨Z1339,Z5984,Z1339,Z1339⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z6858 u104 104),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z797,(R (R Z5441 u96 96) u124 124),Z797,Z797⟩,⟨Z1590,Z6260,Z1590,Z1590⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7193,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4548 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5591 u96 96) u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6492,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 Z3206 126),(R Z7647 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z461,(R Z4867 u127 127),Z461,Z461⟩,⟨(R u71 Z1171 71),(R Z5759 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z6725,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3458⟩,⟨⟨Z593,(R (R Z5245 u96 96) u124 124),Z593,Z593⟩,⟨Z1379,Z6028,Z1379,Z1379⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4240,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z847 65),(R (R Z5497 u114 114) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1627 u30 30),Z6318,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7297,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4707 u115 115) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1070,(R (R Z5612 u96 96) u115 115),Z1070,Z1070⟩,⟨(R Z1919 u109 109),Z6538,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3318,Z7733,Z3318,Z3318⟩⟩,⟨⟨Z492,Z4968,Z492,Z492⟩,⟨(R u120 Z1224 120),(R (R Z5816 u124 124) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6764,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3521⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5336,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1400,(R Z6082 u104 104),Z1400,Z1400⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6937,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3715⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4369 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z904 84),(R (R Z5519 u96 96) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1715,Z6368,Z1715,Z1715⟩,⟨(R u121 Z2955 121),Z7444,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4787 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1106,(R Z5634 u96 96),Z1106,Z1106⟩,⟨(R Z1972 u104 104),Z6600,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3359,(R Z7790 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z5001 u100 100) u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u121 Z1280 121),(R (R Z5864 u115 115) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2220 108),Z6819,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3572⟩,⟨⟨Z689,(R Z5371 u124 124),Z689,Z689⟩,⟨(R (R Z1469 u30 30) u61 61),Z6144,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),Z7001,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z695,(R (R Z5395 u109 109) u124 124),Z695,Z695⟩,⟨Z1476,Z6168,Z1476,Z1476⟩,⟨(R (R Z2585 u54 54) u58 58),Z7044,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4407,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z938 u20 20),Z5532,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1729,(R Z6382 u104 104),Z1729,Z1729⟩,⟨(R u121 Z2961 121),(R Z7456 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4798 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1113,(R (R (R Z5641 u96 96) u114 114) u124 124),Z1113,Z1113⟩,⟨Z1977,Z6618,Z1977,Z1977⟩,⟨Z3378,(R Z7824 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z547,(R (R Z5034 u109 109) u124 124),Z547,Z547⟩,⟨(R (R Z1311 u30 30) u58 58),Z5960,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2226,(R Z6834 u104 104),Z2226,Z2226⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z725 7),(R Z5429 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,Z6212,Z1554,Z1554⟩,⟨Z2758,Z7097,Z2758,Z2758⟩⟩,⟨⟨Z289,(R Z4456 u96 96),Z289,Z289⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5564 u109 109) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1790,Z6440,Z1790,Z1790⟩,⟨(R u57 Z3034 57),(R Z7592 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z436,(R (R Z4832 u96 96) u114 114),Z436,Z436⟩,⟨(R u7 Z1143 7),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z6680 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3428⟩,⟨⟨Z578,(R Z5227 u109 109),Z578,Z578⟩,⟨Z1346,Z5994,Z1346,Z1346⟩,⟨(R (R Z2316 u46 46) u61 61),Z6884,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3976,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z807 u79 79) u96 96),(R Z5462 u124 124),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z6276 u104 104),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2838,(R Z7252 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z316 7),(R Z4619 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1032,(R Z5598 u96 96),Z1032,Z1032⟩,⟨Z1879,Z6506,Z1879,Z1879⟩,⟨(R u64 Z3219 64),(R Z7662 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z478,(R Z4887 u124 124),Z478,Z478⟩,⟨Z1182,(R (R Z5777 u114 114) u124 124),Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z6736,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3475⟩,⟨⟨Z609,(R (R Z5301 u114 114) u124 124),Z609,Z609⟩,⟨Z1387,Z6044,Z1387,Z1387⟩,⟨Z2411,Z6911,Z2411,Z2411⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4307 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),(R Z5504 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),(R Z6332 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2941 57),Z7333,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4730 u124 124) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1076,(R Z5618 u96 96),Z1076,Z1076⟩,⟨Z1924,(R Z6552 u104 104),Z1924,Z1924⟩,⟨Z3325,(R Z7743 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z503,(R Z4980 u96 96),Z503,Z503⟩,⟨(R u57 Z1245 57),(R (R Z5828 u109 109) u115 115),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2175 108),Z6784,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3534⟩,⟨⟨Z663,(R Z5343 u96 96),Z663,Z663⟩,⟨Z1410,Z6108,Z1410,Z1410⟩,⟨Z2463,Z6965,Z2463,Z2463⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z702,(R (R Z5411 u115 115) u127 127),Z702,Z702⟩,⟨Z1496,Z6178,Z1496,Z1496⟩,⟨(R Z2634 u52 52),Z7056,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4418 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,(R Z5540 u124 124),Z943,Z943⟩,⟨(R (R Z1759 u100 100) u114 114),Z6404,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7491,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4811 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1123,(R (R (R Z5646 u96 96) u115 115) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1987 7),Z6632,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3385⟩,⟨⟨Z552,(R (R Z5056 u124 124) u127 127),Z552,Z552⟩,⟨Z1319,Z5970,Z1319,Z1319⟩,⟨Z2235,(R Z6843 u104 104),Z2235,Z2235⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z774,(R Z5433 u96 96),Z774,Z774⟩,⟨Z1566,Z6232,Z1566,Z1566⟩,⟨Z2767,Z7130,Z2767,Z2767⟩⟩,⟨⟨Z294,(R (R Z4466 u96 96) u127 127),Z294,Z294⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5576 u114 114) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6460,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7598,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z450,(R Z4842 u100 100),Z450,Z450⟩,⟨(R u7 Z1149 7),(R Z5723 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2048,Z6715,Z2048,Z2048⟩,Z3443⟩,⟨⟨(R u108 Z582 108),(R (R Z5235 u96 96) u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1364,Z6004,Z1364,Z1364⟩,⟨(R u126 Z2386 126),Z6888,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4043 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z814 1),(R Z5473 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,Z6296,Z1614,Z1614⟩,⟨(R Z2849 u56 56),Z7265,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4644 u109 109) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1046,(R (R Z5603 u96 96) u115 115),Z1046,Z1046⟩,⟨Z1894,(R Z6514 u104 104),Z1894,Z1894⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7690,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z483,(R (R Z4903 u124 124) u127 127),Z483,Z483⟩,⟨(R Z1206 u56 56),(R (R Z5794 u109 109) u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2119 121),Z6749,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3500⟩,⟨⟨Z621,(R (R Z5312 u124 124) u127 127),Z621,Z621⟩,⟨Z1391,Z6056,Z1391,Z1391⟩,⟨Z2423,Z6923,Z2423,Z2423⟩,Z3694⟩⟩,⟨⟨⟨Z141,(R Z4317 u96 96),Z141,Z141⟩,⟨Z871,(R Z5511 u96 96),Z871,Z871⟩,⟨(R u65 Z1698 65),Z6352,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7362,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4738 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,(R (R Z5624 u96 96) u127 127),Z1088,Z1088⟩,⟨Z1937,Z6572,Z1937,Z1937⟩,⟨Z3333,Z7770,Z3333,Z3333⟩⟩,⟨⟨Z518,(R Z4984 u96 96),Z518,Z518⟩,⟨(R u121 Z1268 121),(R (R (R Z5837 u109 109) u124 124) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6794,Z2207,Z2207⟩,Z3550⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5347 u96 96) u115 115),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),Z6124,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6982,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z710 7),Z5420,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1533 126),Z6190,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2735,Z7061,Z2735,Z2735⟩⟩,⟨⟨Z262,(R (R Z4440 u96 96) u109 109),Z262,Z262⟩,⟨(R u84 Z997 84),(R Z5550 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1763 u114 114),Z6416,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z3020 57),Z7531,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4822,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1127,(R (R Z5661 u100 100) u124 124),Z1127,Z1127⟩,⟨(R u7 Z1995 7),Z6644,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3403⟩,⟨⟨Z560,Z5208,Z560,Z560⟩,⟨Z1336,Z5978,Z1336,Z1336⟩,⟨(R u108 Z2275 108),Z6853,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z783,(R (R Z5437 u96 96) u114 114),Z783,Z783⟩,⟨Z1577,Z6248,Z1577,Z1577⟩,⟨(R u126 Z2806 126),Z7176,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z298,(R (R Z4507 u100 100) u124 124),Z298,Z298⟩,⟨(R u84 Z1013 84),(R Z5583 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1822,(R Z6474 u104 104),Z1822,Z1822⟩,⟨(R u126 Z3199 126),Z7633,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z456,Z4850,Z456,Z456⟩,⟨(R u71 Z1165 71),(R (R Z5741 u114 114) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2055 u56 56),Z6720,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3451⟩,⟨⟨(R u108 Z590 108),(R (R Z5239 u96 96) u109 109),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1375,(R Z6012 u104 104),Z1375,Z1375⟩,⟨(R u126 Z2393 126),Z6892,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4115 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z840 65),(R (R Z5487 u109 109) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1624 64),Z6310,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u120 Z2855 120),(R Z7278 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4667 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1058,(R (R Z5609 u96 96) u109 109),Z1058,Z1058⟩,⟨Z1900,Z6532,Z1900,Z1900⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7705,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z488,Z4955,Z488,Z488⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5805 u114 114) u124 124),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2145,Z6756,Z2145,Z2145⟩,Z3506⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5325 u124 124),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1395,Z6074,Z1395,Z1395⟩,⟨Z2432,Z6934,Z2432,Z2432⟩,Z3710⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4340 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z885 u20 20),(R (R Z5515 u96 96) u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1704 65),Z6362,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2952 121),Z7413,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4784,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,(R (R (R Z5631 u96 96) u109 109) u127 127),Z1103,Z1103⟩,⟨Z1960,(R Z6582 u104 104),Z1960,Z1960⟩,⟨Z3353,Z7779,Z3353,Z3353⟩⟩,⟨⟨Z529,(R (R Z4989 u96 96) u124 124),Z529,Z529⟩,⟨(R u121 Z1276 121),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2214 u44 44),Z6811,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3568⟩,⟨⟨Z682,(R Z5356 u100 100),Z682,Z682⟩,⟨(R (R Z1443 u96 96) u124 124),Z6136,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u57 Z2515 57),Z6994,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z719 7),Z5424,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1545 126),Z6200,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7073,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R (R Z4448 u96 96) u114 114),Z269,Z269⟩,⟨(R u84 Z1001 84),(R Z5558 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1779,Z6424,Z1779,Z1779⟩,⟨(R u57 Z3030 57),Z7588,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4827 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z6662,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3422⟩,⟨⟨Z574,(R Z5222 u96 96),Z574,Z574⟩,⟨Z1340,Z5986,Z1340,Z1340⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),Z6860,(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z799,(R (R Z5442 u96 96) u127 127),Z799,Z799⟩,⟨(R (R Z1600 u79 79) u96 96),Z6264,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u126 Z2818 126),Z7217,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4583 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1017 84),(R (R (R Z5592 u96 96) u100 100) u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6494,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u126 Z3207 126),Z7652,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z462,Z4872,Z462,Z462⟩,⟨(R u71 Z1172 71),(R Z5760 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z6726 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3469⟩,⟨⟨Z599,(R (R Z5246 u96 96) u127 127),Z599,Z599⟩,⟨Z1381,Z6030,Z1381,Z1381⟩,⟨Z2402,(R Z6896 u104 104),Z2402,Z2402⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4247 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),(R (R Z5498 u114 114) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z6322,Z1659,Z1659⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7298,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z334,(R Z4715 u124 124),Z334,Z334⟩,⟨Z1072,(R Z5613 u96 96),Z1072,Z1072⟩,⟨Z1920,Z6542,Z1920,Z1920⟩,⟨Z3319,Z7734,Z3319,Z3319⟩⟩,⟨⟨Z493,(R Z4971 u109 109),Z493,Z493⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5818 u109 109) u115 115),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6767,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3522⟩,⟨⟨Z652,(R Z5338 u124 124),Z652,Z652⟩,⟨Z1401,(R Z6084 u104 104),Z1401,Z1401⟩,⟨(R (R Z2452 u79 79) u127 127),Z6938,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4380,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z915 u114 114),(R (R Z5520 u96 96) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1723,Z6370,Z1723,Z1723⟩,⟨(R u121 Z2956 121),Z7446,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4788,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1107,(R (R Z5636 u96 96) u124 124),Z1107,Z1107⟩,⟨(R Z1973 u104 104),Z6602,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3372,Z7800,Z3372,Z3372⟩⟩,⟨⟨Z543,(R Z5010 u124 124),Z543,Z543⟩,⟨Z1288,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1288,Z1288⟩,⟨(R u108 Z2222 108),Z6822,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3575⟩,⟨⟨Z690,(R Z5380 u124 124),Z690,Z690⟩,⟨(R (R Z1470 u30 30) u61 61),Z6148,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),Z7010,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35437 ok35437)
