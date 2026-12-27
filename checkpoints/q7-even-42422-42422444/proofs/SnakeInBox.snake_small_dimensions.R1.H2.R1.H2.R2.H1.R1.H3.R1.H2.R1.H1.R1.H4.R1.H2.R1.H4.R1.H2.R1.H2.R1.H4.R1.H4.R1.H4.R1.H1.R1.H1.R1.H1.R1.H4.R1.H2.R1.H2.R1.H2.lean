import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s42655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 828755801064947750) (lf 57349)) (node (lf 53330676293657) (lf 1143997876691959832) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 9371972904725949218860) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 1117024657037197384) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 79791760605869320014209030) (lf 117656804573195) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 774704902110019612) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173263995074) (lf 1117009263874179124) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 110620845065368920025317422) (lf 7453115184498247565320) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027071633) (lf 136348502523956) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 119852807651368) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 8634058111277509328950) (lf 14698569923) (lf 14698569923)) (node (lf 25233924214) (lf 999900281473581064) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715094462613) (lf 1008923970718318603) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 1144037459110920232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701855) (lf 1026937269984591936) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277079) (lf 7305703368091958116372) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335429) (lf 3375457) (lf 828759099868315690) (lf 1335429)) (node (lf 1335331) (lf 1008889885857742872) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 102258876825652) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040425) (lf 9150566962934502342742) (lf 6913040425) (lf 6913040425))) (node (node (lf 112709673787525) (lf 1143997877296545816) (lf 112709673787525) (lf 112709673787525)) (node (lf 96218878664867) (lf 1144000075715215388) (lf 96218878664867) (lf 96218878664867)) (node (lf 936861435992506508) (lf 1144034160575987764) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1144045712696983726) (lf 6493929528659879837704) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1728659) (lf 102263641669690) (lf 1728659) (lf 1728659)) (node (lf 91882494649641645491159056) (lf 102259413696552) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641372183) (lf 1026922976333267002) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114587327) (lf 5534689831825006821388) (lf 17114587327) (lf 17114587327))) (node (node (lf 12416393353) (lf 1026943869403299936) (lf 12416393353) (lf 12416393353)) (node (lf 483381) (lf 94562295382060) (lf 483381) (lf 483381)) (node (lf 1144037465621446814) (lf 1080983764853276736) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3195179) (lf 828752501456273430) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3211631) (lf 8781560002974881234992) (lf 4630618117)) (node (lf 55528357437477) (lf 9371900836136794882072) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 119852807749684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8120770601) (lf 9371972933313251541088) (lf 8120770601) (lf 8120770601))) (node (node (lf 253963) (lf 9060286504) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 1144000075715313692) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 1117021358502264884) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 8781370829800298774536) (lf 679987) (lf 679987))) (node (node (lf 7822122132367603810436) (lf 126450682822667) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824099) (lf 139646432968744) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 9150503897146556252218) (lf 122609976533143) (lf 122609976533143)) (node (lf 3252619) (lf 7305631306099873546252) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 702645107438092312) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 8264979109117012951084) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101206689) (lf 1144040757645852736) (lf 15101206689) (lf 15101206689)) (node (lf 3244351) (lf 7305649331493499338784) (lf 3244351) (lf 3244351)))) (node (node (node (lf 188423) (lf 3449251) (lf 999913478834339920) (lf 188423)) (node (lf 56628540153895) (lf 9371972893730832941080) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 131948912115764) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857656139946) (lf 9150666049822886068324) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 3288473613) (lf 100059182432267) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 837764092583575592) (lf 3288719399) (lf 3288719399)) (node (lf 131955422757008) (lf 954863182198341686) (lf 131955422757008) (lf 131955422757008)) (node (lf 8523800631) (lf 8191102041038283653128) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985504407) (lf 139647037456456) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 1026937269984591912) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354475966616) (lf 117653516124224) (lf 136354475966616) (lf 136354475966616)) (node (lf 3244301) (lf 7453376395475658784780) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 1026904284635398168) (lf 6375858207) (lf 6375858207)) (node (lf 4362592289) (lf 1035922479140896812) (lf 4362592289) (lf 4362592289)) (node (lf 15772442787) (lf 1144034160575987784) (lf 15772442787) (lf 15772442787)) (node (lf 3244363) (lf 7305793446681575456800) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548869) (lf 3490135) (lf 7674638259462424887334) (lf 548869)) (node (lf 87046201075363972919787536) (lf 9371783742546483036184) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734143692867) (lf 9150638997438796218412) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941351) (lf 9150548943038434689100) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 83572078723204) (lf 83565568262155) (lf 83572078723204) (lf 83572078723204)) (node (lf 3288670247) (lf 85766202359836) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 1026938369496236084) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090855) (lf 5903624711100845686792) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1543675923) (lf 100064618348598) (lf 1543675923) (lf 1543675923)) (node (lf 26941189365801) (lf 128649974415400) (lf 26941189365801) (lf 26941189365801)) (node (lf 46734814781461) (lf 8634103147273783115830) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 7674701293364533772296) (lf 2089087) (lf 2089087))) (node (node (lf 10805780631) (lf 1080981567373705302) (lf 10805780631) (lf 10805780631)) (node (lf 16644513974) (lf 1117018059967332392) (lf 16644513974) (lf 16644513974)) (node (lf 69825364418639) (lf 1117009263874179136) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 936849887495585812) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3514795) (lf 7674737340853250474026) (lf 1597575)) (node (lf 11208532131) (lf 1116976278525247512) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 981886979388424244) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8121016393) (lf 9371972927815693402198) (lf 8121016393) (lf 8121016393))) (node (node (lf 95118293049477) (lf 837755296490422283) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204227498147) (lf 9150422815860589019164) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 1080987063388209204) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 7674521149379438624776) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801155093) (lf 1026922976333217803) (lf 46732801155093) (lf 46732801155093)) (node (lf 131953275027628) (lf 1116994970222805032) (lf 131953275027628) (lf 131953275027628)) (node (lf 14967038163) (lf 1116994970222854202) (lf 14967038163) (lf 14967038163)) (node (lf 1148553160883421374) (lf 6272559594774731063308) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14698143901) (lf 1080987064931844192) (lf 14698143901) (lf 14698143901)) (node (lf 532525) (lf 963864884029063212) (lf 532525) (lf 532525)) (node (lf 193520556818512) (lf 1035951066443415616) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211569) (lf 855785094336987158) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 936853188446388286) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 8855401009271242670104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 128649974513716) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076801067) (lf 9371981940512506298464) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 647215) (lf 125353386082344) (lf 647215) (lf 647215)) (node (lf 3288702989) (lf 1144000075715379228) (lf 3288702989) (lf 3288702989)) (node (lf 62128917192781) (lf 1144050653250650164) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 7305649318299359805448) (lf 2023603) (lf 2023603))) (node (node (lf 954848893111279748) (lf 136347495432203) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 3557187605) (lf 119852807815208) (lf 3557187605) (lf 3557187605)) (node (lf 14430150809) (lf 9150548933142830039098) (lf 14430150809) (lf 14430150809)) (node (lf 3350935) (lf 828755799320117260) (lf 3350935) (lf 3350935))) (node (node (lf 1946329101) (lf 8264843990133075312664) (lf 1946329101) (lf 1946329101)) (node (lf 105015911309487) (lf 94562832351276) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 1144046255204073536) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 7674593220167616217120) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3219847) (lf 7453376426261984362564) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 774704900767809564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 1008918473160097844) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 9372026979807314968678) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 4295393291) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 1008900880973791272) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 1026920777310011446) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 7674611221371986198536) (lf 17114800375) (lf 17114800375))) (node (node (lf 118209782145171) (lf 1008918475777507404) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 1035945568885194792) (lf 135802102669463) (lf 135802102669463)) (node (lf 190221820584010) (lf 126450682888256) (lf 190221820584010) (lf 190221820584010)) (node (lf 3162383) (lf 8781559983183671934988) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 774702702281457688) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 8855355984270085161004) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 1144037459110920264) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391821) (lf 828753601907441700) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 891813892429758502) (lf 286731)) (node (lf 123705863938201) (lf 1026904284635594776) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042086981) (lf 100060390408244) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 8855473095452583051340) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 614411) (lf 83567715745803) (lf 614411) (lf 614411)) (node (lf 2751766537) (lf 963856087936040988) (lf 2751766537) (lf 2751766537)) (node (lf 12248998395249496195084) (lf 1117010363385823284) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773485287) (lf 7231790284410349322248) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10134659219) (lf 1008906381149601846) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 837769590141796392) (lf 35737416605737) (lf 35737416605737)) (node (lf 186922681532436) (lf 8855491097756464660534) (lf 186922681532436) (lf 186922681532436)) (node (lf 1720444884563640382) (lf 8191237149027105013768) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88520954912905) (lf 1008926172358901850) (lf 88520954912905) (lf 88520954912905)) (node (lf 16644513944) (lf 1144040757645852712) (lf 16644513944) (lf 16644513944)) (node (lf 105785658223678075989245982) (lf 1026938369496236096) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195173) (lf 7453376399873705295892) (lf 3195173) (lf 3195173)))) (node (node (node (lf 873787397950718084) (lf 3506533) (lf 882806693846089776) (lf 873787397950718084)) (node (lf 11476983971) (lf 8265060162915189489688) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 1053944574500094004) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584129097) (lf 8486511200076538052698) (lf 7584129097) (lf 7584129097))) (node (node (lf 774704907479523460) (lf 954848888546885643) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129205167022243) (lf 963856087936139292) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 1080989262411497524) (lf 5302214727) (lf 5302214727)) (node (lf 16175194289) (lf 6493974564656153624584) (lf 16175194289) (lf 16175194289))) (node (node (lf 86321931657363) (lf 4832362507) (lf 86321931657363) (lf 86321931657363)) (node (lf 131953275011216) (lf 117653516058664) (lf 131953275011216) (lf 131953275011216)) (node (lf 16577716439) (lf 1026922976333332538) (lf 16577716439) (lf 16577716439)) (node (lf 2040049) (lf 7231790286609372577804) (lf 2040049) (lf 2040049))) (node (node (lf 12550660243) (lf 1144037459110920203) (lf 12550660243) (lf 12550660243)) (node (lf 368669) (lf 1035922479140732972) (lf 368669) (lf 368669)) (node (lf 193520556703776) (lf 1144037459110920256) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326257) (lf 936849887629803542) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 909834889216999492) (lf 10000375941)) (node (lf 125355869642914) (lf 9371927857734559154200) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035945575395639430) (lf 112155286896692) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630363545428901930) (lf 9150666047623862812768) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433745) (lf 136348502523944) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 8412724189696705167388) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 7822257256844736544822) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 135255098540210) (lf 6272640657369000624136) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 47832447000599) (lf 117653516124167) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 131948912115752) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101239449) (lf 9150611983537613340730) (lf 15101239449) (lf 15101239449)) (node (lf 3178761) (lf 855785093665898508) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 9150287705672744402968) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551866527) (lf 981879282807078956) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504023779) (lf 1035944469373550664) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 7305703374689027883040) (lf 3162439) (lf 3162439)))) (node (node (node (lf 22541666164741) (lf 3408255) (lf 7674755369545411149892) (lf 22541666164741)) (node (lf 100617059360931) (lf 954848888546983964) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291233317385788735498) (lf 1117004865827602484) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574823) (lf 5460866824533992112136) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9731940489) (lf 116553870114827) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 1116987273641295912) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 1116992771199598646) (lf 5839151123) (lf 5839151123)) (node (lf 17114783975) (lf 7453277314084833198088) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026202252887867526) (lf 1144026463994478603) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 1026940568519524392) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070923) (lf 139646433034304) (lf 14967070923) (lf 14967070923)) (node (lf 3293455) (lf 7674521155976508391444) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 837753097467363352) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 8043744281021662281772) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 1144039658134208584) (lf 125909249589412) (lf 125909249589412)) (node (lf 3211601) (lf 828759099465662500) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548899) (lf 3244383) (lf 1071957877524906022) (lf 548899)) (node (lf 1008894837821505688) (lf 1116976278525181976) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 97926681115943860034904068) (lf 1053942375476805684) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870067985174806694) (lf 9371954912317672259668) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000833945388945089052676) (lf 1008889888475185176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 1035913683047710748) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 1035947767908483124) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788374758) (lf 8191020976244990836744) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1237139) (lf 1080963973643681803) (lf 1237139) (lf 1237139)) (node (lf 62126769446929) (lf 1008906378532012072) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295802005) (lf 954865381221597242) (lf 14295802005) (lf 14295802005)) (node (lf 17114783967) (lf 8191246156226359771144) (lf 17114783967) (lf 17114783967))) (node (node (lf 12416393365) (lf 1053962166686400523) (lf 12416393365) (lf 12416393365)) (node (lf 12819325099) (lf 1144046255204073512) (lf 12819325099) (lf 12819325099)) (node (lf 140202699579551) (lf 1008926169741606976) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260711) (lf 7674755343157132083220) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 999900284157935664) (lf 2483101701)) (node (lf 15235113123) (lf 9371864807339775852568) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 4832362548) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778593321) (lf 9372063002007264231514) (lf 6778593321) (lf 6778593321))) (node (node (lf 139275) (lf 9060122664) (lf 139275) (lf 139275)) (node (lf 1053944578930204834) (lf 1035913683047809052) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449731143) (lf 1080990361923141684) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 7305631303900850290696) (lf 974947) (lf 974947))) (node (node (lf 117108525703317) (lf 123154362794048) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187619) (lf 126450682822696) (lf 3557187619) (lf 3557187619)) (node (lf 16577650839) (lf 1116994970222919738) (lf 16577650839) (lf 16577650839)) (node (lf 3162371) (lf 8191020978444014092300) (lf 3162371) (lf 3162371))) (node (node (lf 102265185861778) (lf 1117019160485757030) (lf 102265185861778) (lf 102265185861778)) (node (lf 69823350956087) (lf 1144008871808237612) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321425) (lf 1144039658134208576) (lf 15101321425) (lf 15101321425)) (node (lf 3522869) (lf 7674737329858134196246) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 999907981276201030) (lf 13221666949)) (node (lf 125355869642884) (lf 9150593950447406153752) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436416071) (lf 123151745351732) (lf 5436416071) (lf 5436416071)) (node (lf 131407411962027) (lf 9150621013826612281444) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95668115996806) (lf 94562295316491) (lf 95668115996806) (lf 95668115996806)) (node (lf 95119165653132) (lf 9371954881531346681884) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709085556881) (lf 8486340043499488362550) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147479) (lf 7231871349203642138632) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546404981246148614) (lf 123151745351691) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091763) (lf 1008918473160097832) (lf 105015777091763) (lf 105015777091763)) (node (lf 123159665344664) (lf 9372026955618059157562) (lf 123159665344664) (lf 123159665344664)) (node (lf 3293449) (lf 936849886958714892) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 83567179005976) (lf 4228128799) (lf 4228128799)) (node (lf 1144019321196232862) (lf 1053936877918748716) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15772475619) (lf 1080981565829988424) (lf 15772475619) (lf 15772475619)) (node (lf 3293511) (lf 936849888300892192) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79790579942186610048679940) (lf 83571943604235) (lf 8781650092559614853200) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 1080949679992406044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768067) (lf 1026937269984591924) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076833839) (lf 6493884492663606050824) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715081) (lf 125351036878859) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 4832264232) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 9150503894947532996662) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 882806691161735176) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 1080980466318344203) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 1035951066443415592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 1117004865827602496) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 828752501322055700) (lf 3227925) (lf 3227925))) (node (node (lf 35736342732825) (lf 1026904284635496472) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 8855419034664868462636) (lf 13624729795) (lf 13624729795)) (node (lf 7449927719) (lf 1144040757645852744) (lf 7449927719) (lf 7449927719)) (node (lf 3342673) (lf 936849888569327652) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90117) (lf 3490133) (lf 828759099599880230) (lf 90117)) (node (lf 87045020344130017658339344) (lf 6863008534118911098904) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8338874188302428700867) (lf 8855473077860397006892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 1144046255204073544) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 684626317392527492) (lf 123154362793995) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 22542605918217) (lf 8412490002516081475612) (lf 22542605918217) (lf 22542605918217)) (node (lf 128657491845314) (lf 1144030862041055284) (lf 128657491845314) (lf 128657491845314)) (node (lf 110621361578709332567638062) (lf 7674476113383164837896) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14027202705) (lf 136347495333899) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 123151745187880) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 9150566945342316298294) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 1071957875511640072) (lf 2040055) (lf 2040055))) (node (node (lf 10268893333) (lf 1026938369496236043) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 1035953265466703912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 1035944469373550656) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293463) (lf 855785094202769428) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597573) (lf 3408225) (lf 7305703380186586021930) (lf 1597573)) (node (lf 2617548835) (lf 1026904284635660312) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 102259413696564) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121098343) (lf 8412724221582542372950) (lf 8121098343) (lf 8121098343))) (node (node (lf 95118293082253) (lf 774704900767711243) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 819740898383806492) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362968260748) (lf 1026943867054456884) (lf 114362968260748) (lf 114362968260748)) (node (lf 1974385) (lf 828744803935240200) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 918836583665713163) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 918836583665713192) (lf 132503030849709) (lf 132503030849709)) (node (lf 65426780905495) (lf 1035930175722225722) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388959) (lf 5903624713299868942348) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6789122479188201341064) (lf 1026943867054456843) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 483373) (lf 94562832252972) (lf 483373) (lf 483373)) (node (lf 1144036915530088606) (lf 1117012562409111616) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3244331) (lf 828753600967917590) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 8191291214212866113584) (lf 2483200005)) (node (lf 55528894308389) (lf 8043744270026546003992) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 123151745286196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160192310947151912) (lf 8634112177562782056544) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 385035) (lf 116557292929064) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 954848888547246108) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 1144042956669141044) (lf 62128917192783) (lf 62128917192783)) (node (lf 1666396739890462770) (lf 6125057697579801018376) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954848893111279762) (lf 128649974513675) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12550824083) (lf 112155286896680) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 9371864826031473524794) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 828752500785184780) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 702645108243398680) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251527134608856825886) (lf 8486340038001930223660) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843361) (lf 1117021358502264896) (lf 1843361) (lf 1843361)) (node (lf 3277119) (lf 6494001599448057430048) (lf 3277119) (lf 3277119)))) (node (node (node (lf 319495) (lf 3506553) (lf 1071971072872398928) (lf 319495)) (node (lf 30239724199971) (lf 8855473066865280729112) (lf 30239724199971) (lf 30239724199971)) (node (lf 4899512329) (lf 136347495497780) (lf 4899512329) (lf 4899512329)) (node (lf 130857655943338) (lf 9372026978707803340900) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5435957261) (lf 102263641554996) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 94562295316520) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898653840) (lf 963870381587300406) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986798679) (lf 828755799051681800) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171548823) (lf 139646433034251) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505339063) (lf 1035944469373550632) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 119852807815232) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 7674737324360576057356) (lf 3260685) (lf 3260685))) (node (node (lf 1319071) (lf 1035911484024356888) (lf 1319071) (lf 1319071)) (node (lf 35738356162593) (lf 1116987273641525292) (lf 35738356162593) (lf 35738356162593)) (node (lf 8634112179769926238370) (lf 1026943867054456904) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293515) (lf 7453376406470775062560) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155655) (lf 3359067) (lf 8191147093527231856678) (lf 155655)) (node (lf 88521357631641) (lf 83567716073496) (lf 88521357631641) (lf 88521357631641)) (node (lf 46734412161093) (lf 9372062976718496792620) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 8486511192379956658252) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83572548509830) (lf 819738704125280280) (lf 83572548509830) (lf 83572548509830)) (node (lf 2751782921) (lf 85766739230748) (lf 2751782921) (lf 2751782921)) (node (lf 42336231399437) (lf 1035945568885194804) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090799) (lf 6124985639985762959368) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422724115) (lf 100064618414134) (lf 3422724115) (lf 3422724115)) (node (lf 35737416622125) (lf 131948911951912) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922681647172) (lf 9371972910223507357750) (lf 186922681647172) (lf 186922681647172)) (node (lf 69826975096895) (lf 7305793433487435923464) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 101715094462601) (lf 1117010364392734806) (lf 101715094462601) (lf 101715094462601)) (node (lf 136351858475160) (lf 1144039658134208552) (lf 136351858475160) (lf 136351858475160)) (node (lf 105784551419033653416149022) (lf 1144030862041055296) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244321) (lf 999900282278887444) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3375461) (lf 8191264189316566958122) (lf 1335443)) (node (lf 11476967587) (lf 1143997876692123672) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 1008908577555300404) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121016361) (lf 8855491115348650704982) (lf 8121016361) (lf 8121016361))) (node (node (lf 112710479093893) (lf 85770967187484) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167038635) (lf 85766739329052) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 1117015860944044084) (lf 5436465223) (lf 5436465223)) (node (lf 7583965233) (lf 6051252706886319079432) (lf 7583965233) (lf 7583965233))) (node (node (lf 46732801187861) (lf 1053944574500093963) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 1144016568389681192) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134471) (lf 1144016568389730362) (lf 14430134471) (lf 14430134471)) (node (lf 2089209) (lf 6493920523659648335884) (lf 2089209) (lf 2089209))) (node (node (lf 12550643859) (lf 1080987063388209163) (lf 12550643859) (lf 12550643859)) (node (lf 532509) (lf 981879282806980652) (lf 532509) (lf 532509)) (node (lf 193520556818464) (lf 1053965465221333056) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244337) (lf 882806692101259286) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 999903583229689918) (lf 10000343173)) (node (lf 125905692565667) (lf 9371909843336049639448) (lf 125905692565667) (lf 125905692565667)) (node (lf 117661100425350) (lf 131948912050228) (lf 117661100425350) (lf 117661100425350)) (node (lf 61030076604459) (lf 8855491120846208843872) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 126452897726504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 8486457122796149047324) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 837769590544482358) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 7453223270889304653832) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 139647037456448) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 125351037042728) (lf 3557072917) (lf 3557072917)) (node (lf 15101255833) (lf 9150566947541339553850) (lf 15101255833) (lf 15101255833)) (node (lf 3449251) (lf 7453250294686092181516) (lf 3449251) (lf 3449251))) (node (node (lf 10805813397) (lf 8412417942723020161048) (lf 10805813397) (lf 10805813397)) (node (lf 105015911309471) (lf 918828887084367916) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 1144050653250650176) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 7305676353091263610912) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3416479) (lf 7674737355146901635140) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 85765396955164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 1026932871938015284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 9372063008604333998182) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288604689) (lf 9060286516) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 1026915279751708712) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1035927976698970166) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 828759097586614280) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782210711) (lf 1008918473160097803) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841255) (lf 1117010363385823272) (lf 105015642841255) (lf 105015642841255)) (node (lf 190221619183690) (lf 128649974579264) (lf 190221619183690) (lf 190221619183690)) (node (lf 3211535) (lf 8191291194421656813580) (lf 3211535) (lf 3211535))) (node (node (lf 1302679) (lf 774702703086764056) (lf 1302679) (lf 1302679)) (node (lf 4765294659) (lf 8043735273822407524396) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 1035953265466703944) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457357) (lf 7674593222366639472676) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 909828290939273254) (lf 548875)) (node (lf 123705863938193) (lf 1035911484024553496) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926090784102505085681668) (lf 981884780365135924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 9150666036628746534988) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 918817895927611416) (lf 1155085) (lf 1155085)) (node (lf 3288670217) (lf 981870486713958428) (lf 3288670217) (lf 3288670217)) (node (lf 1495239061920104460) (lf 1144031961552699444) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411994799) (lf 7305577260705321746440) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1220755) (lf 1008906378532012043) (lf 1220755) (lf 1220755)) (node (lf 62125695672361) (lf 100059853537320) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916741) (lf 9372062982216054931510) (lf 14295916741) (lf 14295916741)) (node (lf 1720444884563509310) (lf 8781532959386884407304) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805780629) (lf 1008926169741606923) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 1117021358502264872) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 1035945568885194816) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162407) (lf 7674737328758622568468) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3309929) (lf 891813893100847152) (lf 1089541)) (node (lf 12013854883) (lf 8412634115505134338072) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1080966172666970164) (lf 1630279) (lf 1630279)) (node (lf 7584129065) (lf 9150593986731289870426) (lf 7584129065) (lf 7584129065))) (node (node (lf 918820095555379332) (lf 1008892087498440732) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 837765199746654370) (lf 981870486714056732) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989323) (lf 1117018059967332404) (lf 6375989323) (lf 6375989323)) (node (lf 132507191877809) (lf 828750301493461000) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108257235091) (lf 112155286831115) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 119852807749672) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 1035930175722291258) (lf 14967038103) (lf 14967038103)) (node (lf 2040033) (lf 7305577262904345001996) (lf 2040033) (lf 2040033))) (node (node (lf 14698143891) (lf 1035953267681312868) (lf 14698143891) (lf 14698143891)) (node (lf 1564735) (lf 1053936877918650412) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 1035953265466703936) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 999900282413105174) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 936856486981271620) (lf 11074117765)) (node (lf 1026915284114751620) (lf 8412724187497681911832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 116553870278708) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 9372026976508780085344) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302663) (lf 139646432772107) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 8486511165991677591580) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298487312) (lf 8043618185729653817398) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023543) (lf 6494001586253917896712) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 117656804573256) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 136347495497768) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711852185) (lf 9371972912422530613306) (lf 16711852185) (lf 16711852185)) (node (lf 3211529) (lf 882806691430170636) (lf 3211529) (lf 3211529))) (node (node (lf 87971467526284) (lf 9371648634557661675544) (lf 87971467526284) (lf 87971467526284)) (node (lf 860289795624386718) (lf 1008900880973955116) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772459235) (lf 1080980466318344264) (lf 15772459235) (lf 15772459235)) (node (lf 3211591) (lf 855785095008075808) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852209157) (lf 3441023) (lf 8191291225207982391364) (lf 40133852209157)) (node (lf 127005875298467) (lf 1008892084880736284) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 1144026463994478644) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856897071) (lf 5534653800828964536328) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805715085) (lf 117653515960331) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 1144008871808172072) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 981884780365283382) (lf 14430150867) (lf 14430150867)) (node (lf 17114783959) (lf 7674638242969750470664) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026205551422750854) (lf 963886874261880843) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 1117012562409111592) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698569931) (lf 1008918473160097856) (lf 14698569931) (lf 14698569931)) (node (lf 3326223) (lf 6125039689778361270292) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 83567179104280) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 8412679162496524402732) (lf 13624713411) (lf 13624713411)) (node (lf 15369535652) (lf 1053968763756265544) (lf 15369535652) (lf 15369535652)) (node (lf 3244369) (lf 855785095276511268) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 7305793449980110340134) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 1143997876692058136) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289283) (lf 1080963973643681844) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584145509) (lf 9150666041026793046100) (lf 7584145509) (lf 7584145509))) (node (node (lf 81000834017446539126980612) (lf 1026904286984699928) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 1053928081825628188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 1053962166686400564) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796782) (lf 8781316786604770230280) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 1116992772206690358) (lf 12013723795) (lf 12013723795)) (node (lf 91880723694654925561987088) (lf 1035927976698888232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112082825364) (lf 963872580610555962) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114783935) (lf 8781541966586139164680) (lf 17114783935) (lf 17114783935))) (node (node (lf 101715631349897) (lf 1080983764853276683) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550824107) (lf 1144050653250650152) (lf 12550824107) (lf 12550824107)) (node (lf 1144037465621479638) (lf 1026940568519524416) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3309863) (lf 8191264177221939052564) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 1071957878195994672) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 8412670144302153367576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 112155286831156) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121098313) (lf 8486529217773582450784) (lf 8121098313) (lf 8121098313))) (node (node (lf 253969) (lf 100064618266664) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 1053928081825726492) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449862223) (lf 1117019159478976564) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 7453205256490795139080) (lf 974931) (lf 974931))) (node (node (lf 117108257235077) (lf 123151745286155) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550856883) (lf 128649974513704) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 1144016568389795898) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 8781316788803793485836) (lf 3187075) (lf 3187075))) (node (node (lf 119857371906194) (lf 1144040758250029158) (lf 119857371906194) (lf 119857371906194)) (node (lf 69823350956079) (lf 8633895976193365557292) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025113761) (lf 1053968763756265536) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359031) (lf 8191246163922941165590) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 1071965575314260038) (lf 13221798021)) (node (lf 1368103) (lf 9371954879332323426328) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 125351037042740) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 9371981942711529554020) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 94567060275244) (lf 1187857) (lf 1187857)) (node (lf 96768634421388) (lf 8855464061865049227292) (lf 96768634421388) (lf 96768634421388)) (node (lf 132505178579089) (lf 9150422830154240180278) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147447) (lf 7305658325498614562824) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279848181766) (lf 126452897726536) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 1026932871938015272) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867253227672) (lf 9372062984415078187066) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3326217) (lf 999900281742016524) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 83567715876888) (lf 6375612447) (lf 6375612447)) (node (lf 1144019320927797406) (lf 1080958476085624876) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504007363) (lf 1144031961552699464) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 999900283084193824) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760533807327459983364) (lf 85770966892555) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981061849222) (lf 1116978477548240924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119860459299010) (lf 1035944469373550644) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826438324303) (lf 828739306377019400) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879456905) (lf 126452897726516) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 112155286732840) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 9150539923744552026166) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 891813890416492552) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619768329) (lf 1117009263874179079) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 1053965465221333032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 1144026463994478656) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 828753600833699860) (lf 3162391) (lf 3162391))) (node (node (lf 53328528777241) (lf 1035911484024455192) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 8412724198492798189612) (lf 14161600707) (lf 14161600707)) (node (lf 6912794663) (lf 1080992560946430024) (lf 6912794663) (lf 6912794663)) (node (lf 3375445) (lf 999900283352629284) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 7305703377987562766374) (lf 155653)) (node (lf 87046200935750735069642768) (lf 819738699360550936) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 9150620983040286703660) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 1144050653250650184) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 684626317392527492) (lf 131950455947275) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2751782949) (lf 819740897712701468) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 981902372551442484) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332299202606) (lf 8190984947447971807240) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7674638256168252833928) (lf 139647037456436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 125351036878888) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 8855446061760190873654) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130745) (lf 7231979435594699227144) (lf 16712130745) (lf 16712130745))) (node (node (lf 88520954929289) (lf 1035945571099918422) (lf 88520954929289) (lf 88520954929289)) (node (lf 136901614297241) (lf 1053967664244621352) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364451407) (lf 1053958868151468096) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 882806691967041556) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3440993) (lf 891813892698193962) (lf 1204359)) (node (lf 2885984291) (lf 1035911484024619032) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 918836583665713204) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584145481) (lf 9150593984532266614870) (lf 7584145481) (lf 7584145481))) (node (node (lf 112710479126669) (lf 85770967089180) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 837755296893321244) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713499443340) (lf 1035951066443415604) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211025) (lf 7231799291609604079624) (lf 7584211025) (lf 7584211025))) (node (node (lf 29139004497941) (lf 954865381221548043) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833297) (lf 1026922976333217832) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856248672326) (lf 1053944574500143162) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310388927) (lf 6051198665889813790732) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10671595667) (lf 1035951068658057312) (lf 10671595667) (lf 10671595667)) (node (lf 483357) (lf 918828887084269612) (lf 483357) (lf 483357)) (node (lf 1843297) (lf 1144034160575987776) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 7305658333195195957270) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 891817192172601406) (lf 4630683653)) (node (lf 55528894341157) (lf 8265105198911463276568) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 125351036977204) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196226605658472488) (lf 8855473106447699329120) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 385055) (lf 117656804573224) (lf 385055) (lf 385055)) (node (lf 3020251149) (lf 1035913683047874588) (lf 3020251149) (lf 3020251149)) (node (lf 53331750395977) (lf 1117024657037197364) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 6493992579054663139336) (lf 2023651) (lf 2023651))) (node (node (lf 954846693886673028) (lf 131948912050187) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 837769598262853778) (lf 116553870278696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101255893) (lf 9150539925943575281722) (lf 15101255893) (lf 15101255893)) (node (lf 3293443) (lf 828753600296828940) (lf 3293443) (lf 3293443))) (node (node (lf 2214830101) (lf 702645109048705048) (lf 2214830101) (lf 2214830101)) (node (lf 96114251527134608588390430) (lf 8633913990591875072044) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101206689) (lf 1144042956669141056) (lf 15101206689) (lf 15101206689)) (node (lf 3309887) (lf 828753601639006240) (lf 3309887) (lf 3309887)))) (node (node (node (lf 581639) (lf 3539321) (lf 1071978769453793374) (lf 581639)) (node (lf 56628540137507) (lf 9150638986443679940632) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436416009) (lf 139646433034292) (lf 5436416009) (lf 5436416009)) (node (lf 129207784521898) (lf 9150639029324633423974) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 2214731785) (lf 102258474123275) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 94562832187432) (lf 7449485359) (lf 7449485359)) (node (lf 131956429430928) (lf 981884780365217846) (lf 131956429430928) (lf 131956429430928)) (node (lf 7986798647) (lf 7305676339897124077576) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782161559) (lf 963882479503720524) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 1117009263874179112) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 123151745351744) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 8781541968785162420236) (lf 3293453) (lf 3293453))) (node (node (lf 10805829783) (lf 1080947480969150488) (lf 10805829783) (lf 10805829783)) (node (lf 4362477601) (lf 1144008871808401452) (lf 4362477601) (lf 4362477601)) (node (lf 1876069) (lf 1035951066443415624) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 7674737335355692335136) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548871) (lf 3391835) (lf 855785095410728998) (lf 548871)) (node (lf 123705863954589) (lf 963853888912883736) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505183301) (lf 837769590141796404) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 9150593979034708475980) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 106507) (lf 83571943931928) (lf 106507) (lf 106507)) (node (lf 26940786647049) (lf 918820090991247388) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 1053959967663112244) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735783) (lf 6493920521460625080328) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5570207763) (lf 954863185621057590) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622121) (lf 136347495333928) (lf 35737416622121) (lf 35737416622121)) (node (lf 186922681647124) (lf 8855473083357955145782) (lf 186922681647124) (lf 186922681647124)) (node (lf 69826438225983) (lf 7453367386077380771848) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268893321) (lf 1144031962157006934) (lf 10268893321) (lf 10268893321)) (node (lf 136351858475160) (lf 1080990361923141672) (lf 136351858475160) (lf 136351858475160)) (node (lf 105785658228184424664121374) (lf 981902372551442496) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 1071957876316946452) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3424613) (lf 8781559999676346351658) (lf 1597587)) (node (lf 12013838499) (lf 7822338305145354944536) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 1026922976333217844) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912811049) (lf 9372062999808240975958) (lf 6912811049) (lf 6912811049))) (node (node (lf 112711552835717) (lf 85766202163211) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204361715875) (lf 918820090991345692) (lf 129204361715875) (lf 129204361715875)) (node (lf 6376005711) (lf 1144037459110920244) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792661942320) (lf 6125039683181291503624) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 83417800140907063963435012) (lf 1080966172666970123) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328720) (lf 4832362536) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134423) (lf 918836583665827898) (lf 14430134423) (lf 14430134423)) (node (lf 2089201) (lf 828743704692031500) (lf 2089201) (lf 2089201))) (node (node (lf 14698127507) (lf 1117015861950873696) (lf 14698127507) (lf 14698127507)) (node (lf 434221) (lf 1008900880973856812) (lf 434221) (lf 434221)) (node (lf 1585320401457250336) (lf 1080987063388209216) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260721) (lf 891813891356016662) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074084997) (lf 3441009) (lf 1071961177267748926) (lf 11074084997)) (node (lf 125905692565637) (lf 8265123213309972791320) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457193447558) (lf 136347495432244) (lf 126457193447558) (lf 126457193447558)) (node (lf 1630363545429098570) (lf 9150639026026098540640) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187975) (lf 131948911853575) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 8855392004271011168284) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 837769591081353270) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859763) (lf 7674584199774221926408) (lf 1859763) (lf 1859763))) (node (node (lf 30238650343447) (lf 112155286896651) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387137825643986964) (lf 126450682888232) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711868569) (lf 9150593969139103825978) (lf 16711868569) (lf 16711868569)) (node (lf 3514795) (lf 828759097855049740) (lf 3514795) (lf 3514795))) (node (node (lf 10805813389) (lf 8486204919017992585240) (lf 10805813389) (lf 10805813389)) (node (lf 140200551866551) (lf 954857684640202796) (lf 140200551866551) (lf 140200551866551)) (node (lf 7181492323) (lf 1026932871938015304) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 828759099197227040) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3359103) (lf 8191246189211708604484) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 85766202261532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 1053954470104891444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574827) (lf 9150666053121420951658) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5436088337) (lf 112155286732811) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 1035922479140667432) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1053942375476887606) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 7231916385199915925512) (lf 16712130775) (lf 16712130775))) (node (node (lf 6715326495144419672198) (lf 1053954470104891403) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 1144031961552699432) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 131948912115776) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 828744804740546580) (lf 3244303) (lf 3244303))) (node (node (lf 1564831) (lf 8412490000317058220056) (lf 1564831) (lf 1564831)) (node (lf 5033730115) (lf 9150539918246993887276) (lf 5033730115) (lf 5033730115)) (node (lf 15369781444) (lf 1080989262411497544) (lf 15369781444) (lf 15369781444)) (node (lf 3490125) (lf 8191102056431446442020) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3162463) (lf 936849888703545382) (lf 286739)) (node (lf 725166411895472272) (lf 1053925882802470936) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 97926681079912863791333380) (lf 1008906378532012084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108012517094375590) (lf 9372026965513663807564) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42334217805837) (lf 963853892201398296) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 1008892084880834588) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 1008926169741606964) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773485231) (lf 7453151213295266594824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013707411) (lf 1026920777309929483) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 100060390408232) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916693) (lf 102259413745722) (lf 14295916693) (lf 14295916693)) (node (lf 1720444884026638398) (lf 7453376393276635529224) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101715094446217) (lf 1026940570868416602) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276715) (lf 1144042956669141032) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699612375) (lf 1080981565829988416) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211559) (lf 8191246162823429537812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3359083) (lf 909828291610361904) (lf 872488965)) (node (lf 15235080355) (lf 8855355973274968883224) (lf 15235080355) (lf 15235080355)) (node (lf 43435608825923) (lf 1116994970222805044) (lf 43435608825923) (lf 43435608825923)) (node (lf 8121000009) (lf 9371954915616207143002) (lf 8121000009) (lf 8121000009))) (node (node (lf 918828891648401540) (lf 1026906483658555403) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053937981860438178) (lf 1008892084880932892) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449731147) (lf 1144039658134208564) (lf 7449731147) (lf 7449731147)) (node (lf 16174948529) (lf 7010483398720960593928) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108525670547) (lf 117656804573248) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 123151745286184) (lf 3691421747) (lf 3691421747)) (node (lf 16577650887) (lf 1053944574500208698) (lf 16577650887) (lf 16577650887)) (node (lf 1974497) (lf 7453151215494289850380) (lf 1974497) (lf 1974497))) (node (node (lf 14698373279) (lf 1080989262411497483) (lf 14698373279) (lf 14698373279)) (node (lf 35738356244535) (lf 1080958476085526572) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843423) (lf 1080989262411497536) (lf 1843423) (lf 1843423)) (node (lf 3391797) (lf 1071957876451164182) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 1071964475802632260) (lf 13221601413)) (node (lf 125355399856260) (lf 8486511163792654336024) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528773) (lf 117653516124212) (lf 4899528773) (lf 4899528773)) (node (lf 13355938164155175485482) (lf 9372063005305799114848) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433735) (lf 94561490010123) (lf 1433735) (lf 1433735)) (node (lf 96768634470564) (lf 8855446047466539712540) (lf 96768634470564) (lf 96768634470564)) (node (lf 101553901350691461298454544) (lf 8264979114614571089974) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523817079) (lf 828753600028393480) (lf 8523817079) (lf 8523817079))) (node (node (lf 84022336846697872777953286) (lf 119855827861576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 139646433034280) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950489) (lf 9150620990736868098106) (lf 16711950489) (lf 16711950489)) (node (lf 3227913) (lf 891813890684928012) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 774702701744554008) (lf 1302559) (lf 1302559)) (node (lf 1144019321196298414) (lf 1026915279751872556) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15369789635) (lf 981902372551442504) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 882806692772347936) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926016521) (lf 3473791) (lf 8191291226307494019142) (lf 40134926016521)) (node (lf 127005875364007) (lf 1026906483658653724) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243971) (lf 981901273039798324) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574767) (lf 5903588682303826657288) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879456909) (lf 119852807651339) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 102258474123304) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 8265060179407863906358) (lf 14698586323) (lf 14698586323)) (node (lf 17114783927) (lf 8191147077034557440008) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 1026937269984591883) (lf 1253401) (lf 1253401)) (node (lf 135802505322647) (lf 1144034160575987752) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244874) (lf 1026932871938015296) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178773) (lf 828750302298767380) (lf 3178773) (lf 3178773))) (node (node (lf 14966841503) (lf 83567715975192) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 8265123224305089069100) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1080990361923141704) (lf 1892455) (lf 1892455)) (node (lf 3260753) (lf 882806693040783396) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7674737338654227218470) (lf 1106053)) (node (lf 1008894837821472912) (lf 918817891968155672) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840311491) (lf 1116992771199516724) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121016421) (lf 9372062998708729348180) (lf 8121016421) (lf 8121016421))) (node (node (lf 81000834017453136398098442) (lf 1080947482513244184) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884478223274941366282) (lf 1080949679992504348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 1080983764853276724) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374702) (lf 5903633718300100444168) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161207443) (lf 1144014369970962486) (lf 14161207443) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 1144014369366392872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 981886979388473402) (lf 1761367) (lf 1761367)) (node (lf 17114718431) (lf 7674755336560062316552) (lf 17114718431) (lf 17114718431))) (node (node (lf 10805780617) (lf 1117012563415990362) (lf 10805780617) (lf 10805780617)) (node (lf 104466155454634) (lf 819749693805723692) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008928926708973726) (lf 1035947767908483136) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326247) (lf 828750302432985110) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3506539) (lf 7305766433879904206896) (lf 1409392645)) (node (lf 1351717) (lf 8486457120597125791768) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 116553870213172) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121098281) (lf 8855464099248444571744) (lf 8121098281) (lf 8121098281))) (node (node (lf 385041) (lf 100059182333963) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 1080949679992602652) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1144040757645852724) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7674566185375712411656) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 125351036977163) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 131948912050216) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 7896125300132025040954) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 7305586270103599759372) (lf 3195139) (lf 3195139))) (node (node (lf 119859250970780) (lf 1080992560946429963) (lf 119859250970780) (lf 119859250970780)) (node (lf 69823350956063) (lf 837764092986343468) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321377) (lf 1080990361923141696) (lf 15101321377) (lf 15101321377)) (node (lf 3424567) (lf 6125057710773940551712) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3408249) (lf 936859785516154954) (lf 1105927)) (node (lf 30239321546787) (lf 8486529178191163850776) (lf 30239321546787) (lf 30239321546787)) (node (lf 4899528713) (lf 126450682888244) (lf 4899528713) (lf 4899528713)) (node (lf 129207851638955) (lf 9150639028225121796196) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1140957193) (lf 954857684640038923) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 9371972895929856196636) (lf 1433647) (lf 1433647)) (node (lf 131956429430988) (lf 100060390490166) (lf 131956429430988) (lf 131956429430988)) (node (lf 8523800679) (lf 7453232278088559411208) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279781031942) (lf 128649974579211) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 1080976068271767592) (lf 101717107957911) (lf 101717107957911)) (node (lf 136353804877976) (lf 112155286896704) (lf 136353804877976) (lf 136353804877976)) (node (lf 3178765) (lf 7453340366678639755276) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 954846689523728408) (lf 4228112407) (lf 4228112407)) (node (lf 9371806279240076607646) (lf 1116987273641459756) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15504007331) (lf 1008926169741606984) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 1071957877122252832) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79791760605864921497911300) (lf 9060024331) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981531652230) (lf 1144000075715117084) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128656552321218) (lf 1053958868151468084) (lf 128656552321218) (lf 128656552321218)) (node (lf 69826438291503) (lf 7231754255613330292744) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14026940553) (lf 126450682724363) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 116553870114856) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 9150548930943806783542) (lf 14430134467) (lf 14430134467)) (node (lf 9372063017957162926262) (lf 909828288926007304) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 18143619751945) (lf 1144030862041055243) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 1080987063388209192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001999) (lf 981901273039798336) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211543) (lf 7305658332095684329492) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293661) (lf 1080947480969248792) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 8855446056262632734764) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365639) (lf 1117021358502264904) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391829) (lf 1071957877390688292) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 7453277330577507614758) (lf 286725)) (node (lf 87046201075363972919820304) (lf 9371765728147973521432) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 42336097181763) (lf 9371981911925203976236) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805726941383) (lf 8855401037858544992332) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 79174032212100) (lf 83571943735320) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786663433) (lf 837755296490618908) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 1008923970718318644) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361574202983892762670) (lf 5534689829625983565832) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1204243) (lf 139646432870411) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 126450682724392) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9371954895824997842998) (lf 1744981) (lf 1744981)) (node (lf 2039993) (lf 7305766411889671651336) (lf 2039993) (lf 2039993))) (node (node (lf 101715631349911) (lf 1053959967663112203) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416630936) (lf 1080989262411497512) (lf 12416630936) (lf 12416630936)) (node (lf 69825364451359) (lf 1080980466318344256) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178785) (lf 891813891221798932) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335431) (lf 3490145) (lf 999900283755282474) (lf 1335431)) (node (lf 2886000675) (lf 1080947480969412632) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 954865381221548084) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584145449) (lf 8855464093750886432854) (lf 7584145449) (lf 7584145449))) (node (node (lf 112711552868493) (lf 85765396856843) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 8855274910680699322396) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362968211596) (lf 1053965465221333044) (lf 114362968211596) (lf 114362968211596)) (node (lf 7584210993) (lf 7305586267904576503816) (lf 7584210993) (lf 7584210993))) (node (node (lf 46731190542357) (lf 981886979388424203) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318457409680) (lf 1053944574500093992) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104422856248672278) (lf 1080966172667019322) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140203773386943) (lf 6124985642184786214924) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12550660253) (lf 1053965465221333003) (lf 12550660253) (lf 12550660253)) (node (lf 532533) (lf 954857684640104492) (lf 532533) (lf 532533)) (node (lf 53332689952801) (lf 1026943867054456896) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 828759098526138390) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 909831590682116158) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 8412679151501408124952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 126450682822708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 9150621011627589025888) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 123154362794024) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 1116978477548503068) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 1144046255204073524) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 828752500516749320) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 136348502523968) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557187621) (lf 117653516124200) (lf 3557187621) (lf 3557187621)) (node (lf 16711868629) (lf 8855401027962940342330) (lf 16711868629) (lf 16711868629)) (node (lf 3318163) (lf 7305658327697637818380) (lf 3318163) (lf 3318163))) (node (node (lf 2214830093) (lf 702645109585575960) (lf 2214830093) (lf 2214830093)) (node (lf 96114251522628260181950494) (lf 9150422824656682041388) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859683) (lf 1117024657037197376) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7305658338692754096160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 3187075) (lf 7674737351848366751806) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 9372026936926361485336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 954875276826345524) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 9150666050922397696102) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473609) (lf 9060220980) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 963864884028997672) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1008906378532094006) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 7453250292487068925960) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 981896874993221643) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 1026938369496236072) (lf 135802102669479) (lf 135802102669479)) (node (lf 190221820584018) (lf 125351037042752) (lf 190221820584018) (lf 190221820584018)) (node (lf 3326221) (lf 8191264172823892541452) (lf 3326221) (lf 3326221))) (node (node (lf 12819112095) (lf 1116976278524985368) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 8265060173910305767468) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778560549) (lf 1117015860944044104) (lf 6778560549) (lf 6778560549)) (node (lf 3375437) (lf 6494001601647080685604) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 882806693175001126) (lf 155659)) (node (lf 88521223381137) (lf 1008889885857677336) (lf 88521223381137) (lf 88521223381137)) (node (lf 55531042054213) (lf 100059853537332) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846534) (lf 9371954907919625748556) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 352267) (lf 83571943997464) (lf 352267) (lf 352267)) (node (lf 3288670245) (lf 954848888547082268) (lf 3288670245) (lf 3288670245)) (node (lf 1495239061920104516) (lf 1080981565829988404) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192058031) (lf 828743704423596040) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5570224147) (lf 963870384875814966) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446959) (lf 139646432870440) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531270608053633044) (lf 9371981917422762115126) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640414) (lf 7674728314962298044424) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12416393367) (lf 1144031961552699403) (lf 12416393367) (lf 12416393367)) (node (lf 136351858475160) (lf 1117019159478976552) (lf 136351858475160) (lf 136351858475160)) (node (lf 105785658228184424395685918) (lf 1008923970718318656) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326241) (lf 7305793440084505690132) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597603) (lf 3457381) (lf 855785096081817648) (lf 1597603)) (node (lf 15235063971) (lf 7896125281440327368728) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 1035930175722176564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121098341) (lf 8412724223781565628506) (lf 8121098341) (lf 8121098341))) (node (node (lf 112711552966797) (lf 918820090991050763) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 954848888547180572) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 1053967664244621364) (lf 7449747535) (lf 7449747535)) (node (lf 16175194321) (lf 6272613635771236352008) (lf 16175194321) (lf 16175194321))) (node (node (lf 83418980732527781374738436) (lf 9060286528) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131953275027600) (lf 116553870213160) (lf 131953275027600) (lf 131953275027600)) (node (lf 14967038151) (lf 963872580610621498) (lf 14967038151) (lf 14967038151)) (node (lf 2089185) (lf 7010429357724455305228) (lf 2089185) (lf 2089185))) (node (node (lf 14698373277) (lf 1144037459715145824) (lf 14698373277) (lf 14698373277)) (node (lf 434205) (lf 1026915279751774252) (lf 434205) (lf 434205)) (node (lf 1585320401457250336) (lf 1117015860944044096) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309873) (lf 909828289865531414) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 891820490707484740) (lf 13221568645)) (node (lf 94569074278532) (lf 9150566928849641881624) (lf 94569074278532) (lf 94569074278532)) (node (lf 126458200121478) (lf 139646432968756) (lf 126458200121478) (lf 126458200121478)) (node (lf 1630363545429098538) (lf 9371999954911015813216) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302673) (lf 131948911853579) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 9371900838335818137628) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 7527109351664846848054) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 8191093033839028895752) (lf 1728691) (lf 1728691))) (node (node (lf 47830836387863) (lf 116557292929096) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 128649974579240) (lf 1499191) (lf 1499191)) (node (lf 16711950549) (lf 9371954898024021098554) (lf 16711950549) (lf 16711950549)) (node (lf 3383707) (lf 7305703363693911605260) (lf 3383707) (lf 3383707))) (node (node (lf 10537312397) (lf 8855139800492854706200) (lf 10537312397) (lf 10537312397)) (node (lf 140200551866543) (lf 963864884029161516) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181459491) (lf 1117004865827602504) (lf 7181459491) (lf 7181459491)) (node (lf 3227973) (lf 7231916398394055458848) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3383707) (lf 8781541999571487998020) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 85766739132444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 1080976068271767604) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929839) (lf 9372063010803357253738) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436219409) (lf 116557292929076) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 1080958476085461032) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 1080963973643763766) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 7305703361494888349704) (lf 16712130743) (lf 16712130743))) (node (node (lf 7895918115861830975622) (lf 1080976068271767563) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 1008926169741606952) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967070931) (lf 136347495497792) (lf 14967070931) (lf 14967070931)) (node (lf 3260687) (lf 7305586274501646270484) (lf 3260687) (lf 3260687))) (node (node (lf 1826975) (lf 8855211858086892765208) (lf 1826975) (lf 1826975)) (node (lf 5033746499) (lf 9371900847131911159852) (lf 5033746499) (lf 5033746499)) (node (lf 15369781412) (lf 1117018059967332424) (lf 15369781412) (lf 15369781412)) (node (lf 3178833) (lf 828755800930730020) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3211615) (lf 999900283486847014) (lf 548883)) (node (lf 8264866511433774596240) (lf 1080947480969347096) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 97926681115941660810297348) (lf 1026920777309929524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720617126) (lf 9372062994310682837068) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 80999653353768227677749252) (lf 981868290710913048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58826892337187) (lf 1026906483658752028) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724082885) (lf 1026940568519524404) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 7674512142180183867400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161191059) (lf 1035927978913873974) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446953) (lf 981884780365135912) (lf 62126769446953) (lf 62126769446953)) (node (lf 117112149942421) (lf 918836583665762362) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783983) (lf 7674737322161552801800) (lf 17114783983) (lf 17114783983))) (node (node (lf 10268876937) (lf 1026940568519524363) (lf 10268876937) (lf 10268876937)) (node (lf 12819325107) (lf 1117024657037197352) (lf 12819325107) (lf 12819325107)) (node (lf 122610245099679) (lf 1117010363385823296) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227943) (lf 8781541973183208931348) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 936849889374634032) (lf 1409359877)) (node (lf 12013887651) (lf 9150503878454858579992) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 1144016568389681204) (lf 47833655337027) (lf 47833655337027)) (node (lf 8120999977) (lf 9371972930014716657754) (lf 8120999977) (lf 8120999977))) (node (node (lf 918828892453707908) (lf 1035913685262712860) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1053944579064430763) (lf 1026906483658850332) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6375989319) (lf 1053968763756265524) (lf 6375989319) (lf 6375989319)) (node (lf 132507124760752) (lf 7231844327605877866504) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 86321931657349) (lf 119852807749643) (lf 86321931657349) (lf 86321931657349)) (node (lf 3959857203) (lf 125351036977192) (lf 3959857203) (lf 3959857203)) (node (lf 14430036119) (lf 1080966172667084858) (lf 14430036119) (lf 14430036119)) (node (lf 139654621692128) (lf 7674512144379207122956) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 14698373267) (lf 1144039658134208523) (lf 14698373267) (lf 14698373267)) (node (lf 69823350956091) (lf 1116987273641361452) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321377) (lf 1117018059967332416) (lf 15101321377) (lf 15101321377)) (node (lf 3424565) (lf 7305793441184017317910) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3506547) (lf 936857586492899398) (lf 11074183301)) (node (lf 1026915284114751620) (lf 8855446045267516456984) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 119852807815220) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 8855473108646722584676) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433759) (lf 837764092583575563) (lf 1433759) (lf 1433759)) (node (lf 96768634470540) (lf 9150593952646429409308) (lf 96768634470540) (lf 96768634470540)) (node (lf 132506252353741) (lf 8412553067204515938358) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147495) (lf 7010510420318724866056) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517438318590189256710) (lf 123154362794056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 954875276826345512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354475983060) (lf 9371981919621785370682) (lf 136354475983060) (lf 136354475983060)) (node (lf 3260681) (lf 909828289194442764) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 83566373699608) (lf 2214846487) (lf 2214846487)) (node (lf 1144019321196298398) (lf 1035922479140831276) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15369789603) (lf 1008923970718318664) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 891813892027105312) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 8191291228506517274698) (lf 40134926082057)) (node (lf 819750800901554310) (lf 1035913683047612444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 1008922871206674484) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324327) (lf 6124949611188743929864) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14026940557) (lf 123154362794036) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 4295393320) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 8855355989767643299894) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 855785093397463048) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768341) (lf 1035944471588290644) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 1026943867054456872) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1080976068271767616) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 7305631310497920057364) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 963853888912785432) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 8412697176895033917484) (lf 15235326147) (lf 15235326147)) (node (lf 7449927751) (lf 1117019159478976584) (lf 7449927751) (lf 7449927751)) (node (lf 3293521) (lf 891813892295540772) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 8781559997477323096102) (lf 1204357)) (node (lf 1008894837687255184) (lf 954846689523990552) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125908377182403) (lf 1144014369366392884) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040457) (lf 8412697199984778100822) (lf 6913040457) (lf 6913040457))) (node (node (lf 81000834017453136196747268) (lf 1116976279532273688) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90068884532267569981440010) (lf 1116978477548339228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260804) (lf 1117012562409111604) (lf 114362968260804) (lf 114362968260804)) (node (lf 1144046262788341934) (lf 6124994647185017716744) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1466515) (lf 102258876825611) (lf 1466515) (lf 1466515)) (node (lf 91882494649641645491191824) (lf 102258876825640) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 47834326425623) (lf 1008908577555349562) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114718399) (lf 8191291192222633558024) (lf 17114718399) (lf 17114718399))) (node (node (lf 12416458905) (lf 1144034160575987723) (lf 12416458905) (lf 12416458905)) (node (lf 532539) (lf 837764092583641132) (lf 532539) (lf 532539)) (node (lf 1144037465621479582) (lf 1053962166686400576) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162411) (lf 7305631311597431685142) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 7674737344151785357360) (lf 2483134469)) (node (lf 29140078370853) (lf 8855392002071987912728) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 117653516058676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7583899689) (lf 9150612004428334268512) (lf 7583899689) (lf 7583899689))) (node (node (lf 647185) (lf 9060220968) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 1116978477548437532) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 1080992560946430004) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 8191075019440519381000) (lf 811059) (lf 811059))) (node (node (lf 702645114753925252) (lf 126452897726528) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12282388627) (lf 136347495432232) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 8855355991966666555450) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227907) (lf 828750301761896460) (lf 3227907) (lf 3227907))) (node (node (lf 119859250970770) (lf 1144046255204073483) (lf 119859250970770) (lf 119859250970770)) (node (lf 69823216705591) (lf 837764093523214380) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843409) (lf 1117019159478976576) (lf 1843409) (lf 1843409)) (node (lf 3162431) (lf 828752502127362080) (lf 3162431) (lf 3162431)))) (node (node (node (lf 73735) (lf 3424633) (lf 999910180299456586) (lf 73735)) (node (lf 56627600613411) (lf 8855464059666025971736) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436416069) (lf 128649974579252) (lf 5436416069) (lf 5436416069)) (node (lf 130857656139978) (lf 9371999957110039068772) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 2214731789) (lf 981879282806915083) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 94561490010152) (lf 3288719403) (lf 3288719403)) (node (lf 123159329734800) (lf 918834384642506806) (lf 123159329734800) (lf 123159329734800)) (node (lf 8523800663) (lf 7674593206973476683784) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 136348502523976) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 1117004865827602472) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354475983000) (lf 116553870278720) (lf 136354475983000) (lf 136354475983000)) (node (lf 3195149) (lf 7305793435686459179020) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 1008889885857480728) (lf 6375596055) (lf 6375596055)) (node (lf 4362592305) (lf 1144008871808335916) (lf 4362592305) (lf 4362592305)) (node (lf 15772442819) (lf 1035947767908483144) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 7305766425083811184672) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760605869319544422404) (lf 112159246352395) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322024707295297670) (lf 774704901304713244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128657491853515) (lf 1080980466318344244) (lf 128657491853515) (lf 128657491853515)) (node (lf 110621361578709332567834670) (lf 7305541231908302716936) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11879587985) (lf 131948911951883) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 117653515960360) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 9371909859828724056118) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 936849886690279432) (lf 2039929) (lf 2039929))) (node (node (lf 84122774184073) (lf 1008923973335646294) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 1117015860944044072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 1008922871206674496) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 828759098391920660) (lf 3227927) (lf 3227927))) (node (node (lf 35736342700049) (lf 1116976278525083672) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161633475) (lf 8855464070661142249516) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 1144042956669141064) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 7674737337554715590692) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p42655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5dc0aa51ed83de1dfa8d9c1c5040942560f280d88f27013c84a476f85fe1a82042c0670109032e3b780ca833701340cd40858a9602123bfc10301b105fe3c9809a810705fc041476d80be032c02f876d10b21dfc8d98154a3d7116c8f4c6a909a1479e1f18202a3cb023c8b351e38fa21d423a4c05f01221d248e051e187de46d28a6d14d019544961739124a3bf040c8ed51dd8fa61f7e43487dea3b70bcc06c476980be032c3b488670ea201f400391aca3b30c9406c45918e1a16428a7c0cb229e055a3eac0cb0ed21db443388590ea21f5403d8009087d475e07a91d580d60bd406c51d388c2133a8e8c5a509a9473e1f18aaaa39b14748b351cb86a644ca8e4c35322cd471e01a809aa38b1d543d1474181ce12c43a051c18952017c1f791c0a387017c8e0c45b088146fe07384b70bf61d028ddd1bb019546f63f784d0a3771db43aa807c8ee71dcc06551b98e1a0f1a8dbc05f02f6055a8dac64b08e146ce1a78276a14f169c85351b18eaa1fca3a0c29308ba017c3a0518382f6460a8d7c769019546b612c826890a721ac42986c296230edc58851ab80be0a0c01c8078a3531d543d551a782f6039414382e12265469602f803b08c601ea8d1c3e3064146862d384d4a33f033c06b870d0d0a4676351832ea267017c8ab881d0f36099c00a80072265455e02f87590f06455a8a6d14d04d91f0e42187c2a3370af419351398036032c89c873c8f4b20743d2519980d207cc299816e8f9f21643e7519784aa465611582d68fb71f1c3ed47938f26032a8c9c053059e4646115824e8ed71dac06550a7819613548538768a31f45ac10151438452450a8c6c05f01ba025c03d918b8eaa1d828c4c4ed0af2159a8c3c5791c8144660359118a30b13ac285429b811e0a6a8c1c05f01ca075c101815522a21e2a8c0c7f90f8e1d9a8bfc7a5103a1d928bec0f505a20c9a8b0c0f505a245823a3c7470ff11d1640e8744a2f70bd413b510f89d6443a3a6c74d1005446617a9118a2f321c4406c86b101945de2d590d90e01217e430885e8ee31dc406550c7901220a443b47fd90d61ff23cfc79f218e0c6a8bac6df0afe1c4a1eec1ed07b921b6437886d220d061607c8185010545ce114824ea2e301a40f8836102d945be433879ea2db0134044479790b21e5a8b5c78b0eab21643aa516580c60a1c8b2516982f6080a8b3c0610196453c0ae47a98202170410e47a18f421ea418e4191809606428b2c03700f11d7e434875ea2c7448418e516180a602c28adc8690f4145368a68796a293018c8ad47938ed2219c3ae47498fb61d1e06587490ee51cee3c9879b0e761d1c3a887d92291457e3b680ca8e83032c3b4876d0e761d043a887d52293452403e515d90b21f528adc22704d145661f78521088d455e03c800502a9455602690ae8f5321a43d45153a29e032a8a5d14b0195454642c877ea29f1dfc8a6c8590ed9452e3b790c302a91ebe3a387aea2930024220477b90ce1dea8a3c17501054516030803901ca05ec88fc0790196447c3a85143860201ac1af8276a25f44bc3c9514186020dfa89fc8670f2544f60338082a27708ac15d47d190ce1f4289cc8690ed544de3c38204a26b033c19347818f02210c3cc513382aa01e4898c77b225f219c3a8512d8f121dde4348776a2571d1c3cd5129a19a150a893c871106f21ac41b42598f36032c3a3877084a309440108258a24b089c1335123823206fa890c0cb0f4e447e4338768a23b033c06883dca23701ac1809119845209da88bc06b060208a413c51158046444e017824e87af013c84d43d587ae035c1ea5111846608d4368510f8a1a443640187010e9b1d34431474f8e9e21b2885c16506fd442605284a6a20f1b5438947b590d61ed23a7c74f10b61c02882c6e308761492881c1f50b41440636a8700a1ff430401850fd8ffe143287dc05304a543e637087128f7721bc3dd50f78b521ff44358822a1eb2f54879c3a7175d43c6436886f0f6543be275850c90ab215436147ff90c21ffa405c7fb0f7b21bc405474b901621bc42d43558e961ef41aa50ed8d86203c4308854a1d71494874c7fb100b21bc40247b790c21eda873c23905fe0ad2872c6e702a2149a871c2fd0565438617d82b4a1bf108424f50dd90da21bc42450db8b52436642f88611049435e274850aa1ab007c016842aa1a7019c07d80828113019c04450d1822a04fa867c3f908f543361fc8482a1970c74864c793218f219c3d347bf90ce1efa225c06d089a1bdc225419180ce03e40c88084a18b1f5c861c8430f014306116822f0da142fe036844aa17b061410a50bb83d2167285cc4a909a516b62bd85aca16f03e40f28185042d066e07c80670336020a85ac0f900ce067404250b38326158240ac8671029087e06680d30435086610f80cf043142c62dd84e4810f019c07d8086a15f019c043432d81fe0cb2856c0ff065d42ae26790a98fa2429e43387eea14b0be434f50a389ca4286067859ea13f07a410a509387e6424a84ec06d07e2113284dc06701fa021a84cc1e90b76167a84bc0670899425603380fd0109424e24b847aa12308c4159508f88d215aa846c60b20f9422e388908990b6421e437886ca10b1b643805083824206ea840c6db0e0141fe27b84f9006141f611882fb04fd41ee2bc84ed0ac9383626384cb1c19) (q (ReplayFast.packedGroup 6 0x101497cc1d3094e07dc25e85b0a5ef13d42ba51d986464762106c213041a03624a0c2ab0cc123f64a083a711f94bd62e985eea5e70aac1ce52f18fd62042977c22b05694bb6048808d09254bae048808f25c14ba642f88388927132424952e7a3124b9640792e390be1c02970c5cb0ca54b7e275856a87bb0bf41cc83dca5bb1bcc39452db80c61f648ae912b22be004413452d9812212d441452d781e6036296ac01f049d4b4e1f890bea497080c9258096a5a30154059525d82024972967c3ef08ba4b3622092cba3c601f2953c1e30a764a9c2b782130b394b260f492c782020362962c0610a422184862815ca58700f403080df257e215c960c77b0eb94afe0e18096a57b0b8c1f183c0a57700ec073829308c601f295cc5d90cbd4ade17183e30ee21f141e052b581c2122c020809aa5670384245804102fd4ac601d845708824abe8f1807aa55b012405952ab89f615d2954c1eb023206e2953c56f21054a962ec869ca5471a942fb8680a543025c9258204a53f03ec94ec04f215d4a6e2968574a5331b4486080310baa095a94bc1dd06a605522c9c4fb0b2615d294ac0e30082123404d5293837206f409085748f430afc11287a08e8b1d14134528383a24a0a1aec53702e20d7485f52918a3a163a8fdc5e123f54a3e0168115022e1144946c6010c0e1b421b4c6b3065d0d761ae836925170ff41fd86d0a5131f6c21f5287a2b60a7a897d12f04d14a161a98109224a1e040aa4faf9f5e411a941c5c504314a068e1842aa4ff171435a8331015e138a93ec83f101e159293dc2f922f949e62758564848f0ebc123513581ae44d293bc223235649d68978266a4e70eb40965271895a20a2937c3f124db14dc85f526b80d207c406c5269806a1184246807b24cf462c04c52658d6a0cba89bc77b226d498e2e985eca12b01a484a52618e6a0cba92fc2eb22bd49762dd821aa4b70bdc0fa877ea4b307d48fe52578d3e1a742ec8664a4ab0fac21f525380b610aa928c1f100d247f2927c16f005a42fa926c2050132492e3af8788a493470c217524784d20064220524586ea0db436852438ba61992920c7790ec148fe2ec8614a47b1ddc097516ba2d6081291dc727244148e62468098a46f00bc12a523583320e42919d0c104a948c60ab90c3003548be29790bea45b0fc4215522b805e10b2914c8290ee61d443ed807d244f002421f50cb85c217e435390cb04d14896290815ca44720a489b51bd905246f2910c3050d3d487e40e8682a43b0d3c1e9521b87e2114290cc027049d485e28e85f508a148563aa807ca4270fac2205211822205b23d0c2df0f420a72907c24f045e1992906c3050e3e0f62905c7ef099d4826393830507b547be40486c2a3d70e4c1e951e181ee127405a51d387e210ba3cfc08f057e08943cf51c7a26201e28e1c3f707ea1b428dfc3050e3e0f6a8dbc04b227946d641385a8a35f040426f4381870205ba8d6c4eb0816142a8d3c1c104310e0637d837a86f30de436483808edb01ac3b6519f8976467a3cfc2df0f3d05fe046817ea347018c8d6514d80c645328d0c0ef23d51d060488740a31b0b848df474989621d2239dc0650e7545160eb9144a2b303a48e9486f895a4682435c2e3234521a604891b490cf02448f0459189761642430c4b322b12166046918c90af075c8f7485580da1dfa428c1d7236d213e0eb91a6908f12ac8e14845811a471a03ec05f00f901e602f807880ff017c03f407b80be01ea040c05f0101099e03182668137023404d409f811a027a14ec08f0539110e0328442888301942204097811a025a236c09108d910fe032843e888f0194223444580ca1112135c06304d509be031826e84d3018c134426d80c609b20aec06102b9055e030815682b301840ac415b80c2056a0aac06102a911ae048846a88df02442374099811a026204ec08d0139210e264848e853f023c14f4471812211c2041c069010520fe4308854900f2184403482d90c220b23f4c86b0fd11cfe42c873e8ef321643bc482990ce46ba39cc8670e711f76433883e8f97219c3ee47c98f961f223dcc7cb0f71209e4148826902720a4409480990522022401c82910051fb641487ec9077213c41d47eb909e1faa417c84f105d1d0e4378742906b21bc41a47c78f8e211a40fc7c7103d1fe63e387f8903b20744224833903a20ca40dc84310351e36421878c8e7b21a439e47cd90d21f323c8c8690f211b0e42b86c28e872144361401b8e86006a39fc73f00351cf639e801a8e731ce400d518f81ca017c8c7512580c64492903c0f1009244f28bdc06b22f5434602b90d0a40b03f427250b1820242c2846c06b211909de035827684ff01ac13f427b80d609ea13cc06b04f109f6035827c889b01b4226416d80d205b20b9c06902e5022e033808a82e301a40b8416f80d205ba227c06d089d480e1fc90be810f0134043520181fa45528ffc04f216941f6035907ca3fb0c1406c479f8f3e0a720c2c069009206128c7d18f00f147ee2ef8030a2cb039c8b251f985c603ac1f1831aa28f01240788067228d47de2dd90baa3eb1704272445180da11428f9d1510f811c2e3858700a3e3455c3e2c81d0f893ebe80983531f5d2fc62bf8bf08fcb1f1c3f250d3809a434a041c04b01051e6e04680e1058e00fc04b474580361d143cd51ef8212) (ReplayFast.packedGroup 6 0xfac95851b5a3520c72461c0d30dda230a7b6c7cd0825230e37485a09117230c4454939923a24e4747806900ce252e0bb8ea2927301a448e80671d65247648e817b02fa3db248ecf7502f23e72488c26f0f020572487c025003a0512461c7071185243639884e491f705ec7ed48c382ea034c0668731043a1394a1c488d918e080445f488b8e5601b4035888b0aa615344468705070a230c486890f11f6185c4888669131a25fc370944a92231b9c036806b0c2e19a4488890592960e9c4824911a89624e41d388f6921f01b40358911121e247448b86df0c2e16a433489bba67a2082486c5f5286d22362a685530e565134952888d121a245a446c72b254a5134069854d0b42035444683db209626eca2786e5087646d2a27c961077224ba4ddc93f077226ea952c0d500da01ac37586150c2e1cc495251b5931a25fc4c285a91042421c2fb870e911b01b482c488b8e561c1ca26888b11321cac450888d077246d487c544d81aa034c035806906f21bbc1bf833b07b1512e38791b5a36a21da484c91104022422a24c957111e0804497493592fe080449a544780da01ac3468616a88b1ff4288544380da01ac22e828b203922e645f83a711710da606a80cd06d1510614582931f853dce03580671ee60a2c744543f80d601a41e6833b070550f60358067287a3fae7f5828b1d9950f60358067050a0a4476f543b850e0a0c7f8543980d2019c7d88eff02f63f62a1bd43712b626944bb8985122e13a437385a9104620943fe88070a1611542925437a86e18b44a954378c5a255c4a785a909d220944039105285724bc1d388ea921b242c488890f2856243247dc93f074e23eaa1ac06d00d650ca461c06d00d6231c46288c1118613a42d48823104a1ff440390d7220a103c46588c92867174430a543185063fdaa17c06d00ce3bec1439032a85b1b8c8f79104a85713a488285a9100a2082874c4e9285643a4872542b82524ceaa14c7570fae116c21f800900f5509e32d865d0c1d4af60ec92bca84b0b8496d542385c2468a39dc73b04d1508636586cf0475507e0f5941d8a6e06340b7541b84460bbc1345419899e485690a87f2a82f013c04454158936504e1f9847aa8230b94070915ea81f15bc0df540da22209da8dcc1e105e246e2a05c06103be1dc2a04c4fd280f100436854058ae2433aa01c2e704dd05260e78148a80307740ae53ff81e242ba9fec3a718654fee0e98113037d4fe632b840108f94fde41d8810a7eb01ac06c53f389e64fc637d86d0a7df012c04446bf8d7e0d329f6c4fb0aea10c42a146bb8af64fb435e86bb0c9a449c38753ed8af64d149f145098d7a14242f453eb88ee1292418c7ed10614fa62f785ed00b64caa9f3c5d3054a19829f2c5bf094d4f8e2bd8564a7c319ac2e6864ca7bf02bc16b53dd80aa02da9edced5201e115c80853d9a002404c3259018a25f44bc03e53d79f4e400c1a9902ea7ab0b1c7a453d3899211a482e46c38d86200c28553d18de616729e7c4b5279b1a1440e8770a79711a432653c988d215929e3c4690ca54f1601a8078a59f12c4967435586aa21ca9e1c86321014f062bd8566a77f00d403d918b10894ef617d823104f14eee8d293b9a26205529dbc2f5275d4ed602a80b496af2d845ab840d16894ece11b82390da14ec604782df0ee14ebe114827888e312c41f7844723ba11c29d6c5b70b414eae08184e2a753018c1118738a74f12d41f785ff088d4e9604884b310514e8e17681e122bd4e8607080eb1ce94e7e07a82cd01694e760f6939b873206e29ccc6dd0e214e5e07f939583ce03629c9c0ff272307a406c538f85e60b2c9c6c22b05654e2e026913ca713188c314861d1bd921b6436885aa70f13ac2b353858b9617a29c1c05b24914abe957843ea70345e42b3537f820203cc79b52cb8956116c9658444a6fb0d3c0cf8386a6f700d42448098a6f3116c222537780ae05128bfc227012e45fc14d53758c1609fa9b9d1b109a14dc68c58096a6df192c341536d85fa03629b5c30104ed4da608f81bea29f01848a751c5a38a0a6a9b3c2c126cb089c14d536380b600c29b0c5db26bf1be4368535d81a21c9c34e535b814e0b5a9acc2df044a0afc14e5357897217dc22053558d520c829a9c1eb023205ca9a8c52f089d454e0eb915302b54d3e0f6839905fa0f4a9a6c39921c54d2e2d488230ffa115428853498c9e4d1e1d9829507394d164098877102220ec336864d0d721c3a198c54508550ca619880d106514d0e05781d2a67f4cfc9a0d341161a18cc65953418c7a18bc582533f998a2c2c31b8cb0a67b421c3874c379a560e9c61b533b89d21432999c4e926654ce62bf9175266f16ac99ac82710ed4cce8ba850d0ffe21ca0a4c1130371050e0a4801f02854cc63368710a65f03dc271443187f21132214c429004610c2996c05509364cae1f9842aa65315ec2d5532788221252992c4f50a354be605792f88923131424853238842146a990c7e910454c7e0b2931d8df6150a98dc6fb06f94c369869312a63320ec32953178d9617bc2f6805b07ea10aa98ac4210be14c4e3368650a623174c32f530f88ee15d2986c8350fcd4c2e3fe857f2613208c2d453078bae00c2982c57b0ad143f687e880ea6070bf41ec530190ba1c0297fc13d0a354bf62eb85d500614bee286850b0246))) (q (ReplayFast.packedGroup 6 0x16fc272945b0e621abc46886131e215096a22946500ce185c22e8e8f0b7e019c014801d0856125c77e849d090a033427283ef00ce01a475181df00d63b5425b80d300ba00942fd88610fa61f7c235856303761ad40e58eeb27420a24a12546580ce01b428c94651d1d5116033944528ea117477f547588b25116036905700ce01b4a2b543f8d9e1b242a1474d8e9a142aa17c0d501a61cbc1ed527781ce0a1c1708829229e1d440028078a4cb03540669264a46b089c8d1514985ce4522836c28324ed3c6e1a783da9e2318a446548938502508a30bc6170b7e3c6c4498067246a50bc78f8f0108a606648368f10a85f16d430b53cf8dea50fa9a5c545028948d60338f1b00da185c2da8f189e37118c30b88930b6a3c6a836c519121d23de28c88f69e3701b4012801d08ba41b482c89a18a3206640a248f78332243a30bc8f70c2e224c22e888b135a019c4d08f9503323c6c2af4f9588aa3be24d0c9ad0a323c6c2ab497785063fe247bc893134223dc445806d00ce155c2b081991df650dca1748f79f2a224c30b88f712ed3e56449888b00da019c91a4f1b8c523c6a4d0c8931342222c036806728aa515a4d0c88b11262684a2a942f0aad268628c889291ef04e445983af11ed224e036806711263a4c4d084651f253a66a22885c9343185c449806d1f2a034c06685b3111626b427286290c6a26944d09447110a1682449c45d112525de44c8077118d224e44987331115224e4bb806700d63a2c74c86171126152c4d685fb1e3718d44d288851341224e2da806711264d2a4bbc0671d3225dc78d80670b664d2a4bbc0671d1e25dc0cf8e8892ef019c74c85b500ce3a6430b80d31116220c4bf85a10b3a155c21d84f5134a146c4bb934b929e3a5a4bbc70900d2019c74381d700d63a2c066805d09ca137c351868d092e127474d8e951ce20bbc06f93ce8c2f034c06680670b4a0d4430b888b26963a5c74c84e509be121444989770aae167427a851b092e1084a3a497780ce01ac7458e9900da3a4c014801d0a9214c422a85fb1d2210bca1a8976a8ef1f5c8ae90c322be003c0ab4893819a137c24284e500ce15842af889309e6146c24b94759d2a019c0358e8b00da3a4c7cb89b38bf626cc4dc534b8b4a222c30b806d00ce4d2c91ad2351df551ce334806d00d617dc30989b90c82232a789c4551e254d2e9a5947311160e42a39c1992697019c30b835100d63b544458029003a11542fd8ef90a32155c217888512ef4d2c4bb54718ba217ba4d9c6290c6a26ca787c4551e1d51762e885f08c2f185c445923528b951be96c8750a8db1f7c3ca546b85da472aa24d4511fc1185e22e86169f2f0fbc25880d30bea511c2d0859f0a3a158ca2484468c2f0d44066806d00d63e4c7be84e50516185c3578f968c2f01b40358f7d0cd217e446586138c2e1b14309545181a60334a2854699e46519e0eb8f20a8bb01b4a2e946588ba3e1aa31cfab02f63f52a2ed45d111601b42ab851928c3118c22e904ea8bf115c829545d86a21174a17c06d20ae4164298942ea8b701b4035828b202150be06684e500da01ac80886b50d5e185ca17905b0bf2232a1a8c06d00ce11641a8945788ca3bea812d025058240ca1a8c46506a122060e18880a85b1d3486b53238ef6055278dc88b0abd226e03680691f3e05e47bb489389e64c8a442c6f728691a0e36a870e89df11dc32f44bf86a60bb48a943518996131422c806700da3c64442806b1db601a475384bf099a222c069805d0052224c0ba8199033e3a4c75c810903ae226c28e85570b3a16842b184f50e12146ca2b914b22be1dac3b9835106a61f7c3e38f070e4e3c6c34186850c8e1734132942d09de1cfc235803d1e2a39fc24d847ca8af01ac03680671db60bbc1768f1b0e4e3c1a44dc06700da01a475381d7021201ac76d80d501a6453c17782e705da3c6c7728f070e4e0e641ec488580ce01b40698091110a3c542b89456912701b422c806701a60334449821d1d71224e445806d08b2019c2b080691d4e131422f8f0b28aa3a4c0bb889f112618d4210889aa8b302bc25354578e5a167aa2ac1990a321582a23c6f1288d51460cf821ca8934774235542b87de11aa99ec5ff0d094b36275850b0ff61ef42b3524186a6452a4b0c0d3019a05d410e893891871cb42d04881813249040974879a29e22042a48878911b50dc77d488b91162584446854711853dce036806708b23bea4a7c06d00ce253a461c0d3019a05d410e806d00ce009400e814511861194a2992b102ee253e22c8e92918700940ba801d028a034c066821d2892253c47588c311812236446942a9213006400392cc918704a47b9488d81a603344b08175043a222c036806b00d24cf446185a108ca514c49a92b102a2242444686150c2e1b343938382a56301b4034806708b23a9a446c0d3019a05d410e9451256222342329452a563034c0668175043a01dca2982012561514e036806708b23ae2a28c8bf0c5a24faa26c8c7256318b44d249619116258499e80d30e561cc42d0854d2561258606a80d30e0e1caca2683db12c2242c497888f077215342d0904aa89f00ec03d84150f9a1d4aa1cc06d2872116c2308f8ea87301b40338e9308a63a4249cc06900ce24e2a1bc45b08c2413a99ec06d00ce11642328f18a5632264265889ca54b) (q (ReplayFast.packedGroup 6 0x1b40358069004a00740e081c3134240747dc8f6303ae02c40dc82bd072622cc8b082cd1ffe40a48d5822305ce4712459c02501a606e41c9806900da3ee4035901d207e22cc8b2828723961d44833916f273a4d9481449a188ca006a459c06d004a0b8417682e7207a4e748114883898222ca2aec55d03ae01a403681db1f76006c30b85b900d201b40358fa502fa039401b80cd09be1214231828b1f6e01e424e87531e7a1d7c44f455d8036185c06685bf09be1394441855d090a05f4072803700da017435a86af08c60a2c03c87510ea61d7c44f8f4f1eca3d7c170849725b23d822aec0cd09ca137c24e849902fa039401b806d00ba1abc2ae82ef08c60a2c834946f00f1220e06684df003601b430b806b2022220c7a3849d08c6406a441c06900da01ac7d28109019a137c242817d01ca00dc44f88810ec2141c8a888510a3a1c1c2ab455d88c641ba12bc01d2431006e03680670c2e3bec2ae889d1d72006c4d085a500ce01b40348ea703ae04240bb815722a21e2c3c2881f01a600940768205038206ec2b185b51e3212b42c5401b80ce01b40348ea70c2e3bec2ae889d1d72075c084817702ae45443c587830f5e430c3be801b1e2e03b426082050382070c12b8e7e8983169c1a8425781da019c03680691d4e075c084817702ae1e0c3d790c300d63b6c066805d003a02c415e89ad1dca095c16684cb09823bbc44182e1019526b6033806d00d23a9c0eb810902ee055c3be915b00d63b6c069802505ce089c14d83930371006e033806d1d72033426f84e50d46006c4d6803d008a39fc24e8f0a935b12143af806700da01a4753810900d63b6c02e889f1cfe1274785849904ae3c5477283ed1309095e066801d01620af4035806d00ce3b6c12b82cd1d923bbc14082e101d60c7244fc1c3113d095e066801d059e02c200dc4850ebe019c03680691d4e3ae4084806b1db6048c06a805d003a009c0e09343126a39fc24e84991e163c5402283ed130a024400d8ee504460ad4764926304ad261604782270e7924d601e889f81be026244ec5c328a1218637d83828abb019c03688610c2e01a4753855d02ee26ba2aec93510c214742ae854f113e1cd431d889c8abb1ccc2ae49358c2e019c0368efb10c224d40cf8f171d7203b40348ea703ae1694084806b1db601744d682050f16454442b9297069e26124d6c1c50c2d2616a178f06929f070c92649358b7e2182464c03d112f037c440486190c2033427284df00ce01b477d851d0e0e155c44b88c8921f17b4468c6cb0a35232646886350c52232446588c78842231244bc06d00ce01ac76d86410c5a0a244dc8eef0d66184a430c06700da3bec49a819f1d7200a400e8f1710c2169c44b87050aa63a1c21794352899225e033806d1e2e3bec49a819f1d7221842d389ad0c82231a430c06d00ce14740698f1911160d442d089ad0c7626a431494471349185e03680670c2e21844a788971d123a544c28e930332243c49ac51d0e0e157a487c06700da514475c8199121e0e442a389351129261606684e500da01ac0348067096e11547488ed91d4a0664a2881df0a4217ec75b8e9b1dda1acc48786131e2626142a394729d3717ec14482e101d64b6c22380130032508a74bc4f30a353a564a7886100da019c7ca8efa9d1321844a78e8780da019c4c4c9891e16117c78b49af8b863ae244bc94f10c201b403388971df63be422985bf1dfd225e4a7886100da019c44b8f0b00da019c22f89a18b7e3c5a4c5c06d00d61bdc30a48978c2e21844a785bf1316148444b498b80d2019c75284531d51262622c8f0e912f2624430894f0b7e26840128199112d262639a8707131618ec4c449a180ce50e474b494f88c6253a4cec353109d265637b854293230b1c04d494f88ba2184036894f131b1194835494f80da218422e904f1f1e01ac80d80691f6e253c145898d02f651224c6c199110d253e036886108ba413c7c7819900d6406c0348fb70b823f840bd828b110d23162e885ec9143162c40f8784912f00749a548618c2e225c430845d00ce00a400e842b0a3203340348e87129e148474b84df0662153c4c58641118921867888025003a268430b8897131a26444ca845d0a42077c2d28485096e0354035806700ba3a5c74588a1092e127426b85c10bf63a547388e8910c20fbc06f87d30fae45743ef881b22be11b42c782ef0c8e1c2434e8e9a932b01a42df8f709323263430b88971e2211740338485096e034c035806900ba009474b8e871d16125c24e8e9507de17ec43087d30fbe11ac2b181bb28a2074a4c6c459112d1d1e3a384d2914302340488e7109363a5244bc06d112e22847c9806d00ce119474948f78446099a450c8f71e21226603680690d961b142a148978b7e01b478886170aee033403484e509be125c47b8f6f1f22077c2598f7d0a2615d438388970a9222644bf89910b061cb44d748998c2e15dc788806d00d2033426f88f71ede077c24b8f9109663df427285130aea1c1c44b8549084222644ca8635133922662bd85790e5a263244bc06d00d23dbc0338e930aee51442af8f770a8605ec3798897113215ec4504f7d80da033426f88f7093a3ccc046806d00d23dbc0358f7d00ce3a4c06684e500ba1c1c35a85610aae3e040ba851d24ed3c46066806d00d6019ca2294251df6) (ReplayFast.packedGroup 6 0x17ec22344c1833e019c75e81d700d63b7c0ba80cd003a14742908f1f0b6a222c26085571e12108405a939f05a23ba4a1e928490f3075c0338f1d096202440358edf02ea042402e80eb05c23c1c8a5851d0a420d3c1a98f1f1e1250bc260c0d30e4216821a8c9b910fa22540cf81750c2e042400d806b00ce00a400e8e7d126a10ac23d847d0aa215241a88edf1d7a075c2608ef305c203ac2b88f1f096e148443c44c1926a00744dc8029085a11f421585510a920d442e98e7d10fa035403384c11d0645f42f74351803625fc4b489650a420d424bfc06d00d625fa260c01d137200a449a847d085615242a8850708f639f443e8895033e05d400d861700da01ac0338ea7098225fe26284c712fe26a421d89a51d931a243094ea7807a042475e81c3025e1dd43bd821f0ae23c7a49ac9b91cfa21f444a819f02ea185c084801b00d6019c02e848509363b2475384c11dbe3af40eb81c301be24d44c6c7610ebe45447448157019210dc4c644c18c2e00f443e8895033e05d4071945303ae13044a74ea790fa006c0338ea69d93019c0468ea788b23a0a743c571037539f624b89ae937321f444a819f02ea185c084801b019a01ac033805d13723a1c7538ec91d96075c2df84df090a126422a8ed91dda39f417080eb038624d43af8e889d97019c22a8eb69d93006c43e8e871d4e26e444a819f02ea185c084806b00ce01747648ecb0962115476c8eb71dda3c1417081d701d6490276dc5a10e5a1392765c0671db53b2600d887d1d0e3a9c4dc8895033e05d430b810900d6019c02e80271d923aec76e8f0d1de2075c1f5804501d60b84744875f0e7a26141118ee71d964d3415e82cf257e3a02783c1d701d6453a772c24f0be13b2600d889510fa3a1c75389b9033e16fc25880cd09ca0354069806b00ce115476c8eb71dda17ec0eb80eb05120b843968f1b22993a9e753809100ce3b2424c8edb88aa3c32764c0cd0af93a9e046806708aa39f2744c77d1d121daa743c87d1d0d3a6e14d87a527613a561a7934e9d270094748c1c127392686084914f105214743ba89a09d1310e40ab4e7f807a070c06f924a937321f49328e86935f0334014801d09be15442154881913e220425883ef0ec21d748a887cb043e4b3423549a1825e141c2ab4939904e16c244ac8950c2e048c49c85c312c12256033887d112a3dcc77f48b3890a10aa44ac06710fa006c7ca861700ce01a443e8ea3021201ac76a801b019a227473d803d1166121424b8efd09620fbc44a84e5135e1df44d081df1e021ad47cb8eeb0bf60a2446549af811a01ac0338ed501aa017401387df0ebe1cf44c2846d04463b8c3238ec7056a0af4165809b01c23baa4d0c87d00ce017430b806b1daa01a4751889d1cf622cc242801b092e3bf425883ef131a3acc08480d3252e055c77b851d0a423c0439093ac931b00f4046810903ae227c06f87610eba454439f882904c6055244ac8b3090a185c033887d113a39ec01e80691d4604242e08eb3112a075c44f851d0ec245440ab48b3819a00a400e84df085615142e0889580ce01a443e8ea30036185c09181a3112a14842d98f00913b033444dc49d0af921f622e801a90f7170426f4257a0ca417c3259026843f077c2908156803701b400d887b28c2006c30b806900da21ec7d6817900d6404412b8037019a119414590570b82137c242849d1eaa037403c87530ebe02640e0821e90f7227412b455d858e025a204c3a90639101e231898c84af006c30b806d0aba10247e88257080e01b406684651fca15f62df84de880f01b42be425780da01a47cf810900d63f1c091889b006e0174014801d1e82023406e887d10f61d8404b8099057a121412b8fc12356088c3a9873d0eee101c0978fe110ff141c215487b80da3d0406e806b1f8e048c44d803710f521f60368f4101ba01a47cf806b1f8e048c44d803701aa034c0668025038206e41c9887f1fbe077417691cb05063f0419382bd059621f47e5487f804a034c0dc839301aa0334036939d1f96466c43ec06b00da3f1c11382e701ba0a6c3d1887b8eaa0a2c03c44098c2e01b4034855d1f3e04240358fc70246006c44d80d3004a4594170875122de1dec94b8fdf0812070443d8f41273a06e47e5839326cd21ee30b801b0aba01b420481c10246226c0358fc722ca1d643d782e1050e039c066801d01620af41d5831a8afb11942318fe5093a3f82204c06d00d23e7c0848123113601ac7e391650ea21d4c3bb875f01ce00dc02e812f0a0e11947f2857d1fc2102c2048099130a3d047e591931f824ea4048887f09323f8a2bec06d005200742158485093a02647a0455d8aba22cc43d801b0c2e05f4036806b00d2268480e8fb9207e459414382e110fa15f243dc9a110f513062d284c090f721ec459855d0036185c091806900da3ee4084817d01ca00dc06a80cd00520074193934308c6510c835807908561d4c283923c90f722cc2ae887a935b0e9c101487b8036185c232802501a606e41c9887b00da01ac80e89ad05da0b9c833939d205126b6034806d1f7201ac80e817d01ca00dc00e80270afa46ac7ff824f057a0b441658f6322fe40a22bec1d7021205f4072803700ba1d443a987570ef620a43bb878d10a204bc102851d0a0e16942be888b0aad22ce2ae801b0c2e05f407280d3019a)))) (q (q (ReplayFast.packedGroup 6 0x408e45588a51f76136c81150e78e061b42870ca8b075630e2865c6f30aad22ae455906aa1230bcc197506fa2760b6a35ed3010ffa20dc28586bd0ca541ae5528f96942307ec50850699f123dd42d38f8aa0cf3afc16d48ab854e06dc253847320ce10944555067894e11cc217801d00b63eec16d83252052408a81fcc45207b0eac54b4aaf84aa0b6a547ca8f075e0e9c5574a8f951e0eac61e5029875e0e9c55e8aab0c622ada811d01d07562a5c54586311539407661c8c4b0c62311280dca9b07563122455c031114b22ac4524fff950e3f8e61c8c450c6a31327efc23105f60aea7e8cc33074a2a727e5c021003e0aec06b81b89f8f034406782bb005606e27e0c113028d3ede23980ad014e3eda7ddc2a3036a03627dbcfb7154a0a8c0da80d911570ebc1d388aa954b0e9c1d783a115492aee1d383af15753ee617f869c9f6f3edc0db8f969f6f229401882a71f2f3e5c543c3ab073e2a1a60fd081183d3e961cf8af49f3f18dc57b4f9795120e946104f9598720e7c61148a5914a0eac473421b83c6086a7c9c0e928313e4606f92a086bb063c1ae455d81d61572260c0df09813e3e07494289f030234a084f7d81de4d527bbc06327453dce07492ca9ee3077c9624f6f89724a8a7b2c28921953d8e25791a08e9303a43a44991807e264235dc66d0d753d8607192389ebf0bdc9cb4f4f83d24eb27a3c03d257d3d06071926890df03b4437486b81d621aa433c4b110cd16460f0859090b300d442c494f8952253a79ec19d116d22560f788949e3b07bc743489f807a227a78dc119283d3c6607393a09e2f0c0c9ba4f15877243e2789c1f524113c460f4925c90af018442b484581ba21124d7c1ef135d3c3e02493fe9e1b19648734f0b85f64242784c02308f93c162ff873a9de7034415a802f08f93bb617f80d89dd314bc9694ee7899216a276cc3a70742247a46cc3a7075a23624c3c091130e41ec4cc4ecd845209da765c33b06f53b0617a827c9d7f00ac00f82548fab1f540018013255d3aee114827a9d6b20a4009843e9d634ba43804909921209aa757c6cd0c293aa60bd946a9d4f039c39d4ea58d9e0dfa74ed13100f53a4e15f91f89d230bfc32d869a8e77242439d4e8983ea1c9c2cf4e85844e500a741c057028d3a062089384950718c45414e7d8c62189431d8e589cf337cc6fc866b1bfd37ce338866d1be539de37c85d10c1d39d673a86230c7a2d3273acb530c4e37da739c0fb065d2d0e5418def0c7a2d2a541c63f0c762e22534c411081e2d0a4dcc61b0c6218bc6fb49b39bde4e246f54935806a24d24d7c121281d26a603380f123f926963c0815a93430634903498d84460bb4133498581e24ab24bfc2a905b1094e115825292d31b448e189658bba00c24a7c3ed090e11aa49cc23121c124d606e937100f122de07c808a912f011c22f85e7082922562b8859e9127224c44a8a7f04862a0a44ac23f04822a5a449ca6914ea0914535488381fe498410e488183e20f6a43ec2ab05a92106027913c8c2f03ec045405d8112008c85f401b80d2019c02e8895003621f430b845d28a23a7230bc01b08ba185c02e806900ce210473981c303ee21f400d8123019a074c4418ea909ca019c034806b1d3e01b435786130bf622da420c06700ba01a400d884100ce01a444e84551d4915760e1855c90fb16fc034805d00ce21f4420d2b11d511dd60e680b28e9f24e443147458e9e1c3a260c03d129d0d46111889280bb225402e82638e0e0e4202ec01b0c2e225443e89b906a211640cf817502120354033805d00520074131842f085a141c2a885530a9212142608841112e3c7475e8e8301220fbc3ba80bd01d63bcc8be8ecd287a17ec02182230e891dd60eb83ef0962024408480d500ce2204779917d1d9a50f42fd804304464ea48d1877505da0b9c0978f091d263ba2440c1d707de12c404880d300ce01741708f071d1214843ef88811e3d225e0ba819f04c600a400e842f0aa2154c2a484c1108210b4242810901a6019c02e889d1d0239d404884b107de49940eb8e7901d60b847838e890a421f7c742888190f211aa420c06b00ce3b7c44e8e7689830074014842d090a10bc283810900d6019c01e84c1112e3ab2260c03d01260074014842d090a042406980cd00ce01744b28ebd1d76139425883ef0d4613044408eb1274225fc0ef81dd1d7e3ad42d089690e121c9c420933d1d812206036806b0d66184c4d944c185c20bbc75886b31d81098e0cf8175021201ac033805d00520074260808d007a220478e8edf1d7a12c41f781d70386037c4b284850856141c2a88553025e26843ba877b0e72098c42b4881898210140cf8175135e12142109265007a04240358067126a3ab476e80df110124d601e80930212019c02e89651d623aec9d082e109620fbc4bf81df03ba3afc75a85b31116155c28e89690fa624d24b4c06700ba00943af898512d125fe02e8965007a02340848067004a452c74483530ebe261475a896981323a447574965807a023408481d701be263444f44c1833e05d408480d300d6019c02e84c1113a26bc7408e751cee121404884b107de075c9328e7901d60b847838e890a3a14843ef8e8508d616cc43cc5630b3913060cf8175021201ac0338f1d1dbe3af474184b107de075c43c8ef30982055c3c287db126b) (q (ReplayFast.packedGroup 6 0xe6c368549784160362a42d0fd0e5632bc65f862f198143f614a84670e5a43f4a428c7918ea320c2e58653107a204c982873518ed521639a80af08ce525c2759485290634c46515485996a32b42e58653107220f43ff9484a92f1cc464b8c9f292b18dc58050fd993643f463e54938daa51e2a48d489291f17b4a46c4010905522ea439080a8ff0f34a3f5489883a120aa43c85d10c61ff4a42c82725f5520e27593a1101e20343ff882325f54d9e9d0857b25f3204c43b870ea1fb119c39a8cc3194e4d9c9d090fd080a2034091882325f11946328906aa8ff1bd439454298de2186291ec40127c132de11c822b0bdd30be15d8655805e120a328c8ab052a119c6178cb7247a194432a8a8e957731d4a148c7c8cab5094a3e86551576503c98986d51d6151ee36a901ba5ca4e8232ad01b24124c4c41c87ff28fe13ac32a94810ba251eaa40ca990756311aa3fd443152551f6a3794608cab51d432a547b8a1610142f6547386fa4b760f58119037543b631d8c5e8ca3119c397942f0ca20ebc1d3917f151e2afc55984eb28e651ec39492dd0da61bd43788ab115462ae483d83350b9a43b2a3dc3cd15461b6ca3cc70110ba203496f54739d22120c2e893e187e617b23a5c10109c91946a179461151e1cbc15382a3219a0a54233924128f22a4c54a86510de61bd45488a8520f61d2c8404651a19a0a5423386510e520f34542908110ba20dc9f0865328e62a62328c29508ce19a474886510906174441c83ff10be1b44840833b150951e61d58c4128ea4f843288653188e19a4a39c5c728e551d641e881325bd51ce37886190e520f3413b523d996e30bc455923ca8df0ebca32c3a7157d518654f83ab18995096a129240a8b70ebc56650fda74213ac87e5429a852320aa29cc970d7632d2926cc9f0d76332291ec295249a119c80d9241247a2a7c3178a96a47b0eac91e544da81e4822a24c5d12871511e1d38d84a88b1b74338870ea85331fc35d8c76996f22ac6178cb70932120c1f984010bda120c01182a70546095416d93ad82060cba65bc7330e56119c65b942922fb45f49049241275a1aeca21c3ab188132de866872b0906100465b543d87960df265bcfb928721ccc65b54398dd6183aa17cabb203550a68bf940f284a1aeca08c3af282150961d7941f874e2af2a0ccf8d0d523e22a08c3a71565503e1d783a71581500e58586bb160132de55d8cb6a7ff19b433b8df486af09841ab53ad95261aec54e53a98cda19dc72253a3825604a44e9507987fe00b4376854328120cec0b64cb7997e330c65b8c9b194e317c338857b099641e29d0c4eb27c51496285852508a616a29cfc03106864e5e27f86d0a713150c0af8560901713ac40592dea6eb31349b8caf70c8230e29b3cc9b194e330c27593e31017202c28553658c6e29b29aac4ff02d24c729a5c12b0252271299ec05b04a94ba61d78ab6a5971ad425352bf81de46f2617c8ab09060fcc2008295185e0b2c2f88731257e36ee1d392e89677370c6dd862b16754afe23392bf227530be455848307e610041538c2f05b617b496553198346157a974c3af157e4b365558635156d4b2e9348482a58b1ef441052bfa47a0eac54f92b1952e18d454552698046095291ed23d187930be455848307e6100414a8467059e17c4934872d0e6a2aec1d783a722fe2acc5608ab7185e4c12956c7bd25bd49a614a901b151e48f41d58a931a622a5a91ecc41188a34c696f8c2f8b964c6440848ab915630bc23980af035e06b4698923d05b608ac92e824d074249a2951cb1f0c56348a934c3a71a4e2c7c3198d20a47b30bc05781af035215cc95082f3247a476c15d80ff02064d0c2538123080a4ecc36983a124d240748868510a03b0e9c6944c2f88e606bc0d481ad185e4074115925d00ae016c9a185c528b1407695080af05b60bcc8ed82bb09b2008411c84a70bde10ba617cd31035e11cc0d68573203a30bc17e934f05761bd49d9501d815e4a8c80e82daa54748f439b501d8456497412692a3073e4072951cc33185a18cc57a523d85e60aec38193b2985f02bc61792a305b530be395822b0576497417f824d0e521bc491e839f186a30bc3158af4a5471cac17982bb21964eca950c02701aa0aea942c05705b549a61d38d189aa3035c10e4d3188e606bc05781ad035249a415d925d05e60b6c1268731250a0e841d38d31163e18dc6944d319aa22c943208d30a50b3f8c1cf8af5185a18dc61a5269804e08ac8ec82da90db21b438046558b9a19dc32a5265900e1492930c22b0be137ce6f98dfaa4bb0aec06a8030a49b0ebc1d38ab7157e18bc55e524b80b6129a920ca9d0756312a91ecc45189a48e63178c4aa433310c5448c3f2666071499c520995420eac62751fd884a40a612685f0915722ac83587330e6a11cc8fe83af074e229455e8abf1f76029c814862f156d47f6399873508e622947dd80a720524cfa8e5c671273147160f180d8a0530a9c0db90290062468621284a6a33745f48bfc3af074e2ad28beca950756310a7dbc06122a52726094812b139122ae7db88aaa2cb1b5433b85cd1d621952455c8ab20d544ee6578c5f204718d466048ab9156125c23990232052033427287310bda22642ab48eb803623aa814c2a7036e3eec0188103049a0b6a811c8ab204640a426d88a51f75) (ReplayFast.packedGroup 6 0x48662b992190c56520255ac677188d2a5655a83a715294b360d792cd28f950261d78c4ca59b06bc958d409259a4ac2a04c3ab075e3e7c62252cd874e4b3290cc33b073a0ecc90c94038df2150c0b28560a73310042f146bd8e5a1af24e2c3a713891af639886bc955b06bc54746bd8d7a06bca1746bd8d7a43f45568295035e119c90483af28ca4e641d38ab8a733173436b9484a41317442f6916587e611f2556c6bd21fa06bc14a8467241251848b294810ba24fa20e4c7e90ffa072241cc09305b51af639681af151e1af414a90fd035e119ca1783a7075e2adc55692e1107220b4740824314d91af639886bc951b131424746bd88ce43f40d78295151e1af461d8c451512312420892e1107220f43ff87ed039314440e484948d7b5184a17920907561b545468a9708221af29adc6f70c1d4bfe19d9360a4bb0fe423e524d960e2c3c5848677273143f60d788a58ca2229486687310e6a493424183ff21f9493645294a50375490639a8556a1fb155c73ec1ed073a1b240f585429cdb0e740f681ba9ccb4764732824b05a930be24c86b505ad22963288473036a06dc45291d9185e399416a82d7045a12641ce83050d6d399e37b85569ccb47640188d01815a0b5a617d1d926b603625cacb95120d22a661783af074222a2617c8a7074a2392559c6f30da126e6320862917051afe0fe81f914a50a861508aa527c60a9c559917d090610042f682a115664f8c55282a7015e45f4241840120fe146c09c93e50d7e157c38194988f6b1cc42af46bf85422acc9f18aa5054e02bc8be94590906100483f851b02464f9414a84670a8e2abc272810305b60e6c11e940927e61b4c37986f70f6a30bc4d986bf0e0126ce68089b91cfa26ca680ce611c02187c73347b5a1fa3994380885d0f6a20341a686c1066a15ac6804e659cba39b430d8e64a2ff04d40184aaf815e0a9c9f18aa522fa516435a8aaea2fb0fcc833c1ab00611afe42e87b5106e1afc329503d8b0615927e5c3a704862cb2508ca11156d2ace15382a127c62a9483f8fcb1566153c81e4ab39f962acc81ed03d074e0ebc555941f0c762afa81ed24128c218ec8704ab3854250bc7e5839b052a119c39587030da2171c329883d102645f41d3917f281e0ebc9828ab29f970a8455293e30e623f2c6ddcdbb28c2438431a903c9c3f15fc70f503da07a3f8a7e5c2a70842146c0898d31006130be14a924d1d62500a552c02309050a8627a8473185e4a8455280af035a06a47cb82a124b93e56a578f949f2f108c97f4aa59f2e30bc5524f97985e3e5a7e3c4f5185e3f1c9508fcb0366044c8ed851b0842126c8334fcb985e3f2c239925d047208ac98a87311fff2a947ff54af874e4a161d08d14854308ac15082db01b203fc0818fbba6861464a2c4c2f88e606bc45288aa925f006c49748ab836e0a9c27a8fbb0062029c21184a70a36040c94246519156194461794a5037d52b637f8736a9570e9ca54c3a11a4d529e17982baa94b00b42414c2f81ae30baa51c2fd293f07b41ec549d901a4c2280ec3a12039526e0168023028951d6615839f188536de61a839f189934ae1d383a11a3d2e561d38a1495770e846944a15874234aa328c65111562aec5ca8db7142a51d41d3863b1abd51d61d38d86942b36dc50a8abb052a119ca48949b28ea194c35c9478a937397c1d3862f1b354bee1d38d9a9cbf0e9c6d04db7942a2aec2338db71cbe0e9c6c38d891afa362c39986bb1afd397e6db8abb0e5652726dbd491142a2aec14a84671b6e397ca3a949f26260e9c9708db4a21f0e9c6dc4e5f874e36846cd8633166536de14a84670e563934a3a86530b9634461d38db69a130cd41a64a159576511ca488abb1cbe0a9c05793e308ce4bec6848d112942371436a910f29460e9c50a4d11a9063712684d2fb09d62aec72f80af293651fc39794a1290e344431790811a1134468408d10a94708449a18137026216fc01883f328b14f8e01484829cbf2aec72f8d9f288e119c9f194a10e6638faa50c3a71b554f8e27593e31b8b0e9c6e24e5f8e5638fe1d38dc2972b22ac3288abb052a119ca48872d172a397c71f94a1294652946c0c3a71b01529614a85cb0ca60e9c41e8813260a1cd46bf54a38daa119ca3c510f8252443aa50d4a1074e362aa50c46728ea527e1d386530b9636e271fc73128a638fca4ec3a71b1138fe233947525c21cc423394930e6a38faa49c4eb27c5514e1d38dca9cbf524472f94530daa0a5423383a71b36172ca42ceb10ca5514e1d38da49cbf1cc4726c3a71b452e5645586510e5a2aec97d944729221cd42338e4d2926397c31b8b949c9b13ac39884671c9a39bc9f1c57b27c6203c40687ff104616ac28681f702464d0a97dcabb1b3f0e9c6cf524d998a493465550fd997e43b46604abba9222aea698c4010bd92aee14a846721fa34c4a428abb293a500ca3a92faa807194c2e58cb5262632c255dc4670e662aeca0194750ca6172c6519453196151d62339474a807325c64e8ca1192a18cca01548b8dc20ee43885485995e32fc3198b089a6343f414a84670e565214a4d947f293a1cbc69892fb98f231fc3178c809a6302bc69884eb25f6305ca458ca2a5f7172c3298839107a1ffc41392fb0c5e32a2698cd311965527664b8c9f0c5e3272a4dce9109061bc41ff84012933))) (q (ReplayFast.packedGroup 6 0x5ba150c24504862ba2117c735115611fc396822f11563f1c64f8cab03924f8c8668467199215eca378aa5054230bca3080af27be516416c86b122fa08a4a498613197551be1178fc721c3406c6264fc79f8e4384455840128b20fcc241440183924b3420054658272157a970c71322f24c12870c22f28f1436637c85dd0da13f1e117946e9933160c2bd8e24845f22ac117847e988f1b546238ca5193227ec2bd820122ed195686c9100845f22ac32a822e975f4b8465a4aaf92720e723dac6cb0d8e3f1a1d8c5d70bd908be0e488ab27c60ec4552822f015e4b348be84a708032abc617422f839222ac11784010c6a4382200d2cd207d0ec60e4822f11561cd49f183b1290a1004a60907f27c63e5ca5e4401a19a424c357848307fe100428d81390f6a2ebc30e935b17612ebea328baea97b45f4a5e54c1815652fe21184a6a97b129ca5ac1cf0a350ec611783b0a6cb1c0442e83ad101a2f4c5e8907b179d08be455847f0e5a52d42f281c911561cd41d790cd26ca0e9ca5c8aa5015e0a849ef8c2f05b21ac41919459047a0954114822f080a4e141a08613034e20ac1ce87bd07b64fcc30e8da91b3a46246c954b9874e52e2a5dc635165952e631a94b7875a2f229b2c3a726c952d60e488ab074e4b3459b948f8c82359a966c421291d482619d93f29f8f09cc30c4eb18b06388a732cebf03752a56366839c9503090458748ab835e51f496681c9152a3ac47e381af08e62a040d781b711ce0ec40da88ab1cc93ac61d381af1d620ec27e3c1c9035e11cc0da81b71f8e24bc7324eb1839206bc23981b5036e3f1c4758e64952b4b3475894b5035e119c904872d15722a5456054b5874e06bc23392090e5a2a645508a958dae2a52758c3af259a119c1d5872d189e1b549048c47152b3ac454a54b38dee1b42a58c23f16ed529619d83c90739511e27a835780b6015c28d41c986ae0724a238c7c83931cc40e4548986761bbc3684e3f9c7e0ad2980c6c90c29072639683570392119ca528735260235f46c58d7f0af611fca4494931b0552be849948ea9131744a4485eca6030e9c98054a586ae4c04a5283a71b120d5c31b8b2ea94b0d5c6c0930183924c041ab8c8118f20d5c31b8afca9272a54893948286af1cb41ab547b95020ec253fc24504862b8a1d8c3b114fd2a061d383af15012ec662383a917610d5e3988356a0f3153483c43578e6a0d5a71fc5d724c10d5e0e4835708ce524ca528d9f2942524ca52947b1c7d529664d8cc128f6329aa49cdc519850d5e39883569ae70e9c6b943578e6a0d5aa3cc3a728f1524602d842ea90b1d0c2414e819d02310aa41c6770dba1c3a1abc35703924c06980848108024fa2a40ccbd0c523192980c1c929213f8e19a885326010d5e1ab81c91fc551e61d68bdc9fc7119c4528fe3221e0e9c1d68bd328f62f72887c3a7075a2f427f1cbdf1fc63a04a3d901b87522eda740c3a917592f7e62083a917552296328882f874e0eb45ef465197720ea462743578392443ca408357105e36640e48467114a194405782d9047a344472693a1101e20b49c283a7081e35ba417c82f0392119c74083a70c6e2cd2740c6d528f238ba417c1c908ce2294057948329090d5e233882f06ae36661d38dae86af344472693a1101e20b41d38d7906ae3a02417d01b1b3213aca4983a7105e35caa49c3a71b4d36661d38d98a0371b5480d9485a5f60e9c31b8b32a903443c0e4846729022294a428c9f292632aaa42c1c908ce2294057948529065256651863716055216a4a8c96a903119ca408cb318e2521464f5481a902328c63494851929520636a948120365252a40c6d52036325a887d48128a6443c1d38637168152661d38db0a90b13ac4175481996a3324970c637161d20be208850b100220bc3f5883b1d021254970823d01260a5416c4a01824e2802a32c3a91889507e1218af2a81f00848bd5409875230ea983c57f0e1d20262f985ef084a4c1a292c8271012200c36f84e90afe1492a03c33b28071be41bf52198ae61b4287ec0ff064e035c10a502797ba3c261d68c4c938f04a44e34a97874e2a5a556c3a715593b961d68bd49cfb2ecc1d48c48956b03d435b4a89956a313a540c3ad150120c624a88310bd129fe53f83a91511303e1ff9406954751c430986b71cee44623a1c02f00461d0a54ac5cd0cee19321d8c3ab07612a461d38a85875a2f320e4ca8503922a445518a94955b0eb45ec4aa3875a06bc5404a95835e2a22548ca8503920e9c1d481af14fd2a160e483ab075e0ec61d88ba08f773c2423e802f0e8710041f98ee48d7b01a42a1464980a602ca0e4c73103922ab21abc243167d07263968357035e072439a8a9483931cd40e44357835e50bc35e90fd035e169496687430ae649740e48a8515822afc5448a6d0daa1c0442d90870f762a445518389066a19245588e7d07b60e7436485432412052c1ab8ab88e870344191847d05ae008c0594649a10e1b54274857f0e861a0c324902695232afc36a833b073a15cc1d991750e222ac433b940315712a1654283a7153d2a161d38aa10daa1c0442d9087181e2a141dc948b22ea19a433b8a91153217449ad4c0f86760e742b983b322ea1c44548867728062a620e4c6bd21fa49740d783ab28120ebc2338c4f18762bdc90c8c0f210221740e4840b1871) (q (ReplayFast.packedGroup 6 0x31723a7cd7d0246074c0fb9479074e1c043a78bb09afb1b041a687b910ca1c04a3c45ad8e6e02940e485ac97632cd43158da88a1f128c25e850e8b5b1c1439b9043083a10946fe86cf073a0ecc36585ef0d8e139c0d78405014a1584295852d20ee128c357935b094612f4127822906fe143e287812303a607dc2d69375203620bc380885b210e49343158bb08b5b51e441783a70e02217443187fd104e142c6be8d8b0b5a35fa287d0e926ea406c417870110ba216c3fe90870a1e49343158c7aa1d351e472e882f0e02521c5485077839e073478781a299cb0d7c67246bda96a113435e9066a08702940d781a70b3e06ac0e484a5015617b42f986cb0d9a1b1444c9298920324044754f6b879a1bd46728eca9bfb32dc6424ce580d624e4671d261073932362bf90e8990b535c8334c47a17e184a480c3a7125d222e0809108904b0334412482f8daa1b6c36b8d0e904b4f8c272849e8e0b155c052c8250a8e209439580a50842209439884dd035e109c20f882f0b3653646fe92cd183e222c2899067296a1c148304825814a06bc213841f105e20943968c4709e61bcca5a90671ed62402623c0a5084206bc412872d105e338c5d29265183e311c6608c9f29a63242623cc4724c9315e2348bde988f339431d8c56983f13242658c50904b20bc0528427083e10846468c8509e615244428e81104a3c7a442d471110a1bdc8609066904b2e9426288251982332464f8cbb0af65282412d0430b52209442f8c1f0c52311a821c6510af62f7a6fdccc30af6326a646c0a5084e107c64284f30df64824a5a9067034e536a642c82f014a108474092cd174a3c7c2629077190a32342348dfa814b02943959042a4cb323c6378c9d197e318423484c5289541de5ef91890af2527283ac46920e713146fd5043814a1cb441790e11ed7532431d8f1e99c7338c6554ba5a8122e9278fcba3075230e26fdc5a9258a15a2636cba9075230fa57dd4650a3502960d780a4921f18ec3128cba814b243c41785470e620294a6c92cd0aa652f426e8afb0a3604f46fe8c6d18ae132c839845508c641d478f90cf240e44f407d90771ed6410c24582c9174931b69668c6d18be330c64d8c8d1bf61b7c27690730b52115493288249bfb4b34a30946f0dd643346fe4afba59a13dc240946f15f618fc62b8c5ea8df31bc64e8cbf18c211a4a3752cda59a32842bc8c92a8c3323c6378c9d197e331c65c857929414b362bf857b1909315e6288c55295e315a052c731259a437c25280a509c9243e48785ed09e6146c09e946129bb034ca6dc59f11312bee5808afb161e44ec58454d9992a321c6348ca7195a32a481ec46920792b7e57b83a915bd535e06a82b4a9ab0de437e54c9976a0ea462553cfa1da18ec31e8af8a1db2c2c3208c6099cb43b465f4ce398b218ec654490f8abe04e44874bb3901a2ecc1d48c491876423c6204bb397662e948478baa905f06bc417872b074e3394213841f105e338c27986f3296a24bc8334ce38abe0e9c4178ce50842109c20f85491cba51e43968ce3279e0cec1e69067196e0e729e9c4f315654d960d58aaf034e05ba930c341068600c2894c5d7047533960d78e5d105e1cb49308ce5225215242a393d2a25320bc3958ce5105e498472e872d29a9339667294c91f2e0e9c49794610bd933964178e5d0e5a44a4672854726c93396417872d2252339428d813924c239749e9c38b09ba0e9c23f83ad155a2f445e593d317b553561d38ce328f144a6672851b027204d441792610e56157c3799128a99f1b342f65129834e073c0b6912909493396417872b19c94d961d383ad155a2f445e58bdb295e2f3a672d479105e498439684f3299e39741d38ce399c61b6c9b24ce399ca337c6718cef19da52be26494d2a6cb0eb45569365295e2f42a69c4692895533ea67882ea9a3120c25254cf89ee1cb424190df094a533607b84e4a4c30cec1e686f5073a069ca6682b524c24ecaa66c3cd06760e7455782ff28fe14cc2ce54cb85e60ad2a64c4f3298d2abe19d83cd0dea2abc1c154c783de1672a62c33b28fe0f3437a94c3873a3c34368512d825e44b410252618d9e1b2c1e69261073920be0d7882ea98310848b254bd8a8e166aa5ac3410bae1b4289dc4690d7520be89d882ea89715e4a4e907aa6431b7ca254dfb899213146fd513ba27610842028e5d155a443c2bd83a7075a2f2c5e48469098a123c99085a8a95f11a45e5546f898a41da89dd13b28de397286dc6d50af6436c380546fa8de231455694af221d36362bf8d8ca95f15ec1d383ad17962f5ca50c469292551be25285ed0d9652d2a30c6cb0bae17548bf851aa5c342fc30a4dfd8ba237f289dc1af259a11fa81ec4ed0b064d142b24fc78b061c3a72ec3ad074e2f4a6fed4490c2a0c0c34e4dc589da40f2455c6ef06760e7449c81a7035622aa6cfc33b079a0e725c9c3f30901201e403880e954b0144058422f8e6a08bca30847e880305b42a1422fa8de10041178731227510063968fc7045e3714a37822f0e62100472e8b930c7237f2200d4af28c22a9411793e308ce1b54200945922fa0d04153839d076652846cf857b25c152be1178aaca8df5184a5781c9084208bca429459285d51860d78fc7845e50ba70fcfd31fba1c347ed422f8e6208ba617c57b1c3d22ae1c18ecb070a) (ReplayFast.packedGroup 6 0x18bc5a850f785ee0f6a87ac735014943be37c8610a18f18dc59e5075a0e61d3267ec6df0dc233f2839c73301493e7e36f858309da4e043874e9b89b20362740d3f7211d0296052907297bf1aac8b14bb98dee1b444b2c5db12c9159e2c18566814b02945e64ba78836146a5cec6df02a23c54863852691571bdc4b440a5814a52e44554aaf874e0eb4571456790ba20342b340a597be22ac83a80a50a922e9c5d089e904022e745578bb90daa15ec8bb4b9d974215244f48201173a420443188270b5616c42bd8bb91746132c74d4ba791560ea47cf40a597be22ac05286d50af63e7c1d48e81174d21b636a886ca0eb2f7c45590750752201c61f5075900e2ea2557c549155d2f7e5ef81af221d2f7e0d78bde9c9b393464f4aaf955e4d9427985332989029645580a520ea18dc1d68b0ea0eb18dc579502782ea0e3a5f7cbef075a320a7f1c3350dc220fa5edc57b16c645e487c40a597b6029487a80a517b60ea47f14c17874e305a7f1c3ad18893c268c084ce9d371cb4a6448ab91563a6c1d488ab1e113a6ea3c8bb69d034b949c34e7d844e0b7c74d4e5d8db63f8a5edcbdb074e22ac052872d267d2f6e72e872d24720eb43178bda9cbb22ac8134c7598ea4e12729c0cb1036162a6bfc6df09da160c9c0871298db0e9c6544c158156074a5e6ce5d1d0122ae4558e5d17992fe69d48c151ca52f661d38d7e979b22ac7404bbba66e1c4a540cbbb075a2a025ddd41f177122ae0528dfb0e6222ac5ec873117f122ae45583a7179922ae455854d17752f363198ade9777468445581af177627ac5e88ba10a8e2f3409490ef0ff61ef45b14bbb8c660eb456f48ab8e6206bc8d08bbb11562fe61d394c897e30ea45fc48ab87522fc483a88ab074e2ea25ddcbbb17b343dc6254bbb9b1a2eec5e78bd1249a2f625ddcd8d17760eb46368e7d249b1b7c8c4866d25f12eee1d68c4091571b7c8c4881310ee3c548ba870f076619b44558bba937726ec2d54bf18af62fc2521c57b0afe290a6c6c57b1b19468639588a4a2270e9c6de510d8482275a87bc3ad17b543ce07c81d2a1d300840158144a1cb303c24150e1a5be422e9fb864ca0ef01b406c5073814a37ea6b3cc5b074e359a772d07320ed123e234848e9bf737ec7728c44a0ef52dc61c5075874e2eaa839c3a720e52ab65568e7c9bf70ea48794c7d97960eb461d4c758f7a20aa5d9d28b08a12e965fb83a91b3523be181940c910b17b402d824e814b06bc0524825a1161c02403c6d925cd02965d980a48e9f13f455946b9900e41ea287d49d0ac90296052850e8ca313f436840a59bf63a043a788850e62209420e8dfb014a19445d38c7d18a631fc6418c7511de30f4265866d062a15ec93086b90d5919463a78731104a10146fd8bdf1bf613ac28587fb0f7a2d8c328474f8e9e37ec5d2474f9bf602943a74f1fa616435a3a7ce8117be1d3c6348f1ea0e70ea45d150438816131487b91849ed715fca224bb38e562eca71fc4ed0af243926fdcbb3075a0e9c3988bdb179218fc5714d7d89921ab2548c66d291520964428825152217b260cc05b222610aa60ac66b1c9121264248bd3062e2ba2424c31506262cd235cc84b109220dc843870f0e2a1ae49a44bb3835e143a400c4fb25c11ffe09490ee8e0b0c0c13b450f8a1e1c1405287ff176620046388c631902327c6338cc090031c1428780a50ffe2ecc60a8bdf174a3c7c275840b10024614234880327863062634c4eb08161314400918508d21ff46fd9308982b1c14052874e976731a462c8c15195631dc5d98c9498cf13ac6334801881613144004c678816131423488018a16123c3f588009767102c36d910d23091ffe2878705014a1ffc6cf872d1afa15dc6338e8117be13ac5d988230b52307ca644c6798ce314c63a8c7d20ea31da3ffc7050a1e38fc74087ff18e233246318c9f198211a420584c5274232f6978848e8fff2f7c3ff880f0ca239f45d2846927411ffe42f87ff230a101438086d50dae231465e4e3f814a319c6418c5318ea31f463b84690af641ca6bed47f05fe35f2603c16510c12f965f28629180d37f6275908e9afb38fc15a880b804200bc21547058a1e1c141d683a7155a2f2c5e48bd108d2102c4054c858ba24d7a5b1c4eb278125865b186290c562d12447c06912c2006c0d1888e9523175c38fc5d520cd1c160528a908d7b0e9c6b2450f8a1e1c140d788851afa107438f86f30d961b342eb85d10d7a3214390839c8e3f1c7c3a6d47921c11c7e0d787050a1e1cb44428d7d083a37f47b584050de617bc127874d0452430438f84e70c224f3c285880310c61c041d386db0dae33aa7b5c0a51ed52d8e6e8864116c53dae548874e9bfb2abc7b58165072135f60d788850bda17cc2eb824e99cb02ac8d04885804602ac21294d08e9b464412785ad86820e72287c7050e6e410c20e81ab084a06bc0d3859f0e9a143c05283890df633942d6474d901222642f745ad880a17ac12790c109ce14ac30a874d21c21d3c2d686d50dae32f23a7cba7075230f23a6d479152216b436a86d7074e37022d6c74d0e01143e3828737208610742128dfd034e06bc20280a5039216b444286bd0d921b1436986fb073a17bc1ed91bf076608f417b86b7097a1274287874f1afa406e6318cbb0c5a2c326bec70110b6421c92686410c56))))) (q (q (q (ReplayFast.packedGroup 6 0x218c84388271e2a441c1db8a03199e3354666820128c13e3680c8ffd20b63c0c8318f8d050a52062fd80371ee551e605792e3014638d2a37cd29077e33c2707cd071c1e3ebaa30c4c50b61514e727944b8e6a1582710c57f1c414f0e2d38e0e9c9f01540518e4f05aa0c8c9e1841f0bde175ca0488c180362302a04c031034a03626d5cdab0cee36a29f0c5a9098a3e52727d3c30aa2028c16680af25c638d626f86b69c1f393c70784691c694f0e02a80af085617542f74ced99da19dc6754a8995120e8469286771a452a265448c48a783418c3869048989f0e846275381839a04640d1531f851a0a0476a52e3a5ea439c8a9c6b105a9439e17f8cb705753e9627f811921ce150c3698e6b073e21cc9718b2892b71bec27f833f0da1164e2c9873112b539ae3888fa50e1d2c6658b857b1631256e2c98689117e0aa4152935f0ba639ac35885ed0bde016c167827922a52306460895b0c56257a8a9c51903a6245c0f181bf004a036410783910e162bd6873839f074e2bd2873d3c115ed39ae2c987350d1222fc15482a526be174c2f685ef262e0b3c8734d4d9a9a36ba702c62915f129365268b9b1c0a18b47354a4d949a43c61d38c650c822c3a105c1d3041606fa873c27900b610ac1f8938f21aa10142ab8561037e033c10581ef03d635148aa81d30a860e2409186d30e163a6481acb0d203b0e9c59f4e998e023a644b048619d12167c2cd81f310c13e96a4583b719aa15ec6694f198df6442a70ac0af094536de0b283789ab3158498f85569a9b3284a294a4d9b9637043148d708b27174c2c985ee94130ed45044a43948629342c18a4494a32944525c57914953526801943b1dd531361a291c28fab01943ea4c3580b2051255dcabb074e0e7c61a4abb95763132670cd19077e338266dc3b9076e336a6a2c16b263934ee6a28d4b1a8235348218d389943368c2bd8dae942b380c2628e14927f285462749218dc2522c1dc835492370edc49045938b26174c650891b0dd624fa08bc115022e1b4267ec11f21cd332e36a8cfc99434d7c7d24c6f833e074a4a3c33f06f524fe09087b8922f42bc10780888f73047c36847b3841e525a2c9c8bf26be4e3c12682a91236164c018806700d650d437586f9071222e4385d3a120060a2c77545938ba64d7c45f82a50cb64e3c167891b0bda10142fa823d0cd2191c01483f1083a0fd420f8947127e1824a0691c3069e0dac1ad836f0b261ccc12682bd0f664f0c48b81c10a8615d42ac81bf02ea033c0f190af0e163c641498d588f671ee43d98af916162c0c57b8af509960edc82447b3849a1ecc48bc1ef037e16842b1851d0a9a022448b8293206611c481a49179dfa11c477d47b998de32b46638c1f206d1ece12681c1057a150c2ba8559194206fc0ba8917019e42bc38545938ba64d7c33488bf054a196c11e938f059e246c2f68029083a0fd449f8609281a470c1b7835b06d60ccc1a7841f07e209344a38ccb0b261cda385d03720663d34775845910b1164e11e81c1057a08340e9812326ee05d41a683a10f661ee484388650e1650242ba85771a76164c341870f0dbe3522385c0cf03de42bc38590371e9a3bac23288588e173c646ac8293126a2cac5948f5b0e163d426accefd1df63c0477b8ea31d66024425980650a420b8c8a94ccba79e4e046389037206a12247a64c6f961e313c18b8cc6922f31046378317122d3286a258ca0927f107c1fa83f10052185436986eb0df21bdc6db8557041a074c49f8575024615dc66590f11ab124fe6db8029041a074c0918ccb1ab20e843d987b9210e219438787110e1624fa6accdb7074234ee69d8d5b0c7635624a3c94709ba16e42ba4f1f920200c24a3c4dd09c2033ca04493f9c9a3e7c6a4491b917e0a9434f491796062c2c57f8afd183e3c7a487c90f1ce9239ea408cc891c7345468e8d172086346245fd35f0ba619942f685ef07e6016c125901d0d121cc4473847b28ca238c1d388be9177245c45d862b123522fe4a388bf0c5624fa473c6b127bd238e471839f11cd40762e985ef049617b402d866507e64074a3093e10e6e51e4a3750f1a1e21c3aa3cc5d30dd650d4368811f006151be2e986650bda17bc02d824b28c20fcc34f80d528cb06b4018546187e611ec9ef82f9065e033407f803102264d0a6bdd0431af5514e6bc8da31b12410c6b74c6f993a32a46308c7f28a631ba620cc431872310461d8c3d28a715ec821544b995a31946398c83259a410aa0fc06901a60f641bc5409841a036405193faa7c70be4197501da6be1cd43998fa59b6e52ac80e863d278536de9f18db70c7a3e9457b53e398660e7c62553e18d8e140c01880d5286a1a7a9e1c3a727830e8458f53a9874e2cf29d0c28905263b52665c3a1069a0cd41d38ccaa6bf06bc9af85d3055619949f0847aa70b31bc2628c6097b70ee45ed5381989a331418b8b0ca6cb514c664535f8ba60aac3328661015e47f49ef847505b20be4358824b065e0334833534989da15aa99bc39d034e46fa985c0a305ad4c2639286d0a5cf36941d38ca0a5cb0bcc1955075814a1cd483a92e524cb18bc93252e58c5e0eb4a6452658c6e2bba475c3ad11d5493637b8610a4730e9c5e451a1874e52da46dc01b11b545e6163893498eb31d4847517781a2033c1ed510f8b96193287cc6350c6e) (q (ReplayFast.packedGroup 6 0x410c5af48eba2021d1443188270b562de433b8b7a8b2f2cd42bd8b3282cf1cd40b343378daa440442d90870e220ecc1c1833711d5059e0b3947100aa165c210851313162dac9da80cd019e03d435b86892982093c015822d037e2fb64558ccd25ed262e2cb841f0842059ca38805501460b444c58e3497cb1be45dbc70f0da12cae66d946e963b344c7378e171c7211a47d7498ba8e2028c347824b1202502244ec3d51c1e3e544c5889d186d262e840864116392276431882707425184639459782ce155c37b85d1131651c402a8597049e00ac1168229253214ac30a459782ce51c42ab86f70ba2262c02a80af0146092c215931707e2183c30a86690d1e09dc06c889d0aee165c5958d3b26ca0e7c6a64b2b8e8a43c46c58da51ae235ec6d841678e6a059a58fc0d50d4123ae36a87010e8a217442d85770ffa421c955871119c246146b1864116650cde36a87010e8a216c2bb9087255639aa0b3c167057a2dac02a88eb08424ed407a86b70cd222fc2e988610bde505412784f5066e4302369cb2d074e2be219bc467057a0cdc3a686d3080a024c380885d10b61fa48438711163e0edc594c3a126e12c7e58f86410c5634ca571c03700f523ae0b382bd00aa101499688eb01ea02d4193841d01aa0bd417b8ae3049e0af459583370e9a1b544b0870110ba1ff48c283a907463472475c167057a2dac35b8055265a218445f80b5083a23ac19b8bb7057a01541278229045a4cb43348f0f16562f945f683890e162ca25f6cbc117d70c14a4f4be5880a3c3c36a870110ba216c3fe90870e220ecc5e083891cd62584385918516652ede2268bb69657155c5e192aa96530e8c5944b23963a2cac1da8b40963f12545914b11963e2c4458941a5834a3b1ca1d8fe897c730f41d08d1897bb0dfc5d1c11d0da12e0606880cf07b1236e480870e866f0af4452416780aa059c5b5833701ea02d41938421083a035417c82f505ee1cd446d4ae195c219045c048db889a3c3c571824f045a2e8c2ab8bc10712236c5e18bc5178f4f048304bc588b2515a5e1c52917892e8e91c8ba29783155c603856095c73c3c2f788090d9a1b1457183890ac204c49c04ae382320e0a248c6fb272d0cde0b38b6b0d6e19a439a833708ce4cb424d93f9282a17bc27a8055080a093c116822921823c3c57186d309220e243858ae5170318a4576449195c64fcc2484ae395c22f8a248c0930e02217442d87e9210e236c3a28711170212445e04ae1980a18b457848db97ca302a19bc16711b62dac39a86b700aa3c3c43088bf016a108420e833717863aec1c4870b15c20e7c5714bc58a6243025e1c44d0e6a2ede2f788090d961b1447393890aad239e0f781ad0b3d21862e98665232217ba19bc8db0cd2015420288610bde093c8c8920f045a2edc2ab92ab0df61b442738a4d066e1b544b087010e8a21743fe88e7230a2fd25dbc1ef135e168437d90c090c3015436586cd0baa175c22680311a7a35640d6886097372f741cf8bc697030edc5b7c3a117411c3e19e870e96db01ac06a941e96d701548f04b69978619dc5e24b478a7214b436848e78af6142c5f54337981230145e38bb717da173436e83370d8522fe06886a0834b4c7c6a4416782ce0b3c2f581a5265a530445cc8bf0cc1227621583f11ab11c3e19f8030834b059c16792430bd60b4412580a3015e0154387841f034a41fc06a889d111f1a8435b41a58e6a223c2af873500aa04e426f8735199a3c3c35b8d3d034a1c2c45c93810061069669e86690aea11447878389031e067c1a788e7034a2d1c2c1857f1bba38c43168b6e968f2db45b58b470c522da25b6cb6d05260a2476f8edd1d3e3b4474584ad01de02440ef810905be459a5b6cb6d201240147e185a708b2375a5b6c28b1de23bbc7508e8d0bf604247b841a59a7a11447878905127e2db401881a5241a2dd45c0829305123b5c1f18eac97032e04145944120124f0c8034b819dde14847504b75874e324a473c8e716da1d145b98f9f16d52db65b68b8091cf239c80582931dc12db65b68b9b100e2dd2473c28905163bd2447c549072201547878519111e15d426f83911e1e1adc334844d11ce34f438588b900624d547d24b1f87720efc58f4d3d860609e2676d01720b241847808f8b05165202447c5310da2073408f888f00611c3e0b382d10e6a092c05180af262e1c3c2ab48258daa2092666c59b03521682387c4df0e1e1ada38ac3a718c91c3e334805508560fc486a84051e1e239c38785751ab20f5475d8389068a470c36985390e2a33343808d4d19b640bc80690471dee3ea4822809103be4632666c85d10b61ff48438e6b0e22310467083a1230a347238ad04b0e8a336c6a6470f8cd215dc3a2870f199a379c723862d16fd1c3e38787150dba35541db8dbe8e8b1b543a24ccd999a33b2697c06324ed33b66a083a118e1333643b882727c1239e49f83a711cd2266a4c8cac892315fc69784911a79059e39a94790d6a393c2af94790646514c20f8055014613cc66685ef0d8a175c44c8031089a150c0b380d8999b15dca29851d28f20c8c72792f5015e4b8c78785190a5e14cc29883910bde1b342eb827906fe0f547c68a4d1e2a333459d8ced0cee0efc6914ccd999a336a78ad0451fe641248068f831dee17dc14280431ee5333636a870110b6) (ReplayFast.packedGroup 6 0x1f240e99185175607dc5e583e6981b059c125824d07120cec37d9281035e2f4a5f6c399180d2f4e39a85ed0356175458c4bd182ce4d7c39a8175057a052c0e082d9277a17bc2f986cd0baa1014215804f035e0e646038389105e2cec4b0870110ba216c3fe9087230a29345e5c59707720e9c6094bb1874e0e7c1dc8c0c880713f42014bab92c246142cb4b3b9ea2403477b828b1269165e59d8d9d0b2e520a5cfc33b1e3114e629c87b303452dbea4f8c0691c731041d08d1f1a3a15ec4714b6985b20b6c2f883230bae174c15d46518df61942556c2d905b60c8c15d4a8d8b264c424a5c39f173d247648e8eb312963a3a0b3c73502cd255e4ab83a72035255e6b78dbf0c5a2cfa0b3c167114921861d08d4287eb107c27b851a82cf059c1fa88c528e217442028421084e33444429191049e009c49094c110c213d45f648618e9a029443083a92202216c8438d1b076e0e848838bad0af62eaa430d10110ba02944308b6e92431a2433043f58e9a0fd4490486190c22ab463e83ad18ad0fd63a685d302ce0fd43a1c4210bd90fd693183f507521d0a430c7e910c2255c3f483a118762a3461c48619a2e347c5468d148e87059c4978743084e052c2e985ef23223384330868b0d5e1ac40d480d910c2074c0828139011121868808863104e07dc5d88f9528c231f23a1c42710c22da40d7874296df218c4138bcb17922f4c5b784c50b5215ec0d78bd096d30ac48be4ae18dee4e5a455c1e7170208720b3c1670e990cde81093d51fdd059e4528167014a2b8446294710ba2306420e842519a22214127802704522da46a486690aae101437b88ab0c2a14f419b4b69a8e230644628425049e08a4013888519a210742e8948510022da2570c16712430fd405283a9127d0fd657083f512412f063878d4a82cf059c2e98cf30bde17b49f48885084a125c23b824f23221adc11486690d1235341d9839d149a0ecc20291010daa1d1442d90871aaa2f047354d55a20221743fe8597230a25826a6c825114934960ca839096df2dbc5de4d1b874e2e7a605c3a11a35254e0918e9882cf34940528167074e0e7c1d48b9e82cf059c0a58953118a51c42e8841d084a093c1148d490d66128ca3888c5084a093c11485d10d622ca2400c6c710012da645585569653184c926920292a73494052893f96524a8a3ddc6b50945059e69280a5226a052c60c87bb02ce4c5c49f81f712a615d42bb88a52202218c41385ab1799254e1d3839f18162f3249fc0a503a6044c0df85750aee229488086d50e8a216c8438713076e2da20b3cd2518321eec0529135029624fc8808863104e4c5c4a981f702ce15d42bb87450b5636aa0b3c167127d254e052893f03a6044c0df85750aee254a6a5c4fb27e135269268c469a830bcc17c86609a4b34942e986b10d6a17bc3308ce5232134ee2e994710d124e3c3304d258ba61ac49f493109833231460c9470922f013c48b4d19819e137a681c1eb02dd33ce2e985ef10c233b602d85ec962f44044b0885d10b61ff48439185291633cc3208b1692170ee44854ce1a3221d0a2cbcd630c82165a66dc0411ec12216366822d1109334e0f5811902d9334601592d4999b1ef49824c9387e600c2634c4810baa0fcc2f84c639a960efc6814c4382ae30de0078828984f04240ab47438ba619943a1847a984b0bf415d4c0b984e30a46118c691849223e1ff847a87630dfc1bd81f102dd052e39a814b0be6464c1d8888f12bf174c45c488f87620b4412580a3015e014c4af814b118a17b436585d50a3604d444743b180a60ec2604ccdb1932095c6e14c059ade0e9c6314a0b94160e9c4fa4bf5819e168a5bfc37b031e0e0a5bdc1651e324c6c55ac30104f11a8618286a092bf2ad4029895f0763052c1d8824e96e7356c1da8d1296d30ea45b44b1f87721c34669938719a1262e23c931087030e041bc495f8e6a257c2eb898b01522c7c5b5c1ad1e3d223e01884df01aa223a58fc95f1316175c054814b118a155c473c44d0d8a1b2c58c88e727112c66a6e8030956b052c2f94a89835203624c5c5d512bf052c2f649578742310a4a9ca890e89059e62083a11a32345468f8d1d1a4a319c68b414b80aa059c39a814b0842107c4a9895512ae02945b593b50d122ad24abd4710e6a028c16782d11c6a1a3c99b81a701b21be4a1a49558d9250d493049538296107c21081670e6a01544a980a5035e11ec430495382ce4d7c051814b083e108439a805512a60b3c1688e3512aa0e7499b83c90d41255658f926092a7059c9af80a30296107c21087350bde1b3436285d709be255416a839d0646069c93583db04f2254c1bf4955859a0a8c447495380aa0e442a481af2812006c4ab895f12a6201c4aa414b82ce1cd4996814b28e2262c16780a515cb1a24988498b8ba251c4996873500aa490c05280af0146092c168842b262e38d41f892ff0d1e4cdc13b930092432b8457243f58c562f820a5c1670e6a052c052932d00aa21820a5c0af0e6a028c26f816700aa02bc21587350baa17bc16882cf16e600bc9af86b70cd234f40a591c3266e1bec2ab414b835e0ccc364833b00aa10ac1fa83f11e1e155c2b0851d149a1c2c4c581cf0346052c2998ced163224842cb4b7387120cec8e183630739262e2b0855703ee06242a1857711d62d4c5b28b7f16e6))) (q (ReplayFast.packedGroup 6 0x2da23cfcf2b1e4a1e7c7944e6b805a10b2626c02f005a3132733c2df0641393e07e808a95a701342f6825495732b4c4e682011571391e11882fb04ed38d607d82f5065d340e08c8d029c67012c0a24e3181f20872710c3f908a12b6696d84411583004c00c91a293a7274c6d88a1b03f62b024e9c9d315b207e452d49d3840207f44e94e0f89761a1a6dbc30304f936ae07391b500f9369625484d09b3b176c22486149b1717643084d7b88f215d26adc05b1925355624c932e9aa316549554d4d85c23a9a6a1c2af0546029269dc1e3258d347607791e89a37017c8dd4897890e225a670c2fb01b1326625883ef087d31f608c8f1c98df077c9124857913e4b0442b4c6381fa16cc26f4c578cb63ee2620c5d30cc130ee395838c9833039c03e4c0d8bb225021aac6df06aa45d2293cc0d070513c608484f10a4d23ee7d988fb1e01304e32d847c981b0ecc4364c098a42405a5f6c6cd0d8a0dfa5e9ced50bfe3bea5e8c52112ad2f2e19d92f2976f50b48804bb180da01ac03486f902961b341c14bab92820aac54a4b738d620b6a5b7c60b1a79157601e855c96db12ac7c74b6985ca3df2526c17714992cee05784a4935307d44d44a87874e2a1a4c8c0e113212c7e06f8f46963b0bc48cf44bf80c612fa58cc06122952c5e0ec92b6954703dc93f4a8d80c251da526c1d7184d280e230803b00f525863cc875700f2001c134495782f63e3c22d90c310a2005c00292ae89af135c344847c92a7013487f493f80b210aa497c2f92725246e068869c922f035c34e490b82d20dfa482c70f092123ae2ea841f0bd9239e36686c506f9230630486d082cf0edc501415f8aea07bc06c414b8df2185200dc1670296006c0af88c108422da4125824d094e17b435a86cb0baa174c16b851b254245fa460c421094e135c252935f113b2254117415f8e6a23ac0b3815f28e2092c00d88c50296227428c81d303c608748d783250d6e239c16b489d8296059c00d815f118a109ca38824b118223ac20f85d1113a2db445cc6f920fe2eda44ec9010036059c0a5813903a6057ca38824b118a109c20f8031035a227434787b2913b006c2a4859b02be23140b3814b0272074c48b947111824d4c47583d5041e07dc0ba841f057a070471a8d3b223222e49c78b3b120a227458e4905962224143208f94920b302463148eb82ce057ca38824b00362314213841f11c5164e09c8c6e82bf24040b3814b02be164c5b4824b0036093483f851b026a00c42ea85ec8b271cd42c948c1872204e463783908b27006c0af88c102ce052c20f88bb084e00c40d688eb05ae0b6c1f38a8d0b26424c35b48eb82ce107c21388bb064a0c8ca0448e39202419a45dc5d7049617ba0afc167118222ec0af85f29177059c460801b0296107c21388bb05b2092c83348bb854e419a0e4cfdf11ce184200dc1670296006c46294710ba2092c45d841d0392238c16b88e70d6e125c6a48ae51fbd239e344868f0575238e0e4801b118a22ec20e8167029634ec3dd88b9a8e2092c12688b900da519486641c98036231445d841d02ce51c4125824d0ba2052c39a935f0392128c3578d4900d6419a45dc01b0ba24fa457288c502ce51c4126842b07e2092c0a588bb0e6a0f9c45c82d691772314a38824d08560fc42e8931704961cd497f88b905ae0a8c13b8e670c2922e635a86b1154521960d684828f9303446a8471f83c606fa00dc01b2895165e0e9811326ed14e619f81be87bb32647108e3282bf092c126871f0bd9006e00d895682632dcc6e54029874e320200dd2410052006c0b3814b07ba093412581310b2e0b5c950815f094a17b42ea94652919057e014801b07ba059c12581310296165c16b82bb01a2455417e92a1277a1cd41268175057a0704202841d0062057c4758379035a14e459d45978052052c965814b02ce00a400d83dd0e6a092c126841d080a4edc043832302ea0af40e088eb293e36dc59d893f0a7206b40188905077222ea29cc82f0e02217449f880d149a2c5c1db8b1e8263059c125824d0ba622e415285ed083a240401881310f664d0a1eec1670296165a00dc7350aae052c0b3935f0e6a006c0e484a48037059c0a587350a72092c126935f02ea0af40e0841d0f920b5c9de8865173e0f748338067120a24bc00d890b167521961c4833b17d91f2639a86b51c2a072644a81c88a730b642f785f3054e17540d58425035e2c62014c02924810f9e9c782bb01a20bfc71a40298e6a052c0b383e70f92165c125824d02ea0af40e080290bda1b3436285d50a720b5c1918087276e219488583d51676238c0d68031120a24bc00d891a91c729345d888e290cb2dbc1c44539a54200c40d688e68053052c0b383e70f92165c125824d080a4354215802910ca0b5c1918087276e23aca4f8db7105e0d1494089530a7123aea2a8c6e90cb4e3c15d90e701a238d23e4c597049a174c45c82a50bda4fa49c7842b151a4c4401486af03521ecc06c81d3032e04122cbc2d90bde32dc2e98aac87cf1cd42ab81af02ce2f44126824b17a62f44606816726be1cd415e814b080a06bc1f382d7277a2e7c417840502ea0704380885d10b61ff484389611d32461409181d3269e07dc48b8b3b0e1629342cb8b170e1a23aa1f3c307276e2e7c4b08a4d105e440474c885d10b6219409187fd210e) (q (ReplayFast.packedGroup 6 0xc48e18f30a9433cb41b28f20a93b03bc22987f30d563692a4cc1db03ae3ce47909497823252360c69198a5574aac796548783e605baa42d4090111520e07c937f1ce2515c146803928c952061488039259d51e601782350466282485f547785ee079c441546f8c2e3caaa32c0e900f9518607786ab09a9515e22d84531ce247fc7985455857e0a0418e545386ca3cb2a07d40f215d512e7668f24a88306343c9543b86be3cb2a1ac3ed253a3cc291ac08f246950b69a78f28a4030a041438f251ce2507c9008f36a83f4fc47388d0b1e5950260d08f2ca7e303bc177828708b63c129f0cf3122cb125c8b253d581d6076c15b49af935e3ca48a4879d0f8e1a04323864b1e6a3d962b890cc935f07d403382fd26da0e6407c89af1e46075c790854125524d4c1ba8ceb1db90ade35385f905120b849ea808f00223ca47b2826907320bf415e879d056e1f1c3238680a7ab0b8403191a322c6088411382bd269a3ca29e4d1551ce14f0e79b85f505c244bc03783070ed212ac25784ad1e663cec79c806d237a3c8c08292591e5e267479093c18a82480a897c003002244ba8dec5f503d201b43058f2705c20a248de92c901b23cdc07c8e7108ca3dbc9dfc09109521da2943c7271e9d46f63058f2705120b842fa82ff0d1e3ca40478227234642c479b84a91edf406c79a4213890a3dbc79781dd1e4231f4109871d11293dbe05d80c503aa1c9c91d86a107b21a8c323865b0726134479492870fe12da69de8f2888130a34792419b85ca1aa407784ab00ca11649df840916d20a4c144828f1ce23cb47938f250336450c7918f2f03b24f049ab83e900260fbc3b991bd1e6a1f1c2428f6f0c8e11f29e0d3bf08122da41478f25052639c4796819b1e460a2479391431e5e076435480ef05ca0c7c15e84ab00ca1f648ae881d22be3dbc047864712723ca2204c40905260a241478e711e5a3c9c792819b22863c8c1f18f2e88134efc17286a901de10229dfc45905ca12ac3d587a70f6245743ee87f926ae3dbc68e83e907de191c242847d1e694e8e0c78f2ca72f3c4c79d53898116355e0c58f2c9aa71a943538f371e560bdc42a4d0f8bfe0fac25c84469a1706848b64ceb8146074a610cbbd07460ea46104cd999d6355c1da8d0e99af342c6dc83b51aa52cae5958ce9077e3482595c3b9076e335a50dcceb07720edc66c4a098a6a14ac3684a078a7614fc888416782ce282450d416782ce281a098cb2b02614e068408d0a99cf339c1df8d1ea2d303948b44a41940229029b8c70f2635422e276908a977b0e9c1d683a117794dbea318ef89f334dbc7cc848b1e6d4dbe24684871e69485607492151b494d960bd815aa66f2dbc305802f08a14cbe011844ca4ef023c93b4b05874e2c1253acb37075629d298fc0dd277d4c0602c81469b4b121c6d252e3874e316a96ad18109a13f9e1c8931a9f7b0fcc2174ec385d64dba6c5c6891b152b2e8a78a8d1543005c21f4a9995320a2c1428ec695333fa41488ed4940b07b41ce49cd939a2b2c0948a9882cf059c5024a01a74628045504ead910a09424efced31d8527064ef89c09d573ef41458eaa99ab0a441428eac94e70edc1dc8cd493bf277c10081fb14d9277e59a81f914e527064ef89d903fa2702769c1a11c9d3b1608f81b89d873b4c7f38ec31da63f9c76252cb81fa46da95bcaf714fe2cda769c28f05220a147694ec385123b0a957cd69074e3172955c0fb2547068404552a18aaa15342cd5299a7d210a2949c021005e10ba93fc4f32965422e234908b0ac949de1748b18a4d71b24366860e9f533f4c0bd8fa8880f117420352418e620cba7f3c28b05260a447f35025a04a3d52757c6c91d5d48fe79285e71e6148e6017802d0689234621088d126293a2e7458574a46f029c16c82db054e040ca5f8030a4570bdc0f680d8a44b04e49a1520fa3c60a9c67151e3836e00c28f0c02d0556490c0db847aa053109c81451bb855621f48dac2d901ea02ca8d4c5d704964c528cfc3050cc1464e8c58844a297452c640517f81f24e2a8bec10903be055a8a5c41118e1328e2b890ba82b304240ac426b84460a0c1354bad9606328c1208bac97f7016c91b842e85430a84a588bfaa25b478c64c5121893203dc270510b874e2862883c75100f143c624e92d0a1d7077461350e781fe0b6a6c7cc87074e363a833c0e9140529461158d5a9487290c5288a5a9cdf03bc73750478bb21982821c5d90d22198280dc52f2405402e1d38a0ea0130dec1bf81f117ba4fcc0b74f8d88663e32803c0212455241648280308de31bc43488610a00b13ec4474fc381ce03ac0778ebc9f67169c1034faf80be039c16f80ca9d3f3a641468e9e9f4b15ec3414f8f8212075c8964f8da1ae13a48754f8b89da4f22490c5d91241370634492b89a470bb41364ceb9b82348c1df8cea9e0b12e47824f8381ba01f27bec2ff05753d8634e923f0d3d3d4685f8f47804642ba4d9c9b30c473d1c7a88b870c462e0a7a8c61d0c5e2e327a3c62b0c6e18f472b4e618c72398274cc0391d313c6614980809e2b00e403d4ef5860a1a723d6c78d0f593bc614389609ddf00d404b4edda7660aca76bc57128253b460f6839925253a9e2b181ba9d430fdc2164e9fa3520c6a74cc28d00f13a3601a807a9cd7007c7354e8b83de06e2737c2e52242) (ReplayFast.packedGroup 6 0x111c2fa93bc8f3f39c479788d31e761e7c14891f91e491e7e3cf88d31e7639c40728f2f03aa017c9dd834f22323c9401c8db71c8e01e43058f290eaa3ccca6084b71d3d4eee4698f3b1ce203940ea93bb1e4a00e403c875103de1dec79c93650a3a148499b8f32a777234c79d8e711e5e47e6a8a93bb1e651e7e4698f3b1ce2039479781d501ae3cac17183e3052630dc1a791f122ae1c243e287af257a47e41908393057a1a8c785869f0d3a182c3238f330f3e4eeea898e9f83de3ce261bce7105263cbc1f182e301ca3b3479280391d3e0af415f8f290462423483e82b51e6617d432d92cf1e69234e73880e51e5e075406b950f03de3ce438688d31e561a9c14991f110d60d3c3d58ecd0eaa3a6479248d39ce203940f78f390976543c79781d501ae034c02f88d305223c9479682291d9a544c9db834f06ce0d6c79986050da204849b18f31234a4eec61b875091a73ce425d88d3069e44647929145a28a2c76723808f1e51234e7978f390e1a12ec07281d5019e035c8ab881d163a0cbc2fa872d276e234c8a28f24a3e303941f1829323e20f12a8ac0d70c164ebaa89c0e503aa033c06b845d0a4212dc3ea895705e20b8c1748f371e763cac79486b305960caaa88c6a70641543e178950d83da3cbaa85c34f04ed542602f82ef0bf2468c4148007220d541e0748d1aaa0739c4a80d4092279009e1188f2904523c9428e802f004e0bac79d823324b23ce42908f330c161142119c2eb1e760b7c795828304655206a4085f51b6d53fe0f88172a90302f4a7f8f2b2232520479254ff85be54120c7c2e3031d53f616f818f9e56040c8ea4153869e01bc03284ab01d253fc3a887550fa244fc0a9818f1e422424793835f277a3cbca7e8f289213117414585fb121153fe22d80e902ea3c640408f151e560a2c7928f27045244641b294ff1e41054e0ba84ab1ce203a42fa92a51e62116c0328847238211140098009002e3cd403d87510eb61dec89f87f92a06063c79085212a023ce40a988292a0e13442428ed6aa0f1a9479d8f131e5e4a5c1748f272a0b391c7945503869e5404790836506c23c9c797828b1a4554060ba815503ae067c79154ff81d20bd422c806b02ea12ac1a7835f06ce0d6c13c8f2f0bea07749528f3129fe3c9478a87510fa21dec423801702a953fe0ee936300b6093c08382cb24ee3ca2a7ec1dd298153ee0d0913ca9f303fc84a54f780d60dbc36891c3023a41fc28254f589520fb423650979e8e425aa79c19d011553c623194ef889a0fc479854b78bea53bc79b82fb1e520bd479583031e76018416e93b1103a52dc3538684a96f035c384870d296e3ce2a77c2fb1e52023c17a8f2b06063cec03082dd01ae03bc25786a90ee61f1c34086850c961c243868f351e7215c42d1526d9e761aa425780ef0bea0b7428e926d1e4201840ee94991e4e0bec79493b1103a1a143869162a933077403083531222457c8b38797002a09ba488c00f00222442a0fc6a901de0b7418082fd1e4e3ca4a0f92011e4a45248649454a4db112493653c9811e089c1a894231e4a0a1c9e452bf8d524afa9e0cf3b097212ec79991638a5e3ce27b9c1d703b23c841b88f2e8507023c3058f3300ca036c06780d1050639c407e80f929ba3cdc7918f2b09561aac16f82bf051e52648b14283844a08f43058f330bea036c01c845d052201f496787510ea61d6479a916f05061e443d78f2b05be0afc9ac8249063a191c91f86ab07e63cdc24b847c8507040c79b8283095612bc799860b1e750a0e07f8f2302063cdc06d80cf0ef61f4401c85f5011e0a0c7998f73108e147400b93c1018a0ba41758f2f1e76180c30494e31e4205ec29081551e720d3c78954e386e205cc5d1c11b17454f0602f914510523c840ec8f2f06e24d4a141c0ff1e46040c79b80db0072017c047860b1e760bac23291451052519479081db29c617d411e87510eb244fc41982831e4e182c79d829108ca1a9432192d3247d0a0e11282e7050609a28e8c1031e6e12a425584ad1e6a3ccc9e08f38846703ec73880ff1e46040c79b80db01a253bc793823329e209e2119c0db01f639c40818f3701fe3c8ca778f2701a24744799823304f1474607f8f2301f639c40bd81d7011e017c0818f3701b6033c22d89570a423c5428e8f390ea21d6c3aa88290ff253041758f2f1e7648ec39386a323a21682119c0db01f639c40818f3701fe3c8ca778f27046608d40178a0908a153c625484ab095a3cd47998f39140e3882a77c08f02f6075c173828320da4514a35834f095a12bc79793971e7153b60ba817b29d705b479051eb85be0afc8f5829aa9d30c04015811f29d21b4424886f704fd53a601583010c0650ec13f54e78fa250ec846907d1e6617d4a72c45d0889538e2a08f38a14f12b485354e18df20dac30286d0a2873cb48a18f24a9bf00541344c438fe61fbc8a88c42a9bb019ca6dc0fb01b153663518328a9af116c2d98f36a9a70e4ca64c1c1037153160ec82e31051530604782e922bd52fe0c38f2ca97b02fc06384ab095212b42578f331e6a3ce479d8e21125e46f479551df85c20b9c79591df1e5152e639394b78b661682a58c0bf018e4dfc07f84ab095212b42578f2b1e663cd479c8f3b237a3882a57cf2d06ca3c9a9b1d1c326c552ae0358e9900f23c9401982290076)))) (q (q (ReplayFast.packedGroup 6 0x14749698f3297a33c9c1708f2b01860b74a6e8e7105da3cbc0128f5f1e46477c79b82e71e520bbc79d80c9017a00b401582bb0cb20f4c981833f09221c9c61d86911e7204742288f2117a23cca8efc0c323bd5026a7e82e71e4d30ee39286590da122061b082dd18762202853c1db214d1ed619e87b521b14ede25784b91e6e215479951f18e123c8c0eb834f1e56030c037817b020a3cb41af8f2f031e47c29c4c17b03ae041c00294c9231d4cde0ee875500c212fca608f290ea21f44007801710520bb41718f271e564aac73893bd0bea182c4238f3296d3077403084bf02f647349c487510eaa1f443bd936502aa14740078017219a3cec99b8f330956211ca6085f516d14e2625f929788ca01ea8e6c1dd00c212fc0018009000a00e40aa8f250f0a45449db87db0bea211c799860b1e76433625782f122bd30661438c189f33030c17c94dc912f0b8407581d7044609a43ca879922561f3440d88971e7212b4a0585a7246a02447948f350cb6480c866851d0ac6162a44bc52f20363ba485f8f351e620fa444b4f47860a019c06194da9d530be406c4e9f83121ea2546ca8d087d3a7691783f907e23cc474e8f3709423e6422f940914393a7691780fd1e8d269606182dd05ca5374795453b86a626946914163850a0a2479280871e55034e8958e8481873a7c0b18e7101a63cdc25f91cd1e6614ec79381d5019e12b474e8175271644f47928023089a17d4061835128dd3a760b18e71019e3a749c48f209d3b034c79b84ad02c639c479e8f23097e4734799853b1e4e07b479782ed06a63a742fa844f0862147479a80911f6d058e0b180d308ca3cda0b1c0d31e6e058c2548f35095a3ce48e6901b1e65058e0b18e712812058ca844e9d8a763c9c0698f37097e0bb48e68f3329321474a8f40c381a63cdc25f91cd1e6614ec793809101863cd41fc81eb03da3c8479794990ed3147485f416383c63c8c0698f37097e14ec79381630006003c0f581ed1e423cbc0bd8e9d252d058e0698f37097e058c29d8f2703aa0a2c7548768a5471fe42674b6f8a6e3c8225fc0e901da2dba0b1c5f5254639c479e8f23239a3ccc29d8f27019e113422784310046147479a913d012205d40b18f21097e5432951c5f5239a3ccc29d8f2703aa4a8c226843107e23cd4798809100760a2c68d52a38a763aa479351cd8a763c9c8e68f2103e23cbc17680d31e6e079479180ed254639c422d84ab2a220a2c39d55118a7617ec79352a3a39a3c840c692a2a777114c92a51cda7764732a84ce712547033c04551cd81a63cdc0f18f23095603b44ab8e71019e4a8c79640d381a639c4769ced31e59034e06980e52a25135e35984e481a7135c29d8f27051607540698f330bf6117456c8ea985da5432069c53b1e4e0a2c7548f3909ae0754a888f350122034ca848f2f1eee1e5c8e68f2106bb14dc85f802d06ba3cb28e6c2ed06a6453413385f5002a4734227550983ce07c4791817b1e41034ea888f35012214ec793828b1d523ce426b81d501a6542479d9515234a46ac03c8f311e4a00cc00392d307e2427437b852b0bea180436891a3284649841738f2b271e3ca2a8ac0910a763c9c3aa8f772a1954461fc853b1e4e0a2c06b84312406112c2fa95111e6200ec231807d0ea244fc8a48f292a2a433427d81b52a3b4ecc15d55158bb2196c3085511a40610c424b8d1924ba15142ec929889af14ec793828b019e02fc7b78f3b1d523ce425b84b31e663cd41fc951108c610c479884971a32135c2705511817e3aa479c84b71e6654443a884b31e6a0fe403e803300763cc4901849706623462754c53b1e4e07540f981f503d23c847548f2eaa2344fc3bd80c90a763c9ca8885f504d209b400a81eb1e420d4c79781e703ea3c8c79c8851096614749018f34aa2302fc29d8f2703aa07b479795111e7207cc0f48f211d533aa47915511896647e62188f349aaf03ac0738b6f9e463cf4738479f85ca544229dc1eb0f3e033c29d8f332a4247e229dd51d16de3cec06b947904f24aac37c86051e561a9c7968f3b05ca3cf4791834f1aae07541af835b1e5e4a2c36883e310d61e9c3df83c50e1a3ce429d90bea3f354741a78f3d1e462dbc79d8f2125563cac07591f92a0350ec7974b6f9e42355c067950116de5484a8a8e70aa03033c01095010f3f544c7908e7102f607b43cf551f819e3d42a8ec0d704ee033c01095009aaf033c06b951f1e42548ca8e952504ee00846ab913caa4b547ca505523aa3e3c8406780d702ea548c738913d0042514c13b5523aa3e3c8406b8f2d2a360d94766551faa3e39c4a8a951caa3f033ca8f552182ea022aa8fd2ab1e560a3ca7dcf2d1e4a0134a7d551d9ce2035c1488f251e5a3b341b2835f1e421e7ca894b6f81ae09e45b78f3304ee0d3c2fa81d5019e5474a8f8e7108ba548479c84b728a63c84290950f218a056aa90c1f303ea07a4790879f1e45547e89e9417009a517491f89e0aa3b035c13b81611e4254742908f3903ea07a479194090f3d547606b827702c23c841a782790bea07540ad878521861f6c3ab94091ce2117403f80090885546e1488f24aa330fec28d55179e6617d42274f6f897212ec25a8f331ede3ce2a8ac17b2a27078c791550f8a4211128fcc1d505e212e48fc93bb8a423a7a8fcca8d1f6e023c469c0131e52) (q (ReplayFast.packedGroup 6 0x2440098f291e6a111c1cc85f51fbe09fc32e83730da1234e2fa82788f033cbc2c48f33020e0464790878118de1e143ed915101723c9c0ef852100c20a0c4ca91672982234a4cacd571e560bd4a37478181723c9ca948f2b1aae0d3c08c8f2103be16242bb8121005609ec13b8995296d02e608c8f210f020d4c05c8f2e8f033c5c79585891e663d1c79d85ff0f02046479081df0a420a0c083946f1222459a05cc0b91e463c5c79585891e663d1c79d85ff0f0204647908283020e007c061834f1e5a4d3c1ed8f290e56023c81380db01ca540a813c1df0a42409c8a740b99e2e3cac2c48f331e8e3cec2ff878102323c840ef85210506030c96d808f017224447949499069e3cbc1cc83d2a5b73c5c79585891e663d1c79d85ff25b61e062c48f3302323c8408382f305ee3ca479783530f0231ba96dc02525b612fc69d8f36a5b716247998f171e56046479081df0a420a0c08380c3229e05d44414f479e2e3cac08c8f2103be162479985210506041c06182f928de47cc8a791671e8e05d41a783531e463cbc07f83d3035608528f9c02d0056023c0488f2925b63cd27a3cf171e560be4a3781191e42077c2c48f330a420a0c083914f22ce05ec1a98e711e8e3cba78bc1191e42077c2c48f330a420a0c083801f1aae4f047388f3d1e4654ec79d91f31e2e453a8f9c02b011e02447948f3523e654fe32d8f7caa77355c08c8f2103be162479985210506548e2ff9201158147ce2c48f3302323c84083839307323cbc1a98c6f23e64af29e0cd5702323c840ef85891e6614841418287276317ec56052db8cb60aec0db848295834b6c5608446a45f342c738509b8b661672733c30112c350ec13b48558e4e2fd22c4c1191e4200b42c481df245e3ce22c4c5891e4e4f04738828b02323c8484d83531e5e0a0ca9185f512c24f047388e67069e030c9d88f2b10aa3cdc25f9485a46a50b29d8d52327621804303828312c217d49e08e7102323c8484d83531e5e399c1a7802d003e009401580c307a64e7c85f53b19aae258408c8f2121360d4c79782b71e75399e17b82fd1e563ca46ab8287246916269e08e7112c2548c84d834f02323c84030802b0c1645ec72382771e763cac79483010d4e355c1498f2f03ba16249d883b50f5e399a9e0c01f2909258600f89611ce24f047978f172a754f06a91909b02323c8401683531e4e182c9e0553b92c239c40168025018652c406c830527834f0485f54b181fa3a7479b84ad1e713c5e0ba808892c3548c84d834f02323c84016801f004a00ac061953b12c205ec7b78f231e763c5c30386011e4e0d4c797830501b20f4c9cf94b0aa77426c1a7802b018654ec068829305163caca9ed1d51e4d54ee13b828b1e4d258605f80c72a4617d408c8f210506041c01690bf0a3a055c86189611e4e54963059524aa733c4c79755379e5e4db4794525b82323c8401280c324b6040c79791d506a63c9aa98c03b097e48542688f35090a5012a97c3991e51485e0bd8f22a137007ca988f37242e426c7385217a42e3caca988f37005a42fc27f851d089a04647908107018614bc79c81df02ba430ca97953582ea05eca99c7a91e4554be6ab85f505063bc4a975217aa623cdc01690bf004a030c90b81031d524f02a98c02d217e458c25f802d089a17d485f84ff0a3a04647908283020e077c2569167122254be793811f17a154aea95807caa5b0a1c60c952b800e099a94bc28b225e453290bc1191e42041c016921705ea0bdc1798f271e5e3ca485f844d0a3a17d4a0087818f023a1290bc1191e420a0c08380250186036442a94dd01b603fc79b8e711e4605ec0eb81551632430c0018757252d162604781191e420a0c083802b018607742c48f2b242e3c9c17a91d529ba03fc7388f2302f654a458c93b71e76182c13c552985ea00aca85521782323c841a982270b123cac0ee808f00c20a0c083802d004a030c90b87a30f82457c14f83c70cf63cec17c8f9901b239c484cc0ff1e4605eca8691328b13046479081dd011e01841418107005a162479a95291e4e0d4c90b87c122be0f1c95e84a909661c247918f371e723c440d69098aa53047c0908bd12a451626090811f005a16247938bd10899162608c8f2103ba023c0308283020e00b41138353242e1e8c3e0915f053e0a6c1e083c70c8e0c447b291251e721e642c490c32801485e8a8879702ba485c7425527a2ce0d3c13d55259ede3ceaa91c02d0899548629b924eaa3f00eca775515aa1a3c9aa89c3611e5954467698f36aa1b030c144828b1e565426a6e8e70a9fb150422854c98e461b42a37c0250186036c06c540988a23cca7b8c56309052f46302860d0da10a0e16e802b17a209dca648f3b28de3ccc1418bd10192041c061834f067e53f42fa86030d222304248811d0a063c842d18f3918de3dc43c28f350fb6196ca878f2908b2502479b54fd97a20b74a6dc02b04f153265e882dd005609dc17894c91e5d51be5e8946f2a020cfc1418bd1005a0bc41748f3b1e52182c32c849108a15326a1d8bd0a8df2f4416e802b04ed0a0e5e882dd005609dc5e882831e760bc4a80428397a20b74012802b01860364a3782bb1e520ba479782790506450aa37c2dd004a2f44016801f005649840908f5f84f2230630188c097a33c9c17682e71e5e3ca41cc8bd09877) (ReplayFast.packedGroup 6 0x3c840308283004a3cf449794571ce23cac91480190fb21f6c895875b2a5a053404040198b123ccc1e28f2728ae009412c8f3b01723ce44978f2b04da3cf47388d4d0bea0464790828300c2086c069946f23e648a406180d9005a326421f8f35003215c4109847a84db096479d83c51e4e02e479c802504be3c8c79e892f1ce20a1c795425f81a6096479d91f328de086c2c48f3302323c841418107003e075c4ab8995229d096605c8f3901a651bc10d85891e66046479080250186096479591ed1e6e097c79189572a11097e06980b91e72009412f82598b123ccc1e28f270bfe02e479c80d328de086c08c8f21050600949008ac103ae3c8c79e92c91ce24fc479b40d384360f1479385891e660464790828304b2034c1368f3b0bfe526479782f705fa3cac7949201283e452479b879d0fb64e9c6878f3521263cc2069c21b078a3c9c05c8f390b123ccc08c8f21020e02ec25f8d571e6e3cac92d82f905e6057479d8f290f0617fc069426d84360f1479381191e420a0c083830505fe3cbc79481dd06a6479212cc21b078a3c9c05c8f3902323c8414181070ae23cd4048825904da3cec1828f2f03ba4722136c25901723ce42b88f350ac6086c1e28f270b123ccc08c8f21050617fca4c84711e5e192c17e8f2884b3086c05c8f3902323c8408380bb097e355c79b8f2b24b60be4179815d1e763ca43be87df0fa9086e1e28f2701723ce42c48f330186147410d84bf1aae51bc79b8f2b0b66496c17c82f30b3a3cec79485ff1d0a51b43ea421b8b123ccc08c8f210a3a0f1479380b91e72009412c81d703ba3c8c7978f3d250e39c479d821b25923cdc9f8825fa7263caa10dc5b701a242ec0d6821a84b30f1479385891e66097c797825905ee0bf41828f2b1e523cec04782270bfe4804a1142598a3a09648f9826d1e75096608c8f21078a3c9c12c8f2d069e097c79785891e6602e479c80610506030c3b9876b0f8e456c137843d04ba0d447958f131e764d3c1e983db1e520e4c384829b0d0a0af4a6c435186a20a1c9178f24887b0f147938283290909be1a785ff272d09662c48f330a3a0f1479382590eda3cec8f985fb04dd097e2c48f3302323c8428e83c51e4e0184141810706a609643b68f3b23e6457c3b58b190eaa1e5c0ba826f087610f412f898d2a561e04792425f82ea0f1479381191e420184083801f04be1cf4038886684df04647908283020e2c640ba806122be1e5c8ae83c51e4e1624799914d04de006411184411e4a01dc3c0d16d1ce11db612c83c51e4e02e479c85891e66046479080610506041c01285ff04da457c58c914d22ba1e5c0ba920104de3cac00c822323da11047928f3708b6434c738426d8b123ccc1e28f270bfe19a405c8f39005a0094061808f012223f47948f350ae2120c06c8bf50cba50a212cc3c51e4e02e479c85891e6600b40618259011e02447948f3505fe15c42418f3b0b4619742ff942911f9096612c8f2b01a20f1479381191e4201841418107003e457c58c879702ea09b479d82ff1e524494143913d1ce109b62c48f33050617fc900826c84b30f1479385891e660464790806105060be41798f3b1e5217fc04782591d090f1605c8f3902323c84030828301861db417d830105ea0c0c7948f2f1e563cec04781dd1aae1dcc3f287d5078a3c8c3c0851d0b6e16723c0c3c51e463cf473887810bea046479080610eda0bd47958d5705060bec794808f06023cbc0ee915f22ba1624a728f32878b1db405c8f3905f63ca41818f3b011e0a0c17a8f2b1aae0464790806106023cbc0ee87730fca1f5441487870ee21f148af9151020e007c06183e3078a453c428899582ea219e0448e708f0302e479c876d05f63ca41818f3b011e0a0c17a8f2b1aae0464790806106023cbc0ee87730fca1f5441487870ee21f14083802b01861e0479183e32a4e0f160ee851d0b3a168c2d28709041205441e247d58b123ccc2b1857110ce3cd23c0c76d05f63ca4047828305ea3cac6ab81191e4201841808f2f03ba1dcc3f283031e7602e479c85891e661e0428e85b7194642ec79a856310cd1e063b682f51e56355c08c8f2106023cbc0ee82fb1e52023c14181070056549a3b6c0b91e72048408f81191e420a0c08380250056030ca37876d0f023cec46091f304fe03641a7916703ba3cbc39394e917ea06dc1ec47818eda1e042c48f3302323c84083802b0faa39c422d94db0bea11143eb90c304ee0d3ca0095008edb1e0405c8f390b123ccc08c8f21050600ac28e876d029e265479d87d51ce205ec79185b719463cd44698748932b048408f802b1ebd1db63c0946f0242047c08c8f210506041c015876d1ce23cf479181d70faa3cec46091f304fe0d3c58c47d58b12066e79992ab03363caa3b6c1191e4214743c0946f0506041c01587d50eda0774797802b12c11f562c48f3308b602e479c802d018602440018f3500f615c423d875b0b3a12143fc85a5099d1e0605c8f3928de04647908283020e009401580c31e6e4b2479180d903ae03f4738817b0f0214742d9859d0ae23cd4048876c8f0302e479c85891e6604647908283020e453c3ea809108ae3cd47988571212502e601580b91e4e1e04180950b01723c9c3c0830102323c840ef85891e661484090811f0506041c0158c6f0f0a1f6ca379167011e))) (q (ReplayFast.packedGroup 6 0x3cf479182b71e4e17ec1e980d101b603ec07e950d1e563cdc43d82e10956116425fc7d528ce2b621e9c2b702c63cec03380c307a60a241fecea91e550a26793806701860364144819b1e6617ec0b18f3b1e7a3c8c17f83051e523cbc8a490c910d50f4e0cd8f33056e3c9c2fd81631e763cf4791806701861a8c1e98f2b051203641828f2f07c62ce21e9c16327c63cea15bc1631e763cf479183031b6e4ef469e93af1ee63ca40108f25215e023c0cd8f3300ca036c07d80fd1e563cdc16f82bf051e12ac5ef419b82c63cec15b819b1e4e51e469e419b82c63cec7cc8f2b033603f479b86ab097e3c941478f3d1e460ff43fb87af10d63cbc3f98797056e03446ab80c305c2088ca2a831d04ce3ca415e834f1e1a45dc1e9844f089a0e543a744bf856e058c79d8f991e56066c07e8f370d5603446ab8f3d1e4601349d78f2700c60b8414483fd0fee1ebc4b08f2103ae10c422780891e6a14740ba84a918850ff615b81631e763e64795819b01fa3cdc3558d5707830f0422642b782c63cec7cc8f2b033603f479b86ab1aae019c00c85f50c163c9c1708289056e1eac3d887970ff209a411082231e4a013401883c187e20fe47988f3508be369215bc2b71e52058c79d8f991e56182c793828905c217d40cd80fd1e6e1aac6ab8f3d1e46258418e8f21057a0f0444b8f24878301348c842b782c63cec7cc8f2b0c163c9c14482e10bea066c07e8f370d56355c79e8f2322921e5c3d5945512c23c94790804d03ae48d404481752961066e0b18f3b1f323cac79e8f2300ce030c06c82dd06060bfc1828f271e523cbc1448227033617d413487970f563a4ca7d419b9e7a3c8c0b18f3b060a3cbc0ec82ff1e52023c7cc8f2b06063c9c144806305ba355c0cd8f370d5621ac3d587a70f2e20a489284a9095a0d4c79a8f391e420fe4a7e416382c617dc79985f91e4e17d415b80d128f209e215bc1630bea17dc84b8f3283ff0afc18e419b81fa425a0b1c1632a21062e172915e82c7066c03380190316058c7958289051e3c9c792804d045200c41f883fd15a5058e0c580c301f647540b18f268317030c0c58f2703fe3cac07d91d483ff062c79394791e7a3c8c7338f2f03b20f8c7698f37095e1a9c18386691e6e1adc46788cd1cdd062e4d28f3d1e46062c79c81db056e3cbc1e08f2b1aae1a9c0ff886a8783062c79c82b71e5e1c3479e8f2303b612ec4d28067018603ec8ed8f29229248d43cc879d097e206c3e38f370d0a383c351864b09ca3cd42d2929124050ade25d8f3d1e46030c9ea8f2b05ee53720c5c9a51e7a3c8c061818b018e07647978d53135d062e4d28f3d1e46062c7958d570d4e07fc4358f2f1ede0ada0ffc06300ce00643d587a70f2e4b64134941b1e6a088479283f9009a00c20c5c9a500ce030c07d91db29ba3ca417b91491e5e1e643e1881b03fe0d4c7968f2103160d420ffd1490f321f0c3ca87df01f6006406183c103fe21a41e341ffa2921e548ad82271e7a3c8c1db829f0cf648d40ff8e9c8783006406183c110d30e4c0df85630ae23cd425a943510d11db63b681b892c33cf4791801910d63cbc796818b22e121ee17084ab08b217eca3087f322ba1e5c92348678a663ce23ecc5371e651f5679e8f230032169ca468f388f8312ac22992128f3f076c7914781818616448ea476d87264af21bbc6571ee60d3c7958d570032030ca1d8f2f07c60ddc796836506ce0d6c79094ab27124ee21bbc6571ee60d3c6ab801907260cec95e87c10f8a1d548ab94ab06ee3c8232bc17b2941164676080ff1e46040c79b85899e5a0d3c1b2835f1e422da4797453b897a0a1c1708d570bea4efc9e18f3488e3174c2f8443d81223cd21e2c3e516590ef60c4816e850703947918283033e3cb2141c4bf1e6e030c072953284b339c40728f231aae3cac25f8f3701b60be417a82f31e763c9c79485f9051645243ce87db05063ccc12c83ef07d63cd4798849710f50a0e7388d571e560bd4793828b05f23cec2fc82f31e5245243cc881b0f860bdc79780e51e460a0ca5f83518032030c0b7816d0a3a15041a78f39237216441c9829b8ac606fa141c0e51e4612fc79b80c31e420a0c0ba87a88507355c79582f51e4e0bdc797835305160be479d85f905e63ca48a4913f0ea21e6486180bb0a76055428e800500fe118c137d2d31e6109b617a896084bf0b6c9a6425988ba4d5a10dc0c300d6338479487590f5e1d443ee805f01b2475418183011e563cec7978d5705261a9c25a92d90f3e0ef476140bf83b64e9205ccf231ce205ec05f80c7019202e40358f2704363cbc1458f13069e44ca10dc0bf018e01ac79380d504275434a3540b9818602e4069c2f90efd02e67918e711e56009406180d901723c9c109821b23e216cc7918e71004a034a10dce71004a05ec61b40d38186034a109cf231ce202e479380c3004a1c9c2d980d38b42225479a84b11e66182c50382788173213c4ce834f2a71009618183051e4e26747974019805a1624799811f0242006425c84b7096212ac79d8f391e6a3cdc2b884830cae1b4439185b31129006608c8f210506041c01280c301723ce410d80d304b23cec8f980d900323cdc9bf91ed01fa3c8c7958e7102f63c1a00cc01904be3c8a00cc26d01a6096479d91f301723ce4a37821b078a3c9c2c48f330232) (q (ReplayFast.packedGroup 6 0x3ccc11385f5089a0fa422782831e6a3cec061806d07fa0ffc9b68f290c960094236848509be110c79c81db0b8a3c8a221c5410b7651a214fc1d71e45089e1418f351e760a2479980c300da0ff41ff936d1e52192c10d8f27044e009406a82e1004e39c4143801922921e543ce915b0fbe1f1c14f868107261a8c2708485053611ba1fec2831e6a02441448f33004a01b406a821b1e4e0b840138e71050e355c0618443246a0ff4a9b444381aa086c79382e11aae0a0c79a8091004e39c402f802505123ccc14380c30bea42742278f31007614dc88f95351e410ff601280d504363c9c17080271ce20a1c6ab805f0032030c8d1914d000e0d3c1a9911f07fa3c821ffcf2f018607740f081d91e423ce4791854107a742c42dd88c285070a2479984310bea086c1448f3301aa0a0c79780251e4e0b846ab92030a3a52645b7428385123ccc1fc802500da035410d8f271aae030c9b68f29217e10c42fa93c90a6e406c79081df1e7100961ae8f2105123ccc03680d5004e39c40618f6f1e760f4c79c84ad09663cdc79a80d908620094347828287a73dbc79d835d1e42031c1448f3301aa355c0138ee90a5e3cc41e98f37017246f422743d3804e39c406382891e66035410d8f270952118479a853b1c410d76144835d1e650a2600c80c30512031c1ff83d30a3a0bee9d1816e829b0d3c00c80c302ea0534a754289804e39c406a8d5704363c9c17082870bf60a220a7c1750032030c28e814f05f50f4e1ff8069088612c425b8f3507a63ce2221c0d504363c9c17080271ce20a1c6ab93b087a70f4c79b80271ce2030c06c844308ae535c25f444381aa086c79382e1004e39c41438d571e0a3cec17f85fb1e5245243ce913f0fb61d44221800918310ffe1e98f3701aa086c79382e1004e39c41438d571e423cb41ff85f50cce3cec22e82890e8212dc79a8f39017216ec33d873b1e5e514492c473b850e0d4c6918799227e430c3a89401000a306233dc3d31e6e16ec28e8ca28ccf035410d8f271e420f4c79b82e11aae030c25c95230a3a148479c85b31db50ffe79080d504363c9c17080271ce20a1c6ab805f07fe3cec2ff84b92a4623f48d1914d1052001c0a8910687ff3c841e98f3701aa086c79382e1004e39c414385fb08ba23f46a68741231a3cd479c80b90b760ffc7949149227e1d4495d84bf9e62125c26f43ff8d5e3a421e9c0d504363c9c17080271ce20a1c6ab845b095617ec39d436980be20a48af8d1b24521d443cb80070102054413342fb82de3c8210dc36906063cec06a821b1e6e1aa418380271ce21adc149846516a1086e1b482fb1e520c0c79d80d51aae009c73882930d4e086c79287a103fe191c32587ab1e6a1d548b28299a5763cc210dc0d506d20c0c79d86a7004e39c414983011e5e0bec79482dd00d6355c00c82290436356c798846325762d441ff875907a61ebc435831d1e460af414c8b21045e43d478843ff96a224842188b4d0bee3cca1e9c0271ce20a4c8b28f3108c62d3a10dc22901aa009c738829306d20bec79483031e760b7403580191e6a192c10d92bb1e62016c01883f107ee3ccc333845d169d0da603580c301b107fe16f81fe81ab035479543518076118490a42b7892e1382141d1f51e450966723911905b1066e2c48f2282c7116ca324153a9da3c8a06ac0271ce203542fa83d301aa030c2fc85fb1e763ccc17c907681ab009c738819b00d63c9c14588cb004e39c40cd806b1e4e0a2c12c815300d23c8406a80271ce2030c0b1888682a71be4036806b1d5e01a41bf86131e66009c738815306d23cda12cc19b04b2035406183db0e5a0cba12cc0271ce201ac793828b00da3ccc03482831e4200640618f2f17620bb40ee828928d612ac0ba94ed2a663cda0cdc0271ce2030c0cd828b2a79066e0cd8f3b004e39c406182b707fe3c9c30982ef23b60364794825905ee023c8a48f2f0f321e5c89f87c310361d4425f808102ea0d4479081dd06a63dbc94b44bf804e39c42318f311dd23dbc7bb8f3887ff030c8ea43fd82ea05b215bc0271ce20adc1e9c7811e4d0c868888278856f066c79d80271ce2030c17791db01b23ca412c9149227e1d4415b8f3309720a2215bc0271ce253c40138e712a3e01f2144c45d0e75066e0618ea882c7220c90b40278186019c0b18f3b004e0ff4a88802702c63cec03380c30d560a2418180d8804f0adc2fa819b1e66058c79d80670032034407d80fd1e563cdc255845907a63c9c3048027051e3c94796804d1d9a08a41ad803111824d8c1f483ff1e62110479a915d2939009e15b81631e760f4c79386090c0603ec79580fd1e6e1aac0cd8f3308b212ac2fa8f3d1e46030c0138f210faa51843f987f722ba1ebc222886b0a3a538c797402787a63c9c07d8f2b01fa3cdc355819b1e66116425580db056e17d40328f3d1e46019c00c81d7064251843f987f70fde45743d784410f821114435801307de3cc479788291e6a013c0138c9286430adc0b18f3b07a63c9c30180fd1e6e03ec79580db0bea066c7998f3d1e46030c2d285a71e720c8416f82e31e523cbc72387271d120dac6a585a08643075c22c84ab00ca0c843e8882900261102190c6ab0f4e0f9419043d383363ccc07e8f3708b212ac07d8f2b01b6034415b85f51e7a3c8ca8682e1097e21ea15bc19b1e66) (ReplayFast.packedGroup 6 0x9c738805f1052447c3a88005007602048a78f3108b630ea0cdc02501a2543206ac06d1e42009406d80271ce23cbc0ee819b1e5603fc791817b01aa086c79340d580da3c840138e71004a066c79580ff1e46035488c8f25228a0a260138e712232546a0cdc0d5004e39c40cd828d050e0a2479282291e4d066e01280db004e39c402f806d1e423cbc0ee819b22be1e5c8a888290f0e1d4406a81531e620d84793835328d64534a96829905f617d4039801502c65004799851d24350d8606a80271ce20d8401c8f2507fb08a4012836981a209da1b0c0d500da3c8479781dd004e39c402f802501b6066c414875101a20064061911f29da3c8c9bf8ecd06d23c920a9c0271ce200ec0a9419b81aa3cbc0368f21004a03440668019011e024400180111e523cd40cd8f250456356c798828902a61d4489f82991d9a3c9a14cc35304cd0a2601280d1004e39c414382771e4d054e01280db004e39c400c80c3050601e49bf8152833703540368f211e5e009c738828d03363c9c1a988bc83372c7406ac06d1e423cbc0ee802501b603340138e7100320d3c06a8f270512023c048800f1e523cd411882991e62356c792819b1e6e4dfc0818f231e5605ec1b0419b8032023c794823101223cd401280cd1ab63c940078003069e01b47908027097a066c795810506d21d443bd94010a3a4b4c7998c6f1e720f1e2db8ca286d3009c738828d004a036c232807c86c305548988e9885330a240078003069e01b479081dd004a036c0138e7105323cac08180ff1e6e3c8c230817b277201ea14cc28901223cd40478f29001e0d3c0368f2103ba00940138e710032030c14c937f1e4605ec1f1815523061e0c0e087c50ed90a66183834f00da3c8401280db004e39c425e8461020a0a643bd815502ea3cb41ad836706c21d643ad87af0ff20a4c355946109a20c742d28485057a08647798f0b035e197444786d086c3009c95d8e708533009c738875125750a261a7806d1e42077401280db004e39c402f88290ea21e1c17d819b05120a6479542fb80da3c840ee802501b6009c738805f0032030c79b937f02063c8c79583e3162e534c8b4428980da3c840ee80271ce2009406d80cd0032066c7958f2d06b60d9c1378f2500720a342328d1a84df08a49b1419b804a009c73880ff033503560368f211e5e077401280db004e39c406a821b851651aa06ac34f00da3c8479781dd004a036c0138e7102f63c8c9bf80ff1e560a1c06a821b1e624b4c799845b06d2000c00892751831086e01d828308c2346c3a88011227e099a06ac0271ce200940368f2102f63c8c12d8f2f03ba036c00c80c30a3a1beca4c83830bea1b3c19d81bf01aa14bc9f640d5804e39c401280ff1e560a1c9bf806d1e42036c799931d08b60da42b8843c80db009406d80271ce2017c00c80c300da147406a810301fe3cdc79182890fa209bc10d94ed0cae3cb479383610a6e3cbc79981d905da116c75a426f804a474406a421b84363c9c0138e710516086c793806d05f605941a78289227e1efc01280d501fe3c8c0818f3701b6009c738805f04de222489287551e520ff41c995131e5e076469182ed219a0f1c2fa88291e761c2445f84a90cb63cd21fec21b1e4e0a2489f82fb069e44947948815004a035407f8f2302063cdc036851d01b6009c738938f1e4a41b44c691d1018a0bbc7978f3b17021c9c3848f3906bb169c2c742fb81aa01b401280271ce20d7479385910dee0bea1aec06d0fb20a243e8802501aa040c79b806d0a3a009c738845b095617ec22242fb85121f4401280d502063cdc036851d01a2009c73885910bea503429e8f3323a24de2144c02501aa01b40138e7105123c9c2c886f70a5a44448bd94af05131d440138e71051609be01280d501fe3c8c0818f3700da147406d80271ce214dc2998f331e72116c25581db0102089c0ba82ed1e5a220479740d580da1f6413787511e56086c79382e100da14742fd853301aa3ce2137c019018609bc9d1816c84df3cac10d8f2700da14741a7886705c2009c7388287004a12dc11381db1e464dfca2b81632a5a0024944879c844f009406d93b08437006406193a328a605b206ac4b70fa2009406d80271ce2017c222844708b6004c9bf879f105101b600c80c305f500961448f33004e39c406a821b1e4e0a1c012835d1e42077479780c300da077c79c92591e76089c79b86a926da3ca41fe82e11aae09bc3a88759227e1ebc8a4831d28aa17d415e8f25222a1142137c3fd044e3cdc1448f33004e39c406a821b1e4e0a1c141826e87fb00941448f3307fa3c840ef916287fb0a243ec4025844e3cdc01282891e66035410d8f2705c2009c73882871aae0ff4798803b08c2346c89780910bea47e21fec2891e660fc41fe8f29044e3cdc1448f3300da0354061844d26da036485f8f2f05fe49b21fec2271e6e00941448f3301aa086c79382e1004e39c41438d5700be023c91a915f0bea1d54a77828380761184a324227804a0a24799806d01aa086c79382e1004e39c41438d5700be030c11380d905fe3ca4047828322be48d43aa85f5257653ba141c22705123ccc03680c301b20c141ff422785123ccc03680271ce2035410d8f27050e355c06183fd07fe4db479482270bea4274798803b05061f843aa879700f2053489242838512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c9c0078005004a00640088f2b05be0b8c79480c31e5d004605c8f27000a01b4790802500223cbc0668f2904663c94114826c819b004479780b91e4e003c0128019018708c40604011804a040c79b80b91e4e00440368f21004e39c40078f2302f6001406480c501b60bc48e68f3b00f21d4499b932281834e74675934c81733cb40368f21004e39c40078f2302f6009406d80b91e4a46ac3a98791000a0b8479582ed1e5e030419482bd0446004401c824905de3cec061923f237e01b479080271ce2003c791817b004a036c05c8f2523561d4489f877b000a0bb479780c9018a0d3c1b1835902b609ac48491c30a3a17d4a0440c180da3c840138e71001e3c8c0bd802501b602e479291ab0eb61fe400282e71e520bb479782ef1e7603348ef8f3705c23cac06480c30d460c94786846510de135479c85a51e261c9c74485a106b2352a05cc00505da3cbc1708f2b05ce3ca41cc938e802300940689515001e3c8c00280271ce2030c0088f2f05c6063c7958f370b120a22007c005004a03fc79582e31e5e0b7c79482e51e760b8479380c900da3c840138e71000e3ccc007875129ce147429092871e71003e01280ff1e56001c799800505c63cbc1708f272906450a003c00505c63cbc16f8f2905ca3cec1708f2728764232002c025019a001c06a8f33001e00149bf94bd095a458a007c14f1e56009c7388287001e3c9a002c007004e053c012810501723cd479180d51e6601b47908e7101823c9c00287510ef644fc90184310a3a17d4a6f8850817301b47908027096a12cc05c40059e460304793806d1e42009c738817b029e0094795814d000e035479980db00f2054c0028f31213a4b4c2fa851d1de2430c42840c1829a0094068944b00da3c840138e7102f6053c795814d004a036c06880c31d321d443ac916f0f5e05547948e9301823cba0aac7590f5e1d443ee814f1e56053400380d51e66009406d907d211a17d479d86a7063a21ac15e8f2f22ee24e438486470cfd003e0a78f2b000e009c738800f0811053e0a68007018e01b4790802501b603440138e710186040c07f93b71e6e3c8c79d84ad029e05ec79c8f271e26084c797414d800e031c0368f21004a036c06880271ce20d3c0a68f272132001c1a7814d1e4e05542568f39097a03547998025019a009c082852f297905560368f21004a009c7388f3726fe040c791884f1e55053601280271ce20534792814f1e6e4dfc0818f231e560a341bb414f81aa3ccc25684af1e723cec3059350829b009406880d51e6608a4a92827881ab01b47908025004e12ac25c84b71e6e4dfc05ccf3b01723ce2007c229004a03440138e7104f2003c1498f2a801f009406880c302064edc79b8f3b0956182c799400781aa001c793800f002350ec0138e712236546a007c0071e4e035400781751e5a0d7c1c3400f80da3c84008829f00220ffc3ac87af0ea21f448b7806d1e42077c79c80d5000e3c9c007821b1e5600949bf814d06d60dcc0a78f3302aa3c940cd8f290462097a0cdc02501b64d640ff86470d461aa49ae8f3a82ab00949bf80d1019a0064114826f1e62234c3e0414f804a01b479081df1e724d449538bd0829b009400883ff0ea245bc06a80071e4e003c10d8f2b01a2030c9a78f292286030611291ea802303540038f27001e01b4790802501b6009c738805f223e001401c8b191e4a0d3c1fe400f80da3c8401280db01a2009c73880c3011e0304001800f1e5201e41cc87510ef648740aa40078186001c7928223004a034406a819b029e1d4489f8267069e00448b782991e5647aca164011800e3c94111819b029e1d4489f826701aa009406d80271ce2017c0a680111051053e0038f250446009c7388039033601b4790802501b601e403e817b1e5a3c8c9bf80ff0506058c7958f311e6610f4969909d0a3a17d4a11937d1221001e0cd806d1e42009406680271ce2006417d817b1e464dfc1b0875105063cc4003879d0f2e44ac3ed814f011e02447948a511e69053e0138e71004a01b4790817b1e464dfc1418f3101b6017c8af940b029e3ce47748f3308b6489c0b14007833600940368f21004e39c417d817b1e464dfc1b0875105063cc402d80070fde03fc79580db04d2099c2fa814d02a2089c79986ab0781001e0138e7105063cc401280cd00320884003803102c60fc4799436181aa009c738806d1e420bec0cd802501b6017c89f8011105205340ef91251e723ca41cc87211701004604780111e523a5413342fb85323cac0cd80d500da3c8401280d1004e39c406182fb06c2077c0eb8f391e464dfc1ff87510eb644fc3fc84431e664fc479d8f130e4e0d3c1ec91252a5d110e012806d1e42075c791937f03be3ce40cd80cd004e39c400c92a7087a110c79886ab2a61110e02d83f10062088486082690a7e17d490d443d804a01b479081d71e464dfc0ef8f39004e39c42308ee91e610ffe012806d1e42075c791937f03be3ce406d80271ce2280c0408f3128ae3ba4799436185323cac0cd806d1e42009406d80271ce2017c414915f223e34bc3a88797000e147404082690876545a17dc06d1e42009406d80271ce2023c0608f291d2a44ca14cc19b01aa01b4790802501b6009c73880ff1e46075c899834f0436023ca16421b80da3c8401280ff1e46075c0818f3701b6) (q (ReplayFast.packedGroup 6 0x14c12a4d0f9c7a389c2bf8e629a0314640a147198b6a033c29887190b4133fe2f082a90cc1338615582d699af2fe47254cd5895203b405f920a998707b41cb8ec4995b033c2724c87995a160c6434cc19d62390265fc57b0af2376a65ed0812112522a657c22f25ed0da61b490ae994f0bf48cf49cf84d2273c09589fc994712bc95f4c9b8bb2282203cc03701ca05f403c4c83865240da63dc08f05be457a63bc10309c931be4dd91dd1931317e1558c4098ab1b24366861098a302bca684c498dba15ec3894c4381f24552567cacf18ba19045834c3b958a18ac5374add81c62b72567c62b1c09290648882da940328045208acf024a320a61bc2a50cc5051e0168023028d30c66188637291d30c6a5d8b3698431a4c95c4c1984660c044274bdd8e1e2f723d6c0eb06361eb41044bdfa1aa4c025eec6fb22824dc25ecc0dd27892b7624484a902fd2b26564863515b92ec61d9837c96df1b3433342eda09240bc354904c85d30bb4174900096d3295c50b81fd139d09fe83e827f060631025abc3b710d92cae95493ec964336d41d38cb0963b2cac66b4aa79fa20e841d78aa69633046ca7f4b178d9a1b2436793b31fbe3df43084b098db61b5467f4ad999961b9c6894acd874e16aa560cd61074e315254ec583113107fe2bc84c503fd04ee1ee8e38826704cc09d8030953707d4a5c4a69896e543a528c1d726c928f636f9306940f023c7d74a0381ce3c624e6c4af1a3920063658800937712c4a1549b9890e53d2440c4651101135e08184d6935f12ac9dd42878dee0a1a4d2c0fb281d26760cb91b6932b0af4610498d83ca3a7a1dec1e507791bc62ec86f092c303747464957806a3e0a4a9c6f71b3901ae0358ce087ff072c1ff493983d6448a488c0f721e12426033895287cf08ac1f3415f89f6057a469c33f17b9233e1fc90789003140440048cd867a4362465c6351371230e1f89518917f37546f0857f1bb922864508c26912f03cc968477581e61dd2446c571298d222602b90fe910f481c2a4932c8ee30b04777422780c207743b8406980d208ac088805700620bf487181f125de0e54908822702dd220e02a83f3093610b2440c0390522519243dc571090521a617f865b25dd213e3638ea48fab078438693cc8f8f223482b479d827a04d44b24655860209f22d5c7c7197e1cb43ce8ca71892330c3ea8cc310d21e7465385ab109e1954660486998be21a4657884f204521a63ce8ca7189207f454d87c7197e213c0c548678dae1c02427c7310f8e32fa3ecc39b1a0249823eac57b193650bc1cf81af18611f1e584863f18bd1f163759449286651c41818ecc8f7f4ef41ce47b186761b423d5c2750d3908ee139823a8f431bd419d83cd28e51e7e901849e8f3b1cd465f8b090e6618f466047998e22437435647958c9a41f41ce478394de189c56247819f523bda3b6cfdd1f6a05ec7814381870205b23a0c23f048232c239dc5d90bba0aea350c6650cbe1a2e17f869e8ad314642b446818b8246ba33fc5d1296519ee07f821c8ccf0df41bf83010641195e7e28fa302f63b52326c30104fd18262348e810c9917162ca84fb261d163e03686108b130edc8ba453fa32e0942270d1fb0cc906562998d02828b117c29f401d860a07d439383d9035e06ac0e985a31d12065400e8545028a0c1439381f507b206bc744854b0b45065618281f50e4e0f640d78e89032a1cd491d4195a4b20c140fa872707b206bc7448f130b46074c1cc81ab067613842ec868927e619942c484751d36129c02c8c9304e608ec2c79377032a0414194935f085d166625589568b23075c102458f973e05122c4c47b0a96526a270c30503ea1c9c1ec81af1d121cd477a44bf897e13845ad456980b2526c217456781260b0419b4565a51642fa29fc48d0bce373229dc02b005e202c404842e8a73316c628841118a513865ab84bf08162d2a25fca6916ad12464e68491024e04ac4fd4491947a049463d446f80aa4922228c4b70a42111a221c2ab23c24d7c736443d8ede1a841ce4409822606ea1ffc11303c606ea1fec05101650f065aa86371be10dde2bd89ba86e716ac962856486c71994a0a82d886c30f7472a435f86be186c3128b4a86bf2d343188b82863b065c96542fb8e5a166a173c2ab05b10a161428eab05ce169c7f542e79fda0a2c767428599aa0a441428ee10b4e3b7a0b0c161067650f214fc68918190a6634580d88513108c28d42878bb61124307426f86b609cc248936284db16646a2426b805a008c09f426984d2049c0948a9c84d32b340928c7e84cf3ec47c481791dfd097e0f781be84930cec29c42338d8e1b3c1be42319a7a1982113c5df0ca1086e0f18216842711a49a2856883ff11a465e8f8a83374c44750865e831f01ac137418b8e5a006a0adc4ed0acd055623c865e82a72f6463b414f8dd6155a0a6c4671c29035600d8736819b07bc2d040c985561992061c3630e360f6a05cc4770cc901b636686c506f5009e25681e1105100961829394803305d40a1891c802303ac0c5400f81da49c2003c05519250016008834f01723c9c0368f21000a009400391191e4a08cca82400780220d3c05c8f2700da3c840138e71001e3c8c0bd80050192009406d8f2b020a0b9416f80071e763ca4799907d290217d43048f35254a509c9f040118172) (ReplayFast.packedGroup 6 0x1cb437f856102ca1be46c5861318aa0e0c0cf819918620bf44ef84bd0a563c641d394950b62436c0fe8a9293bf277c0f680d893bf2e0467580a485fb1bfc2b081650df231541c18f2b0332067c92685dd0c2614ac6a6872d01a20bdc1e482fd0d6e137c54383ab1592074c9ef90fb13be2d54629c63517152a1e37f85610332067c2ee910110ba20347998bb904aa277c62981ad150d314e1d38c53292a2d8c5804f33982a2a1a798c3ab15913cbe29b8eae975f0e9c5d74f2d8d9618142a14f2b8df2184c62a853706fd316e31b864125c5150639a8d4c8a7b2be431b8c5a8a4f15dc2a0852682971b2c29e814a9e534a346ac4f279112146a791cc230c6a30b278cc575045e527a629cc530c6a31e26a6cf190c5e1bfc7918d4c9e4b4b741c1458f8df20bdc17c858e9e470e9c99f4f2186760f3468183829e333c6459046978d2e036278cc63d0dfe4cfc1d38b369e2f0b8c0134f1387560ebc6224f1182220dfa469c8d307613c3646d89049e1715fc3a24f0591b61b42608c3a718213bce70a945900b63ef227ec4fd17713bc6054842c9ddf05dc7c74dd7917e15ec2c18dd686ab05441aa4b299c8e2ca2776c69301b134e669c83a5158d2f861d68be09bd718ac6f54b2b8b2a2caa770cee11dda12242438f529ddb41442468f569dc33d6482e848b20a53b7e7d38fa1051a3a8a626cc4d0859082e057820a8b27067c09c851b2686164c02a842c9dbb0b5416c8edb81ea0cba561d20703a5271e74089c692032b0c1d78c528a2f240428b4dcd92023732769c9011dd93b3e48091c49b3b24046ce4d6192023582482c90112091c3e480870e911324044444133920204ca5eec90117b91e76480879c9513240454447d992021f62270c90109c13b0e48093908a77240429d426f920209ba4b2c90112c92ee64808bb88533240414c40079202001a6adc9011ab5034e48080d2804b24040124eb592024dc2758c90124553aae480920e97cb24045f24ea99202478a752c90125f93a8648092369d3f24049cf4ce39202338a74ec901258d34ee4808d3a925f240449747b392021eca0afc90102bd324e4808c92978324045e04e9b92023a6a74cc90124c12026480880892d324044b44e9592024e4a749c90123b13a3648092d6841b24041064e85920249623bfc9010efd036648080d89d07240483f4e778e5a39da740c12b024e27d273bc72b15051d3e2ef874e9ce3104450e4e6f9a060df2733ce0f128139867308aab95560ebc61c4e61874e0eac5454d6f9ade0eac5634b2b8de62caa72cc6010a8539561008a229c972cec233856a9c8302bc16c4b4d8c6e18745a64bc9899241725dfcbbf07460e7c5e44bbf977e0ea468a40a1920206dc987847707321384331925909b602842514a9585562a5406440b7816e4f74028851a9c730e6423b80b90cc6176491d4d7ba61e06bc36584771da202e2018c9011ac235ec0184e27868604fa707c90123f538163488c0c8e3f1c7c0e941bd873206f26fbc90119c20aac06486630d9a28140694df19202321c1918325238a4d0a6f7c0ff212137b613990ee9bc304440b74ba3974605ba69fc3eb082534de7598f010b4e3bfa696c4ab087d325610085ae990f02bc16d40bb817601ea5d6c1db04092e3e28c8c3496a713d484146218da20e6c76e461f8c3e188472c86391bed188631686211bdd187e5a98b890c3e2e3a477c6cd0d921b3c30a88ef24d52b4e31a864116492b2e5658d2d099234da565c4c5099634fa4d2d3bd1d951c3ea5a939e8a2f045c28b88888c1b175c11485ee83431224422406783422b2c85f806701fa26740ce8acb217e06840338f0f010e1ad456940678c1a182c35b89a500ce03ec17a90af01b205840258f0f010e1534387945d033a074c7ff42a185422eb2621c49f13092e5e9668c8719292d0e5a18f5901de3d325a1c0e101c640da565cacb217d2b4e0e982db28f52b2e043870f28ba1534541ca8321f22d0c6f68641170d2a0e5418e011cc22e5a541ca83168618cc5a948b9a00a480a387c3f10e1e113215fc2bf1e851c3ea0b804f010e0fc41b48549217d0da6a38842e810f019c0268229215e0da406893af010e181456983f10e1e241485f408780ce01341148369215e03449d78acb0c06095456988b90df2310c043928106763e52685d2851871021e033804d04520da485780d1275e2b2c301808701fa095456986f9049e3c3c20e870f1b3a128c872865b05ad310e6858c429173107c45c4c4384523c3c02690af01fa03449d78acb049e2b4c033836922da1be43018de1188637c470282bd069e3f647d892c31eb138166218e0508b23f5a702c04d049e0af41a78f0f08b23eb49618f549be345b470281971be1381602690af01fa45b40cb8f889be311647c34de186de05946ce94f69aa735b41d38c609597013485780d1275e08a46a98368951b2b2c0098a8c849315c4124456d8ada223a124c249073a06fa66ac5a719a9377625c84449bb712bc17286a90d09192e32589b896131b645844dd58952122426791810135373683f851a920b194448245a38b4616726cec6d11ac3140c280803095a7013412a85d115a5168e39785a29aaf361c1d38c7e9aa708a473b82549a9b36d48638dc69a9712bc35484d49a7b077493b4d2f8ba6308661086a09a473a0c98085f09a3b))) (q (ReplayFast.packedGroup 6 0x1bfc396801b159219047304ac995922bdc536c3af14d92d06a3888c500b6174437b8b40968b006ca3d4b41a3863a7a582c64116092c5631a8e60960b2c146184af995f22d046184af9806618d431b8f9515f22c545a28b4f0b960ebc72e8a6f09d606bc5a44b4198b62c1259ec111290d0a1e2f58286964f10742f648cba77a232a583c0a7094529f66689115049e1414860411d823a0df253bc05300ae074a019c0330aa34f3c1d3855094ab1744a1983f125c115462a8863b14ed194678f8ea50ca100ce39680328dab16549f64257883e095a2a8ca770c822cf2288c55115f505966b0857480670594543851114aa151401985d10df223ac53e451182ca2c9c5838165164e190431e8c61006617440b28b271682190431e8dd3144e380c09486d50a212d0659380330ba217b4202863d02ca2d043208dd31bb22edc7014b418a962952288c70110ba1ff42f684050a212c9e0b28b27279d2cb69d48b0a964f0e9c53b863b16792c3e06b80cf0655232e4658278960f18f43158ae5a22632e2569c0d109c52a1e54386ff1cea2d443158df4950f190431d8629171929f6970827304ae17b253bcb2d0c7a35b212bc5d1084e095a52ac1652959277e48d84e482cb1cd40b247b5803e109c3da88eb0bda1b2c3628f2684634ef4118495b9d4a17b24a9cb35074e2c0a465c2f505a923066058c3e910b2ae40fc81fd14a90a1e28986d082cb059437f8287006520961d78a769013192416b47bf92221ada3dac5f30bde109c752450b8d9a142a3a2d16d282e17ca347c5f3083a2022285c8850bdd136e2bc8e48850f006c73086410c52142c53b426f89b603620b2c1650dfe00cc462947100b6174437c868f0aad059637f8033118a51c402d85d102ca158447584f317c905962a481650dfe00cc3a286f90ba22314a38805b0036202c94c842b262e2b944a9828708924bfc1f38275010e09bc6ac8bdf049e068c0f48e8d125e0b5a3a2c8c528e2016c20e88db0ba21be44ad8a09031e50ca347c8eb25c209cc12b468d873e18761d38c2c8b630cec2d8403380660f822d8c7bf180d164e59c83a7160d142e1d58b3888df11bc285454184660c8229cc4f30a85149e6608e2e8a172e2c3158e5a88df187431b8b9087c3232c5a688cb1bd62d2a1e0c0cf0b410dae53e83af161d0bf627a86d084af3a0c5f2419f87920f2c06c414ba63614b44604133874e2bfa033cb0f074e2d02019c06706763534019868d078219a40a540679a9a00cc34683c10cd2150417e80670df2142c3a2882508de0ecc27a88c116fd00ce2a082fd00ce30c46a6803306763154935836b06b6480c3968dc1162e03341e092f708de412c12b83b71a6a190459340338a82019c6a680330e5a0332019cd4d1862019c2a0872d0782142c0cf827300660bf437c85650c1e1b2c2ec85db0266146c293842312ca0f8461892f70366459435b8e93073e2b4c5df4527878211f497b83e188de2d5c1f0419f8df22dfc1d9819f10d9142e2a080670a1500ce6a6872d0a820bf403386f90bea1594309860f0f6a09d436585d90bb608bc657846f0a1604cc28d8033051225940d880d909b61adc8eb84a2806708bc735842d031e00cc02a804f0a4e417c82c8ffb1eb63c0406e8291259d149e6188ac90b260292285c6ff0abd139e7d8817b1dfd11be1e08dd70c8218d46178b7687bf0cec73742fd8dfe019c2a08556833f1cb4309861124061b2c2ba83a7172d066616a8d1d05ad04de24f846f0945019e03384f30df2353409b86690d1a0f043a285770332182c2a1836f118106666a68067026e19a434683c10dfe15241c8882507661be41bd8f2f06f104de0338d4d0a9206646a68067050e1bfc1c88f2b04ea04dc46d84f318622b247cb813d0a3601540e986811d9e03fc35b41378dfe0e4437c81370aee21b42998bb0826f353403382870e6a3cac139827509e61be409b935b26aa150c2ec8f1f06e2067c10c82fd1c3d067e7cb813d0a36015402d819f0e3e11f497b419f814a074ca7c82da826f18145044067826e15dc6a680670cd21a343a283c080cf353403381998e5a0f02033cc311592139c0b283df04ea0a1c0cc926b11b60d6c03385b0833304dc2bb886d076630c45ab86f909ce05941ef8273050e15041be852f033e06649ad85d90a16238c1f0450b8aee30c45ab83e1150e0292273c5410dfe15821efc1370df2184c62a85271cee0f0217ecc31138218dc3208e551bc504de6a6872d07820bf409b86690676052a1e0c50b0781052e6188825076e0f8209bcd4d05fa1a2434786690e5a150461886ff029609cc30586031ab2139c4828561175e4ac43d9813707bd142e3208c5287bf30c4880882510ba0edc3fe83df07c30e9c79143df9a9a069c05293431d2610a428583a707be0f8429c8fce8a17190431a84bf0a162d820a5cd4d05fa19a4396854118621be437f814b07060ecc4128bae8297052c79442fd8a8230c437c86ff050e15840b282fd04ea3cb4307852b00ce2f945e8835b159216c63d9813703450bf62a086ff0ac205946a6872d18621be46c58c5507060bf42d886b713be2b261d583a71cc2190453549df93be527a543c0a903a5277e1e58e93014916c6618854105fa1bfc2b08f2b0332067c0b286f918aa0e0c6a68d8b0e5a277c7988f2b2202218c4138d4d0a82) (q (ReplayFast.packedGroup 6 0x160c8454a2d8bb22f92511ca331476102c5114a1f945a287a288c5490a2108ee2ee823a87cf147456c43618bbe0d82178c2f107cd35ee07690a68dab1bcc36a45118aa614426b6c6f51e4102860508e391af5356607a8eb0943b0aac8dd8cd9143a007c01193251a9e1b347364d4f88f60322575d26515d618f45ff4d4d84862ed26a5d239181d3526466825682cb324c0b2466782d2199a62dcc5b119534d60718dd48577014415d4d2982ea505a690c5d3282619924d2c6f5079a26946cf4abd8d962af428d4b6f8d962dba5c8c427083e2e4268ec01f027a1c7a11dc33d0475150e27e8f1f0d9e11242a14947928e521c1bc427184e230fa63fd45b18fd345e07d82da86c70aac1b14d0789de02e41548f1f1ac24c3c08f94c899cf464c5ec47ad85c60f8c3d64cdfa08a412422d8ef699b346ec02a82e6999f1bdc74f4cc188ee1a8262dd3bd04e23b7215dcc5b07fa034415d4a4fa5ea059a450c1df11410ae66078b3a85670acc15c459d819e167251bca4f08d228da653c6cb0de639643944ca39af2370c2348da2957f1a5406c45a38e3a0552200c6f31aa2165420043a58b462afc1d28d2898f33a6c2514c75981e1292629c6c5194e527a56bc6cb0bbe10b428d4401a4ba1002554c41118e929ce80391c30bc5168e1d5839f15510ace15990e301ae1a542d18728946b198433185df08f528768dd805105cd058e51a8a1c807300e40b144e19e3e11e427041559c1e055478f43b5876a29cc6734a1998a628641008ad69817383c17e4a199432314c55f4a979fbe2a5a5cdc39d140a0f6a52cc5191815274652c89d087470e8c5cd4a43a5ee290a50fca1f1ce2288a605cc0b14510efe63c83bf0772345a63ccccf076e337a1d1c3a3075234a21dacd4f1b620ed46834c6d81a21a7a630c0871609316e8da82d49877199461d865e944f38345134c5383f607e46d74a5994b207f450c4c47910a284a1eed1871c6d0d8623a866482770f741b0813b0af238b22d7c4cb0b5d2ef623a924286a73ec48248353202923be22488ee96fb282430a44fd95c213f478f4b5d8bb249fa594c02d085d295e52b84c509962d7252bcb7d098e2d62513ce011b9e13246f346898d1237045948920943b289c50e84c9144128d651a8a57098e28c23ccc66d0f312e866238ed495e705e47d64af1977a2e8251ac4c5099628d2574cae90bf217ec82d4ae9a02217dc80c4ae795e22ba45738f0b15e5311e808845b202930fe34f866098770bfc1594c31a14a30be7078660945301642174a2593b628943158a28985b3fa47a282c32001302e016802302812f3e4ef8612917f375c45f8cbf1bd1001601b803500092ef673c8bbc9763039410447c78f8e2ec4a2f8efe978b108426e4bbf8a42416a5ded3ff1c052ede2628e12976350dc2298ef8975f416c2fd9018974f2ad41bf4ba19be637fa5cbcfb51f621aa47d34b919d4a236c9f94965a6c225945f24b8d990e3904179951c96d735442398b6a91a3234421091a9049a37324c4c4eb131246125bfcf0f1da92d5e2768d6296ab0ea44f44b53987e0eb45e74b51849617c25a7c1f91395165e0578597190d2d369a18b49990e37bc7204b4585b2529c16d49c3874e270a5a0c08b240e4fbc8794a8fa6962a3a593c3ab14d52b564689315157b04f409a8ea4956351646498e1494ff0e9c81f4a3f8756224a4e1c3ab1385273e53f92b704822e82134c9cf04d228fa545d2e91889271e74089c71515284661f83af1561272e55e820115a91afe4e586bf1422369a2c7c2f50b1d187e3628f2c87c30f8430f4b1981de352a56cc6d915b11dc606e877086bb12b41ae4aaf81da2aba2ccc0e50b312c262ee8dec837b07b40de432d85ee0cb257cc5d5164d2b7e1b68b1895a313dc5d34acf80be447a564c2e51945159e18385668a77008429d4ab781d65312007c1db001d0d760ed835c955f076c7d949cb956e272c1008ad0952f3df43094a2d881e103451643d187a20f3c06c4a1b955e2b7a4cacd8118f126262028e4a92ab31b46d6494b904a52a46254825873e4ff2346c68d1a420e8462248098cda28f23eac9bd25d626d23dfca0516a51ed67898a97156d1a0e0f691be8a4f30bc293463584520b5229eca1b19b110060d484fb035a100228bcbbd132a252c5d043e789761f520d8c0571e3d059e0b38a8707ce06c21b5c80905a906c61b5816703610dae0b38a8706d60f9e37f818b02ce0f821b5c167159e059c3208629104906c656783af1875059e56481b106d60f9c0b388bb0f6a23ac471416782ce30c41d3853c87cf059c7ca436b82ce39820d8cee502cf154439a8af90e5a190456486ff0c6a174400d88c528e222ec475902902ce25545a080330e5a2c2478f81b1036e1c0442d908707ce19a41b58683172e0e9c6c68b3487cf1cb43df83e71c8e311a1f3cce305ae0c8c1ed416795f218d437f803307121cb445d8ac90ba240a44758f1f1d061d0ca38801b0c820f9c0b38517217e00cc37f83890d621abc16b8f0f1609145e0198ac90e5a1bfc00d85d111d61d0ca3883e7118a145c3dfc2d10f7d145e16b82591a91059e1ea88eb28e223142e886f70a2e1b4408d85490e8a270410c8fd3123a2c440b34407880e2622582cbc51dfe117482b46358c6a2c1257ccaf90e5a1bfc5a24af98c6a37ea564c55115f2) (ReplayFast.packedGroup 6 0x119c23b8b7109da1a94287452597122d9c439885f21090dce5c38b7716ce15fc1b98ee716b50dce5bb8b670e562e2c2bf8b4b06e62d843988b87166e132c2748877104e32542d789e103ee4892274c809147a45d42c484e917090dce5a5872b17160dcc2928b8510ee20243988b8686e71cac5c5857f166e0dcc3fd9087147a45d42c484e98cd20ecc5d58b2486e702bc274933b21ae048c202934327d62cec0fb8b7108ce0dca5dfc6df0cda3f1a58ed065177e3ed24e3c131182a2c72480c9c712011b9637286dd1a253b262bf93209d7b15c423d43ad8ec60eb458f4eb9811e497a758ceb108ba116475e4eb19fca119475c49a993520072754cea306e23b5233cc67908d9336635284d0977b158c2cd45ffa4aa111482a85ff201d29fe53b824e940b04f474148ef91de13f24a0ce47188111c62e991fd01420aac4a08bbd19c63a649108a0514fe420c51643638ba64d7c155847106c602e466c4d4d84323dd2639c5d10dd64b847668303217e5122512cdff15b1278e6c58d4e84af1be412b833b25011af622d800487171af462c435986b20e2a1b3d23d08f60d9c4f187310d6e4fe42f6818b247a304c2f7805b19c641aa4f3c3bf18e5278e4f1923d144a06bc9c789e69a6309341258f1e944b278c91e8a25049a3aac8354a2593c6289489a8cd10371289651287350e5a225411785d327d10016002807a944b278c91e9447144a06bc755947a944b278c9c7923d13cf1ac4620847c93c748f497a847c871b05bc5e0816c86cf1cd4698926325ea016c1f994130ba64a6475891af09be13d407e8f29071a08a46ad811302323b346a68bc106ce4c621c6cd3113c61cb41c68d310ba6498c97a9413253213d479486ef0036016c1f98cb71d5241aa4f1c6af18810e36698926307e6174c97a9413253213d4794844b1d921cb41c687310df90e3669892630ba64bd4a09929909ea3ca43648d190e5a1bb400d838d005608ac1ce81b8871b34c42e9926325ea504c94c84f51e521bb437b84df020603f48d78d5b0a92044c08c838d0e16247451289e70c52278a794c6d12182047c6ad4d3188fa45946984c4581ca020247bc3a11a650c6e0bd90668503019404884b122bd07e6170828111ed03ae07582c70f3607e418d4bd59cf2074a55cc2a10402273e4e792b7188a08fc5ea4885a65e02220fdc175157222140fd8da8969f022c04480cf003e05b24e5c9cb03f62d3c6d641718a6e05c271ecdb515b607f471e479d80b601545a241f183e23782293c79d0a350f761ee85271c513c9e398818b04a13ade75b845508c63ae262fcde704a9123e2e5908f0c1220443f586a5091d1c3e279841f084e1c3a56cc0a10ba6317c15591fd06c2338c74c8305140a2b6484193088f83123485587c084e3038463d4231a77a09c41184f2382863dd2790c4a9090e456278cc0fd01e21282789c39726d12a863bd87d10a4212dc550821e93df00ec03d906701ca3f221eec52707b927ae78989ef13d53c4606b8f1093df0c5c18889ee9e270c4c1888a169e23033c1974b23854a0b62588cb1116453ade7f0845d1d6d396672c81d29e1719ec06b90ac9653007c5944f05981e11ea758c0d109bd3a7e25d84b920b13a06a0c8f7e9cf3044c719426b84d604fc46d8f10828b3efc79f8fd5028a3f6273ac1d31c63078c71848d38d8e234a738d011096e405a500c269140219c42484af18b361a6457888bf20c9279628a891c93ab27944ea831513b12dbe15391288d8b1b145b7423b854e08ea6f7c2d91bde0b6a737c8bb1e3e093434746678df6236c3338f1e9cdb05a44858bdd04f139ae12684270be52d462eb8b509cbb1b2c8148e829cb3078c33d490b8df6242a08ec11d0da1378e6f194589cab11dc6794e518ba638dc97a4e4b8ba630fa724c26f094538e602d8f1e850f236c14344ef8ba613ba2d4c57f0b524cd4a224e37845208c26fac5ed0bde016c4824df3883a109446d4d4d8dde109c289841f1e0929ee59f83ab14f52ed637c8df2961736549998dc895df0c5c1888bb4848b09146a68aee848b09041228b0a87630ec488b93af06fa035c0b745418dde15041bc49e99bea27a2717c52d248927a64ea824313d1387e13588c292170cfc485423382d607a4119931c9c1b303c24048d38d961b3c469447588ea2cea701cf9711c536fe90192d3094936666cc8caa997736fc1d38cba805300a46c44e019b8e0e9c6624bb79c2e104470e4a27944e39445db8e009bff0cec1e692f29beb09148864df3a80604441d849cf8bca273a6f6c0fd094d37ae15385ac9bd3223c332453f815e321c6f3853e982b43e40b386ff0bca0f84344c5d90d1110be2178a291829379e055924a95d74cfc1d68aea9bc730d49a14dd9855239026ebc4751e3d37560cb819d2685374e0d680309b9f31b42724da39b4644f2077c0ef01ce3bfa61ac113186936c66c588889b4703f48844d8da7d606fa6c5c02f24d136068038e6b000d0ac615888e29ab30aac17380ad014e0d841e88ce2986f0aac43e82e706c202b46ac8ce28fb30aac1b08bab25e61ac43ec4b0788ee13ec98781ef160e128c05380d9053230da583c6af186e09ba56cc2ab17350ac61588ce2951709bc58340a188ee032454a86cb014129fe1558c0d0d262e6a51dcb15149e29fc5278b1515150aee15d8b449467)))) (q (q (ReplayFast.packedGroup 6 0x4004013938d07324032006c08d002a405480b84ad0d2203443fd851d12a21f2c007805f0002003476a80fb2006480c80984891a6a11b415e82c70582191c7f492ef200125463488015202a036c3f784cf091a4b4c80747fba02e076c0468015202a12b434880db0ff620a472987ef0ac6133c242848913951fee348853712a11e460308fa28e8f3dec3c890128d23005480a87fb08ca117c76a900f01f603c407c804f07e24b4c77490031e8a3f14226851d0a6e14ac80b86ab0b4e076c7d180610e8e0b8c17282df201a40648008601251a0e545f286908e8f005480a84ad011a036c3a38e53090a12242b189cba19e404a348c2e305be4034800911d0d222c5a42fc1c3226e29323fdc0150473405422c90108207525c7d14101831a3e8a075c991113e3fa47bd819722d9005608180f701fa400c7a28ed5047200541498bd8802b03ac80c80fd1daa04047e280f71e8a040c80180150ff63dec44587e30a3242741f892d300b2181c30083690a56217a445ced508ba40423f1c463201d1e460e081131d0d12d64349000848f179473b401581d640640808fc501ee3d1408190030fc61fec7bd84b5002a404c44590170b663ba429790bf251e0f04011895b1ced0056081900301ee3d140808fc501fa3b54075901904721f8c3fd8f7b096a27747d187530f221d7c3a8877b006a0fe4901843108961474295928d0e16055c08a801511123fa43cd82c7048d222e0808fc501d640643f180db0206400c07b8f4501fa3b5411c87fb1ef61d5c3c6875100be033c05f82e305be4034800888b04060704089939a9117040c801810107ca3f123fdc7530ebe0b2458f47e383b607640eb9017201a3e8c2998a9a896b40443ab878d0ea21dec11c80eb203203f476a805f02023f1407b8f450206400c06d80cf096a12c473890130b661f8c28e85331f46055c08388951e3a1c9c0e091e720191f8e2d9888c896b1d443e88755011a2adc138900d200212d428e8a9b202e2a847d185358306378225ac43f24aa32641f4900f2026125c609423981fa3b5402f80f71e8a00d404681011f8a040c80180cf02ea195c0be87b31ef63784088851d0a6e14cc8088e71202e076c29a84b50ea21d543e88ab704e2495421f900d2002403c1f48e2f0472016478f453581fa3b540808fc50cae033c0ba817d1ef6378429b8111171e4f6a25ac0db052601f2075c0fd1daa03dc7a2803502023f1406d87fb01d6405c25a93db0a6a01ec342c1750cae05f42998b3d1ef514d6075888b202d12d607590170b661fec807810320060b9407e8ed501ee3d14067852f26a2272c85f909b24060f042fa83e90ac6404c38484b5091611ac3f187e5111620743b38bd90d0a0c4c95a40eb8ff6040c80182e50cd203f476a805f01ee3d1401a808d02023f1406d80cf0976076c7c0876b105245743aa875f0f0e17fc9ed89cb159e03ac7bd81c3163e0c4410140eb82023f140ed80f71e8a023407e8ed50976036c081900305ca1fec807805f1f021d54067866922ba17fc9ed89cb01d6015c4ee8fa314e2147429585351e0e43040838f1f07f228f2538d0bf240628f680992b3057a44524eec0cf0a6e060c92749cb81fa040406781752a42195a2ffced51f8a25840ba865702fa3dec6f0851d0a6e17fc808488b8ea61d7c3a887fb201e040c80182e501fa3b5402f80f71e8a00d404681011f8a036c4458ab7105240340eb8fa30232234424590130ae231f449c81c10ee20e6480048d18136026416081c1273a4002445c0cf01a212e425a9011202650147b285711d364284378843090bf045c44447fb8ff6404425c810320060b9407e8ed500be03dc7a28035011a04047e280db019e217c4458f810eaa0a4c567807902ea195c3d3cde11ef503ae0468ed500be20a43d3876b0ebe00d480181a51fd203ac567488b82023f1407b81db03b2075c80b900d1f4616cc9a981950782060c1e681d32551217e0808fc510be076c0eb901710cb14cc7d1485f8ff6404425c810320060b9407e8ed500be03dc7a28035011a04047e280db019e3e043aa885f159e01e40ba86570f663dec0b48b8e90bf03f476a810310430a4c8014801913e3dea3fdc10320060b9407e8ed501ee3d1401a808d02023f1406d83f125a6112c28e8ee90a6e14ac80b8fa30cae12ec0ed8acf1e0e069408390c11c711ece7e28ed50cae05f49088f7a8e0b1834382471f81520b6a347c6ef118a17442128df30da236743068800824b29c457e812513b916264e58b6883f707ec62344758d3e2afc34d412182424d0c089868f02424d0c089820d95f234c2090c1210b12174c23a8117041a04d438190b288eb11d42e991fd1a62376478f4475883a11d2090c20d0b5e208405781e30b12234410685af0ba647f49af87fb0e6e341c38f936902421b44559871727ce1ecc2ad420d8b121cbc4af82a504191fee2c485af0ba61fec413c12119f916262e18588904300bc0168023083a2ac444584e48b1316bc2c48af91041162670a81010b1120862d788650ff734c45a445af8e62062a2c4c4e51c2911c69af847086d735041b545259d7e1ac435a8de71ccd143e05190e719d513a615182d689c306dc270437394ea2e1c5bb8b6706e6208484384e9166d0dce5c38b7716ce15fc1b98ee716b614944048a3d1ed62e143348b832572) (q (ReplayFast.packedGroup 6 0x1d82034c015202a169c7e280ff2006033c0688e8d1e8a03e476a84ad0d220fbc244806903421d843ae915d0f9632642bc846a80d3005480a84890d22036c06882bd058e0b047f4900125de191c23687e10f961d543f7895706261342009c015202a405c256869100d240440098f45087a3f1407c80ff1daa400c01a81b1202612243fd8d3506123e4a0d8c0f91daa00d407f90030362005480a84ad0d22036c01c84cf1f261fc40d2875f108a0af416084b4807303fc80180f91daa023400a9015095a1a4406d80cf090a123416293f9201e40041f9941305be11f432382710f461e943aa940b12c200e47d1817500b604641c6427185820b7c032829d26b208847f48d5b0bfe09c40ef81191f4517fe3aa8880887b02340328015202a12b434880db03b610f46bd915f04a63b5407d86ab200510f60d88015202a12b434882831daa03ec80182e305be403480089dd0fe61fc48ae87df0ebe10f480983ef0912326423585210ac63e8c1cc8938887b005480a82c513223fa411583992a7d0b16242848d18260fcc80742838362005480a84ad0d22036c01a82530ec21fcc267848509121234809900f07e6304c80082c5038e025a129c06f03ee1a4400a9015019e45743aa896102ea195c0be8f7b0222378428e89af171e403a0d8c065002a4054256869101b640640d8900301fe03ec7e28ed504a6404c1f78489099e33543f987f105061f7c33c4253a03206c480180fb1daa03fc7e280650d22005480a80cf04a610f443787f30fde1d54141881512c219f41ae81750cae05f428e87a6887b06c480180ff1f8a076c07d8ed5002a4054256869101b619cc33a87c1201e0a0c3f98819099e1634242856328250a0e34880cf22ba1d546ee8a6912c214747d1817502fa1e9a129ced51f8a076c0468015202a12b434880db019e003c8af87510fde45744b084cf02fa12147bd85ff00b2146499541b1811a019400a9015095a1a4406d80cf060e0b943548b191af61fcc3f887ef1f8a1d543af8829004e03e401c81df201a3b543fd8fa3006a2584809811911a205d4242848d02da340c8078375200a43046ad401380d2404403290170d22005480a80f501e6400c7e28013202602440d8901905ca1aa46bd41b1a02603d480180f11daa005480a90170d22094c0d8900e84a712b401d848727423e4a0d8d013012203cc7e281db01ea400c0788ed500ca005480a869101a206c480082df0e9235ec2fa86a318da1a6c9218e768363015480980f31f8a03d480180f11daa005480a80d1036200e416792ef19e6094a01cced5034a00e47f441b187de02440ed8065002a4054256869101b6033c06887510eae1d6c3e880bf156e1e343fc91c1087e403426a85f50a3a1484351830f18da1a6c7d182090e4a19640ba8ba2802703cc7e281db01ea400c0328015202a12b434880db00261d443ad87550fa21fe463d81b1099e2c6480083e9090a304c80c401381ea400c00a9015095a1a44009946083631a4400a901501ea400c58c9019095a036c267848527f2135435180f31f8a076c0788ed5019e10fc423851d0a4217d47d18e9118da40043848a07103616342b1888f08f61b4401686f502e5004e0798fc501e23b540328015202a12b434880db0fe61fbc8ae81b1001e000c00981750cae10fc28e8d02836303d480180f11daa005480a82e305ca0b7c80690192002196c0d8847d005e0fa4607953f108e1c942fa843c836303d480182df20020b9480c80f11daa0054141901480d3005480a9017095a28f4034901307f206c47a280f101ea3b5480182e505be277480c90010fe6304c3aa8283814e126c434900f034a0a0a0d8d017002a4054256869103621d843b387550ff2277480180ff01f63f1476a8961037a05f47bd41b1a02e28f4034901307f2208476a80fb01f2400c7e282e505be40648008c13090a264444f8fe91ef6044c11581b0904301a480980c5002a4054256869101b629c480180ff1f8a20847bd817d038645ac4b04a7187f21a4417282df13ba406480087f318261d54242895706122112410c0692026031400a9015095a1a4406d81bd0ea21d6c40a87f9099e121424690cf1042403a0dec06f0d22033c0de896080d3005480a84ad0d22033c53887f30fe21d543ef875f00d2400c07a80ff01f63d147e28ed50912227c4b08f7b037b05d432b85371bc101a63488015202a0b8c17282df201a406480080691e8a12244c88fe9045606f4807805b11023b5407c8a7510023f120dec94f19b6158c0e081bc94eb0fc478f844d0896180408b48818526255a034d001060e1a4400a901501e203cc76a8fc50e16280c440807902ea195c7f48f7b059e01a2538c691002a405406d84cf09123d1407a9461200528f600a9015202e12b4348800d1e8a03c407a80f32006518476a8fc5002a405434880db000605d44a886568007017c3f987ef0eaa003c001807a93bb1a4400a94612029003600a9015202e12b434880db011a00347d1806103be20a43b987ef103e133c242848d0912403c80990cf1043158c2c5807d8a3a4b4a006c015202a405c256869101b603440068fc501f253e476a9003006a208403e875b13971fe4a30482190423b524a8c5371a051fee76a803500be400c0468015202a12b434880db01a2122469a84cf1f260af416087ef034a) (ReplayFast.packedGroup 6 0x25c3ae829d10524034172801d203110f60cb93ee872b0e347e280c11daa013c0788f45038e3ba400986cd0d921a4430a8a6f0f062b143158d530e622b1a11bd0031f8a473c80641c78382070c7bd85191f8105ce0ec81d7201a2b7c7d140c1871a3f140b98fa303ae01bc1e2805f0026005480a80db1dd2404425581c701ea400c294875518f6400411b80c10122404c08f80068183004c037838d1f8a3ba480881c701ea400c02f81731f46075c00a90150956036c1e285290eaa31ec8008237019e10f48068395023e0524060452980de083a21ec06f071a3f147749011038e03d48018015202a12ac1e2805f156e1d44107417380de0f1402f838d1f8a01a40098691002a405406d80cf15be046c0b9900d067a10f47bd80371dd201ec80887510956071c07a80072006404c0488ab6887b004c034811b0306521a1e2c38d00d2004c36686c9019e05d45d18656871b01a400986cd0d92033c07c8ed5071a403c1e2817517463e8c0bc8f4f0b6e3dec28c872b0ab50f161c6900f01a23a5480180cf1d1a3d1407c8ed5002a40542b6869101d64c7a1c6c0cf01a23a347a28015202a123474a900301f23b5403480eb108a1d743e585b70b3a22341a8c563087903ae00986cd0d921b3c06882bd05820d42034c015202a1474075900f071a01a476a90670ea21f444d783c4887b253c809438d871a01a603483c58a5e4042034c0eb201e03c47a28041002a4054246851d135e1f4c3ef875f00d10e36299851d01d6403c00a90151daa14bc80889af0fa61d7c0ba80cf01a2195c7468f45091a181a075c015202a03ac2558ee920210d463109000841f3b543488961188a3d1407a870a81d714740098015202a033c075852f0a663e8c1a88ed5012a3f142db8cc3072e3c4c107859511550d461a8901100261a4406d80cf01f603e48018fc503ae2a3417282df20324004393839526050d460ba941702ea004c76a81791ef604545c743099daa00d4801808d0d22036c1498d1a81d7403406883091f8a3a5480182e301d63d1407c8ed5006a017c046851d00261a4406d852f0a6640447d181dd151a1dcc68d81790fb606947bd8c99045a04546ad90128613403428e869101b607641848ed501f6400c171852f0a6640447d18d2915190c2600a8095202903ae00a901501e203cc76a8fc5012b14bc1a8901080d303c47a280f91f8a227c7bd80db019e02641c681c10ac61022009c01300d240441848f45012a10f48078015202a123407c8fc501f6400c34883c5203227343f8875f01d50f160328015202a12ac2468529201a1a4406d83c51d1221542d2851d099e42a44d7452981f23f1407d9003011a2adc3ae80ea878b010400a9015091a0fac34885630ae2404c4a78c6f0fc214743e783c5048f091c20a443d86123d1400a9015002615b404a80fb20060c247a28015202a01a480884ab0d22036c21e8fe913221d9c3fc86ab09a110f604a80fb200601a480880130d22005480a80cf0a520f14355843c878b005480a84ab0d22036c1e08bf50b4a158c26787f10fbe26ec1e24529809e14c429491c312121b442f58e77249215142cf81b71f2902561848f45002a405403490110956004c0688ed5038e3f1474a90030ade0252303c5b7006a036c8d380988bcf14744d7456f890a004c1848f45002a40542449013091a3b5c807443d8e5a354a0e3cf451daa00d400a901509561a4406d81f704a60d4413887610fc21fcc0e3900f087a133c2b6c485091212d676b9012887b005480a85a50b3a158c1c68489078b15c4809438d81b6033c44f809913761d1a0e3c1c71e810c26009869101e203d40798ed5200609c45018015202a004c034901101e23b540798fc506a203d480184ab0d22036c3a887590eb61f743d787f9061213542d2870b10d6403488187090e4e40645748dda86a3147429985991f450c2607a9003002a0b163559014853b0f8c4988ab684e33f143428ed4837b03c40798fc501ea400c348870b078901a600985770d22005480a8ee90a5e403c0348f4501e203d40798ed50e16400c7e292bb0d561d641a887af1066404c4358e210bea190c32285e702ce21b458a8fe90de22e640518f2680d3004c774900f0a5e1a4400a901501b61234034900301fe03ec76a81bd053a40641388e211766404c3918da50d46429214ec4af19b109c68078015202a123404980130d22036c9468271202612a426785a50ade16720decfc50fe61fc43aa875f037a2002138c4a70ad901a60098015202a14bc34883070d56113c2b28d530c0e1ada009c015202a033c0689017095a004c2d38fc501f23a3407f8ed51e8a400c03480958d22005480a80db11021aac9b94069802600e480880cf01a2005480a90170b4e3f147468f45090a12242469013201e49749698c9b086100e606780d1002a405480b85a71f8a3a347a280f91daa00d407f90030d2201a48098271090a13242468039201e40641f9941305ca11f404a82931b55025680a848d201e400c16382c1012a3fa4800805b0456374c38586b714f109c60349013019e034400a90150b4e3f147468f45011a03e476a805f01fe400c256869104e20af416382c11fd2400443492ef2032191c17286a915923d8c2c0921f0fed09c606780d1002a40542d38fc51d1a3d1407c8ed501fe400c34888450bfe))) (q (ReplayFast.packedGroup 6 0x400c071805b11021d4c3af8771012e400415e919081d704445c740c5800205d404d900f10823b548018f45001a3f1423288810eb61fe484f9017095a51842d282188183038c96a8098813705d4000809b08c2022c76a409b9e8a01a4060800d1f8a026c76a848d01c605d406282bd252a1d9c3fc915909a216943518f0a818b05d40068fc528ee403404d8ed500be1234071808d000203140e08cdb0eba1d9c3e587f909a21a8c1958b0f05ba0bcc17c8829004e400480c81dd202e192c7d190130232092466940c582ea003487e8fc4818301a476a90031e8a030424687610fc21fcc4228991139a0af41608fe920324004115886905fe0ad4809864729e9030680185ff1da902761de8fa2813712bc2569019125e405a006c00d1daa01a60ba803e8083481c7a2403f8002022a006c1f702ea01bc0be86571ef60444006803f0a6e05c45da844e807f01bc0fb82711ce2003480b81db02fa3dec32b811101ca05d400081eb19a60e04020803f1e8901060cf8148807f40440468d030a3a07ac088805f00022e3c007900f24aa45748af801585ba0362006c06f03ee09c480b81db02fa3dec32b811101ca017c0ba80010d921b340068f45011a2e3c807800f12a240447388015007307ac06c401581ae0b745d1915f0a3a457492a4013a406404a007c111171e01bc4a893da801b01bc0fb817d1ef6195c0f581750f660cec0a44001819e004c36480391f8a00047a280f11daa003c0e0800d02ea05f43d98f7b00a209aa006c0011e8a03c476a80f52006010480b80391f8a076c00a90150b4e0034009869101b6033c0259001007e0af416781a50f5a3c4c806404b80be076c2d384ad011e0b7c5038c7b1af61e343aa8209062e311201fc0130d9a1b2436780d10c41003e0008f4501ea400c020901700723f1400a90150b4e12b4348800f13961e3a007c0011e8a01a407a900301e2010480b80391f8a076c00a90150b4e004c06d80cf155e08141f18175201a0db43d940018082405c01c8fc503b6005480a85a7095a1a4406d808d0096133c3f887ef0fea1d7c3c6809b155e081404c8175000200fc01a800f1fd23b5486990030616027204dc09b1ef6003406781c10811012e00a9015091a012c807409b802a4054020901700723f142d384ad0d22036c01e81c3040e403c0258f090131012e0068015202a12142449413202500e606780d11d1a03fc7a2900301d600e43b080cf01a23a347a280f91daa00d40068015202a036c94a81a10136403c8098485282500e60258f7b019e03447468f4501f23b54020901700261a448ae875512c205e47d1811b077a071c28e9011007232640d8404b87fe00362b180c10382005480a8041202e12b400980cf023e330c0dc900d07360cec0f09001001a3d1407880f501e63b548018fc5140e169c1f1878d176205d43d9400d802603040e08cc3201a047c06781b907360ba48008041202e078400a9015095a036c025900301fe03ec7e28ed50b4e017c00694c104a64042025c0130182070408f80cf03720e6c800808f198640341748041202e078400a901501b60c1c16080c51daa03e47e285a7037a0f8c0e182091ef605d40258e26818b005480a8041202e12b400986cd0d921b3c34880db00de017c01a950715ba05fc0d29013091a3ca480740c1802a405402090170026036c0b68f45011a03047e280f901fe3b54801805f006a031401c9011038e3e8c0758237012e403478b875c846f03fc80180f91daa004c3488cc301d6072c42c81791ef5071e08d8537077903160608fc501fe03e40b68f450082405c0e380c5001a1fec80881b18362404a0e3c0db002a40543488041202e12b40b68f4501823f1407c8ed501fe400c0e38207201e004c2c5851d046e3e8c56f900d05c60c220e3c0351032205c40d87550ebe1fd44ab809706261352060c16d1e8a005480a8041202e12b4009869101b6033c0fb85a703b6071c80680c11f46081c80782370b16206440f91510f1e29341028f7b087a195a11bc041202e083e28e852125a64042103c48d1e12336a0e3c041202e076c00a90150b4e07dc0b68f450026036c06781bd040a2abc0ba83e3200603ec76a8657023605bc29b8283202106f6020901703b6005480a85a7011a12b434880db0f0e1e3c40a87f90b1a21bc26787090e1a1a8c24490191236404c32d82e9001a20a4032901082db005480a8041202e12b4009869101b6033c07880f501e63b548018fc500be169c03480c1201a0f8c557829d0f0d030608d81db15be0db428e816d0b1605d440f878f040901a600a90150082405c0798fc50b4e03c406d8fa30cae16443c58755041d0106060900f0d2200541c68069078a3b544f787510f9601040099015019e047c0dd8f1d06a101a6020838d1f8a004c06780f11e8a01a40e18f7b1d8a012c0cb8e2680d301040098cc301f601041c68691046d01060e080c1201e005480a80411daa0f147a081bd1e8901060e080c1201e004c034838d1f8a05cc36686c90d22005480a80db019e03ec07890031e8a01042468cdb01d61d8c3b287670f1a1ebc3fc89cd203226a480683e305c6081c101831f02ea130c5d1879102fd03060098069071a3f140b98691002a405406d80c11daa03ec078804f20063d140468ee92022019425581c7072a10f47bd803d01d6) (q (ReplayFast.packedGroup 6 0xec80a8ba1095603a404a900f0a32025c24284cf00121fca04bc095201e03a400780690b4a003400092d1127e3d141f9896120261d6c24492a2807740440008069001e26742d990170076403c28c814f03063e8c290809717bd053e0078d00807701a42e08fc50b66405c0ed8001133a3b540728e71202201942d2800d08ae00ec03d87510eae1d543e88aa10f1a49547d18bb10a3a060c0f888910e5e40348af83bb1455025600780690b4a003404a906723624562007c00f039e3d12007c06903821694007900f087a3b540e58fc50226046c80a808117422e3c2a592d281030374006896101021d5c80b878d1759046e2df8068822314dc5d0400f801e037406f811b1da9003e0348001001e3e8c4ce81c10b4a003476a8f41202a17047e28591010703e43c5400f80d207042d2800d000204440c19199202e020c76a8f41202a17047e281db040a1e2c3aa800f12c1051e4b080dd24cd01fe76a800d00fe25843858a9922c23d1208bc7d10ef610fc00b8156810303b4006803512c21d4c3af809926f6121425a400383b603b400687f30fea000c3aa878d12c2020478a8bb11e8a0c347f49161200500262198ed5001a45743aa896100f602047a280090e162a64423927b15d102560008485091a0ff47a24069800201a47e281930396086a034c14f0002267476a80e5022e403c01d809500d200340a381430a9a060c7d18171217e40449ed83eb00f62b043a985210f9a405c26f8485082a179473b80cc82e3053c08b900f202a05e4730414f8002267476a8117201e00340e0814f202a073c7a08f44829f0254000890c821f00348d240f98eaa469204ac117201e01a400685570ac242cc0cb81831f8a3b547d180e50076043c351817100f6053c3ad87f9012a40540bf81c1039e1ad47a2900301f221620bfcb151add05c60348561032e3b5408b87e2829f00ec072851d001a000403d87510ea61d6c3bd87cd0ff2214400b8415090a025426f9014812b02544379016821f045c80780690ac2065c76a803b21663f1407281831f46155c28e8123001a053c03d87510ea61dec3e68a5110a2005c0878a830bca513c20b84850a1a1374401901510c64204513414f822e403c000817909ca405209cc48509bd045e09c80690002155c4868069027210f408b8ba1202a155c3988d530e561aac352900320320be485286eb1ec104e60898117202201a428e843d1daa04e4214814f032615340c18fc51f46166480a84dd0e5a006c980414f80d230d20a0c163202904e628e811720223b5409c9015012f3b54006849d1e8a125c809845d012d04e628e81172022003422d81391f8a02542cc90171f46169c0c18a208273003408b90110a3a116c255811300b201a40c9813902821f6c0e8875b12c23d1209cc113022e404402c8069193210fc80983e9192628a42eb8138822f016403491d302e24c0408a909d0ba22b840a7811682e301a402c91d307e210ac090817119a201a402c91d302fe174484e417f80b217bc8e9417180d201648e983f11e3e3a94034805923a614ec1168a092436155c3758a548273044c0e58d2280d301a480a817f090a04e42a4817082ff01a480a8519201e05e4283800d02fe15240cb8ed50076419c3a987cd1a7e104c80883ed002505fe03490150a32403c0bc8507001a000451091b71daa00ec83387510ea61dec3e68d3f08261064808801707da17948098e772406406c515851d0a6e405c2c081571f4505e60008461133a3b520b8c519201e00342468f45240e3b542308a0a82db28341d389f6827314648078069202a141c0068001027240444ce92031daa404c230803b20ce121c1f68170827314648078069202a141c000845307d605b409c81830326065c1fe8fa31f8a3b547a2803b063612340b8cf6d0ea505b6006855f0e62058a034c0690293000426f4097a25a2582034c48500d2064c04b4069890a01a404bcfc50a0e0c7428c8ed5201e118c072803b001a01ec3a887530ef61f3469f841320220fa400b90bf0a3a14dc4288fa280d314649658ed5001a403c3a586b50e16118c4ed400d801a3f140ba8097202a170410c800d1f8a025c80a85c100d21d2a07cc2bd058e3c9c7f44069801a3f1404b90150b8201a476a817501f2118c22e900f20224b4c29b8fa302f23dec28c87310ac103e60e0800d1f8a025c80a80f91e8a01a476a803501ba1a0424280990ec21d5444086b52005046e0c88fc481f300347e280f903a23dec8a38ed502f23e8c04b898d202903e604b9015001a3f140ba800101f2170410b40f9a28e3b5404b9015001a3f140ba81e51f4605e49418f7a812f05d4000811b001a3f140a48215012e05d490380f9202200347e281e51f4607a480b8521023612f40ba8ed5174205e47bd81430a8a2b020a4c00d1f8a05d410c811b812e00347e28175000207447bd811b1daa05e47d181e5043a00342e18fc48237451c04b40f9812e05d49038097001a3f140ba800101f23dec0e881e3042903e676a800d1f8a05d40bc8fa303ca5482079c7311aa5031608b8b8e812f00347e281e3012e00347e281750b8619ea04dc2f92129025e00081750136403c4208ed508ca03140e08f45000205d404d900f10823b5401a9003012e3fa40d2879b2316519204bc0c503823d1400081750136403c4208ed5006a) (ReplayFast.packedGroup 6 0x4465d0811125a5055e16091912001045e15e80930002045c9728c2c825b40540048f7b007a00340968ed502ae404c2448465028d055e0968ed502fe405407180091ef600f4049800d002e480c8088ba10d7a055c42c412d82fe101480a80e300123dec006804f23fe505c7e2818d1f4606e4808812d20260fcc0de8017036106f60eb803d09823bbc242887e836340542d285a7036104b6255806101c600f4046848907de026446487610eba1de48a8873f0f9604b4526833908da147c29185cf0d8506e60bf91ff1f8a505c0c68fa303ae40540048f7b001a3ba40de90172406169c8098489098105fe80a80091ef600f40068001201e3d0466d8ed50ec245743bc817f22aa04b41a58fe882ff00247bd81091f46063478d8d030bce4042060c6a3202a038c0048f7b007a05fc0dc851d037a4044060900f23fe505c00b8fc5031a404c7d18489149a4b0404c40c1895603020dec0e300123dec01e800d0a5e14dc80b8fa3028204243be875f0eee336c04c812f201e1214283804f245906e60bf86a3202a038c0048f7b007a024c0dc90112406404c24484a901321d743b387cb0ff2134c0de91ff1dd23f142d39016837b16949019013202a003480784a1129e158c17d90170b4e15e47e2819d145d06e6351901500123dec01e84ab0372403c060c48d08a603020dcc17f0343000494e417f8d46405407180091ef600f40068ed51e82403c0bf8961028e1d443ad84890ff2404c00b9203202212ac26a85a5034206c64469016834300344378aa11f8a064e7d1819182320ef20bfd01508ca3b520a0c0091ef6003428e853722fa3e8a07cc5c101f23f1208bced51fd2003480181a522f10206000849b00aa4b441f9800d06624cb46c085490a8e062c8908140802f0fcc28e80091ef6003400b817f203614dc80b8fa303be309c3be90c30ebe1d5c4b08ed5009e47fca0b8fc50a9222cc44f4017802e4054012c4970201005e00b8ed5022e1524a0b401781c6064480884ab00123dec01e83f30a3a003403d87510eb61f443fc843f002e064c7d18533202e009c0128fc4804f00247bd81c30b4e0202012c51d07e640440c880e3001a00247bd803d00f61d6c3fc84ab0ea21f4421f801703263e8c0f58533202e019404680010342036401282dd004e40320d0d0110956147400680091ef600f4071807b0ea21f445748444832700345b690c3095600247bd80010b3243ac10f8fc5201a405c7618ebd1d0a0bdc242901923d2400a08bd32d1e8a06441f9901109561474000804f227a10ac24280091ef600348ff818d1f8a3e8c44f81d7022e1d720c8c3f3097a14740048f7b1742013c44391ff282e15242158f451f8a0634242889f1f461d848a88a4c82ff406c80b83f3089610c4901800102fe433c92e88b90ac617647948191202a137ca3885450851064628e80091ef6003400084ad0a6e3e8c45084cd0b4e13140bc8fc51e8a0734968417fa40614740008485092e126c80a8f4501c612b40bc8fa3253a04420bcc08d00123dec00680010212077c8a78c2705ba1df4767875f113e3f120abc7530eee49ca0a4c0091ef6070c01e800d1f4604240eb814f0a3a055c3bc812f0a0e052424284c10b4a155c398920482933e8c0a781d700123dec0068171201e122c26085a5029105c628e8fa325a640446318c0882af00247bd81c301be003400087610f16227c2c884850b4a137a0a7c0091ef604240e1803d001a29343be90c30eee0eb4096403980123dec24c80971e8a1d843af808d01be454401c8f1b24063e8c28e8a4c807300247bd803903de15c484d851d0a66046e5268fa28073404403280091ef6003400090171ce2076c01f876b184e0b7401c8fa2820300042be40f9801a16942d9820503b6405a04bc0091ef6121424c8095913e3d1201fc51d0a4200fc6818fa281073e8c084821e807f14840804013a5a6004a01dc485091210ac02a8f448027169480a800d201e004c01f81d5201e169480a80091ef600340009203217e404c01180910952121c85a913d1f8a063407684c11f463d140308c4303821644911872f0f121e3c3ef87f91372134c323866f0d46245c80c4013a01e169480a80010076004ca798ed480270034009403ba01e169480a800d1f8a00ec01fced50027003c009403ba40600ec7d1818d007d00ee80790152026121c254809101da16940048f7b001a000403081d709823d1462181c1002a488a01ac18d249d003e83391b11e4100260078009007600d480780590a320fc498091d3127e04546df844d0ba22b8201ac035000201a44ce8ed500763d1406e85a5001a025480a85c10b663f1480b81db012e404c25983ed0916020c5d8811b01f21f8208dd013001e11ac2b1840903da40341f190030d6a2c3a041c0dd001a020a04ac0090002267476a8095095a12a480b901b202500d601a9013012f0024034800f2406152c2a28142806b046c80a82bd000201a44ce8ed500763d1401a85a508ca34d201dc069007616fc80a403b80d2000400783fd001212f401d85450a321e7a01dc4bd0002003c1fe8009133a3b5401d900f093e0254256804ba036405a01dc03b00a200241f88369213900ee0348001001e2a944ce8ed5001a458416785b5200640042df90170b863f0c80a8fc508ca012a004c00100d2267476a85a52022))))) (q (q (q (ReplayFast.packedGroup 6 0x118c00a407d8082000c00084df1e1e129203cc00100f2147403e8ed5010a3d448084085807e004a03ec041201e118c020806f00f2147405e82dd00123dec8078045002607dc006800100f61d5c3c6807d202242fc1fd80d903d6068c04280f90a360704480408589be2b442ac407d801a00247bd8045017a01ec3a882dd0006404c259800108664a9455085f51f4601f480181eb15d21acc23a4079817a00247bd8041201e01140019013001a01e47d180851daa025480893db004d025629b84631581021603c8fa300fa400c0c6861680fb000417182e5201a494480c407980123dec52680791daa053c04a4079a1861d5c05e8041021e403a020c01303b600247bd800d008201f47d1820f149a4544861878b0eae021416e80bd04060f5c76a8079061a400c35a93ac810b004c03e8fa3041e00247bd81090006404c25981db012200348a78f0701ca400c94f8ed480fb01f41eb8ed508ba49bc808407d80fa07ac00a94411da900560019013002600247bd800d0002017c01b80e500f61d4400a80be80fb004c0048f7b001a3e8c0428ed5006e039403d87510ef62a8403e40858006404c000804f0f2605247a28911093a05c45608549010a1534214818b09b9025e10f807d949a01f4808404180123dec0e081c312223d1201cc48b1191004e80b80130072010404980951741010601c9017002640440208455201d02567878f448083405c2d9800109be00e400190130026404424e8f450082505c0c681488083117476a4039a02e00247bd800d0002010404b8ed5006e039403d87530ebe00e42d984df090a127404a4039801a00247bd9017012e3b5401b80e500f61d44009901100723e8c0eb81ef013500e680b804101263d1402a80391582004c8088003202612c41f7800d00123dec04b8ed5006e039403d87510fa211043718065012200040f9809b02e60764806811926a63a141ba9019238617f478f82210e72042c08691ef09e1026e0019013096201940488001002a20a204bc1a10081024e0048f7b0386002a020c0410097037c0728b7f1e89010600190130026404425883ef0072403c02580410ea600247bd804500ca0244006800100f63b54049876b05ba07bc06c409383ae040a025d00f0006404c0099011096200247bd800d0b4a16cc80a80ed090e003c2678ed50fe21fd43af878d113e3d146219207038206342c88fa280831f343ef80091ef6011400190130002012480a84df090a010423540498f9a1f7c243894f008310542b185e51cee166a01cc0132022000c80980091ef614742998c99020e3e8a009c0010012005c29780130a5e00e439580cc807314bc85f83fb00123ba428d8556802f14bc2d984e5217e230c002c7310aad000e00180410095000e0018f45000a3f140048f7b0386002c00b900f008a0034080848500723b549ed8146808300147e281db00063d140048f7b0386002c06f800d0002480c28e853702823e8c3be885f0ebe169404b84de8007027424c9015000a3f1402090170b4e12b4001901101da121400b900f001a000404d851d012605043a887ef0f0a419c269881f1daa1a8c1ae8049240e1c24042854d0e6d026e00180c08083000c80d90108007000c04e8499202a005c8078453095600147e280ed001a00040f780d905ba16d4446851d0a663e8c0eb8a8c8007027424c9015002e403c22984ab000a3f140768485001a405c04d81db0b4e081426781c10fe6000c8ae80411da902760809015000a3f1400b900f00123dec04e80c70a3a14bc29990111f4612ac2299255020f431452640c7813a16d4446409d800a3f14080901501da00247bd800d202e076c2d391b301371e1c04980c1001a005c807878b0eaa419c76a915d202e010601f89ae800b00147a2804109321a02020d015018e03040638193018e02740068017201e010476a90670ea21dec10f809a813b00247bd810702120272063c017201e0034049875120ce3b54020c19d0081024e28e8017201e1f443bd89af202214bc0a0901680830104002c00501030004a7940058102024c00b900f001a3b5406e80050a5e405c0a090c30eae4692002ced50a3a005c80780091ef6003480893db000a1d443e8877b24aa031c7388c2710c9038e0ce8e4e810302340048f7b001a06447d18109078e405c0ef80811a760b7490190111ce214848a780dd01c23b54801819d0c2d02060c88fa3078e405c0048f7b0212005c807800d202a0204060d2032021020622984ab004b087c29087850fb6495200bc0091ef600340408f45002e480c8088025202a002c07181c31f8a47fc76a8ba1000a1d440c88fa31542026e1e390168103000424d80810afa4052040c00109364ed402a80b307e610ac441850700123dec04d8ed5006e070404092032022003422d80e900f61d4c3bb812f020e22ec78f409b80aa06e2013d12d00f5002e006817f022e016c0de8ed50016400c3858935057a055a005c1bd00123dec09681091f4605fc08881bd03620af476a817f022e016c0048f7b025a04247d1800b020e030480a80e3007a0034000814712c21214244875520260fcc6498ebd0456405c80084ad004e3f1404d832d203240340f08eb8837b05fc08b805b0371045e0bf81a1022d06e600090ae822f030408b81b19daa00247bd812d02123e8c0bf800d10b2) (q (ReplayFast.packedGroup 6 0x2a416b403597a63c0a013c24d0ca1009657f82411751005e4f689f9047e278200acaeb0e9900260048cba80273e84763817b1f7d003e194870a801b3de47bf828d1d1d002e36b86e4801317e45d7400396660e9c5804001802a3b54000900f08c6003c80b80030002403c0048f7b002a3b5401b800b00263f14006814121861d5c8338ae312c2005c80a400f800614bc005400380263f140079015004a000c80b81e907a50096000900f002a118c76a4003801e40540048f7b002a3b5401b80131f8a00340018ae312c2005e0738f4520062a8c03f40039582000c80984b3002e002c85f802d0002403c1f680091ef6005476a803700263f1400687510ea61f2c3e6841508d617942b185831cee078c0dd88bf042228aa00bc035001f000c8098001201e0fb40048f7b002a3b5401b800d01d21184833800f090e513c3a887530b4a17943e580491cee253c65f90168003002c1f88769002a3b5400580131f8a000c80980090002009480a80271f46226c7a280dd002e1a0480b8485096605e2013d26f0015009600a8ed50016119456080250a6e3e8a012c00d002a3b5423280091ef600dc074807b0ea21dec0058c2703be3ba480b4015802602047e2400b8016004c7e2898d0029002e11c802700263f140e0800b1e8a405400a802501d200e2012c003202600948088c990fb61d6c01380131f8a07040058f45002a00247bd800d15c600e60c28ed4804f009400a901100263f14001901300123dec006803f202a00e485b8ed5174200dc07480268073004c7e2801503ca00042d290bd007e40540019013202212c476a8ba1007100fe0098fc50b82004c7e2801503ca00040c482168073004c7e28003202600247bd800d006e03a4007807b201e1d6c3fc84cf090a122444b8f44804b14740098fc50322005680880131f8a00047d18025002a148480b819d213e070490380131f8a3d14071800a802b009400a80091ef63e8c0848003202640441f784b100ca004c7e2809100721df43ef875f137611b42b18647007e07040e68f45007a0264070809f0e7a400c15e8221052e532c800403f80263f140f181bb003e42d201dc399184900e6001901320223e8c00a83ef096200940048f7b02120194048800d0002056410f90eb069e405c80691551fd2010c01c846d0fc21cfc112934f200100e60008e8500064d3c9ec40259f464044001901300123dec0068ed5006e0094445803b193100960128ed5002a3e8c808851d0a42405c22e80131f8a16dc0f480091ef600dc00190132022003401c901501d201ec3a887cb10f226ea01cd01100263f140019013001a47dc01c8563093a26ec7a287e10eaa2582012c0091ef63b5401b80151f460424001901320220fbc25880131f8a003480793db004a00fc80b851d03d216dc020901523ee16842b189bb0fc21f3c123404180263f140f480032026003483387510f9621e44a7403980263f140008038807f011492a803b8fae1f6c861875b0176309a01cc5bb09bd005600a8035a02a12140804015890a000c80980131f8a12242438f45201e01543ba401380123dec00680010026076c00a9015012603b42d38f45006a403c01c848525a20704102878b22a200ec8088041010500ee0098015202a169c07680931e8a00d480780010072121496881c100aa02d42bb8003202600247bd83f1007610b428392f7007e3e8c777803716fd00fe49c81191d32238c6988b6e807300540498f450072017c5bf40398026005480a85a701da000c80984b303b602440048f7b001a00e40e29222807300d480780391f4600fc9378041802a024c7a29011008226845d040418006404c1f7875522ba005480a80ed00123dec0068d2d010a2b8c76a403f802a024c7a28035201e015400990150b4e03b40ed85770006404c00680010f161fcc10282092172070418780b120060b34168811925ba0594a10857480730b740008039200646740048f7b021200d48078015002640542d380ed0006404c259800d007d00e60048f7b021200d48078013002a40542d380ed0006404c259800d007200fe26987f322a2025a01cc015058900d600a80931e8a004c80a85a70006404c006800f16fd005603c8041201e004c0ed8003202600247bd800d013600547a280df0916227c01f87610eba1d7c2bc9151017e0254526805f20223e8c76a814103d600d200ac0790082004c0ed8003202600247bd80152022012c140809d22a200e49ed4015802a141c03c80032026004c25981db01220004002853702823e8c861806100fa032a04ec07900123dec020900f008a004c0ed800320260034025828122ba1d5404e409b802a141c03c80032026010480783ed00123dec02280130966076c006809b2022012c140809522ba1d543ef846b0816027603d8c99010a3b5204dc003202612cc0048f7b001a0004002851d0a6e05047d1877d11421f7c2d2813908d500162df800509c9025603c80032026004c25981db01220194025876a807f122c26040158b7e000400a84e48073268401f811a802b01048078003202600247bd800d002a07ac68c8fa3021200e47a2807d00123dec0848061090a01e400190130082403c1f680130966076c048800d229e1dac28e85210fbe404423590bf0af2160c568872d1c3101f60728b7e802b01f4020900f1daa) (ReplayFast.packedGroup 6 0x8d416c8e41093a113404ec39115320712042c051039202b40af86fb09e64fcc539851a80a307242a380ad02be13cc042809d0042008c0288b452412178c0a28bd1027d051604e802102be07240288b4505b60b64151813d00b2151404285470df614e40f7877f094e051204ec0850392151c056815f0df613cc2a293f3013a087c88885e30c3e07d47f387210e6d07d637d84f3015a4fcc0af81c92222178c30f8f1f0a8e0e440718eb5064a07d48ea421f815a4fcc0428547027f0e445f6409d815a4fcc042809d0237098c5f6409d815a4fcc2ed802f1195021610f92a9043e05a4042813f00a20b6c2a2816b0392151c0af8533013a1e847498736813b32bc5414085815a4fcc0b481c902be1bec279836522e202741ce8085276614dc607939901ba184c609811b18ad087e0b481c90a8e02b4279813d12ca0f82104ce770e6d07262a48209015a13cc33f93f30bae17547358666820f062c09f8057020d02c66a880b120b902b636681c90bda02b2106cdc31b96328ca4940ad8a8e02b427981c90a360cfc37d8db1067a0cec0af820d043e2ab2056c0ad04720cf419f84f30392146c09e8f1f08920f82056c1c9067e0cf419d815f015a08da11cc4f304720cf411fc35704a908e619d815f03920cf427982bb0a3502b605685491d2e3c7c09f83f9167508de0e4833f067a0cec366815f09e602b478f840308e608b210fc54909e6010c28d41c98a8e087c19e833f1e3e2e446c583f106761b340af86fb041a0f840e491530c1d083673b820d1365087e19e833b02be1e72056c4f3015a0a2402b8b44841b3abc3d5926a8413151c1c8415f89e60824106833f067a057c78f83f908f208b20afc15f0a321524104820d067a0cfc36686651e3e100c224865f043e1a2ca678e76843f0834366833f02be082432f813f09e6151c37d818b1b62010c5b942158d5e1372104c15f041a0cec09e906a828b28ec10c8209072205120afc15f09e6085410f423388f6199210fc15f041a0cec10d8a3b0a8e0e9210dc0a91a3a511c2878b231511057e106833f067a1b34279821b1e3e3a5c64983f10cca0a9410f850f02be08b619f833b04be35140df421f841a0cf419f821b1e3e3a5c1f885470a921b34649865f0a8a0cec51d82191a72082410f821d1d61087e26b8a40843b481c68b913c8437083419e833f1d2e2e4412a42178b8a2c1c39b421580b6146a106d3f316ba151c2e983e081c705a419f802d003e00ac1068f0d0a92151c1c880e317ba4c6c1cc873a841f09145ff420d80560662071c169067e00ac37d80e31fcd082650c89d0840f37cc2f58904840b2d1c98d420383a641aa0fecdeb014907de66583e71c5907ce7238ec105a9079e06884e4804b079c0128c8883cf090c0f341f186e62e2a0f4ce1f217d04c60988cde83cf08fc5f941e5851a3fda0eec3d10739071610c81c50da507660e5814283ab25dc77f41d184c233d20e3c31706222ff20e2c9c11d6106f61d381168373174c3308e4b18da0daa0dacbf91c8506c66888cb283432be46c5419583560d847078ce30d0619820c9d31107aa0d9a0c8c3af1389049e1d38a8e821f043c2384125824a049c0948a6a818f031c01f41858e622cb20c1cdef03a5037606e847c82ff06345a7417983ce08ca0b9d0ed198905c60f68f1282b71bdc2a141598ba62b5a0abc3550d822e720a7c5d11176027c66784fd067623ba0a4c33b00fa110a0a3cd2b022d05062e980c926be356c56c91e0827317349e54137833e2f2a08bc117160504be3fe880d1311045e08b8ca90c7e316208dc4f51b3e4bfc0db81b505463a8406c4117979a045c652811b053e51d2096cdc10bb24fa208dc73102ce32aa08bc11719562c0c31387311951045e3158b0282230e7c073410f82422892086c70514a9042e19184e8820f01642f94103a4721d3a080c07d06c503e62e0874a81db27ac4ea40eb95f239ba074d2070116505c6f640e798560e9c68f40e387222e9a05fcc9f192202fc63840e18d7238fa06fd10b007d03760028482818f0e9c4ec40c1874e284a01fc0c1007e27f2060c9f50c7e275a01fc9f50e6227fc314803f13f502fe7c585aa817b1744a38809f14f902ee27a9316816b1b1c36784f9076102c651b8a64813f33b42f7409d86763c9204dcee320420a347f74099a0763ff41468f0281071bec0414005800a06bca3d409795022e2c600823f196902560c180ea802f27a400b409391260a840fe89ce810b340c0ca929a81070dec6038390800b06d40db80931d260b5410687350e5a024c0428083036a001474982d5015a03345e182548127021404181b5014e0a8c06c40858ae20012004c00900010016050822f036e15d497b8501010602b478f80050d6a0b4429d849e800b06bc2ba8501010602b47558ed1036e3c7c97b86cf0d8e0b5412581370aea020c05384fb25ee0012041c1b509461eec274826e81033bb4606407f8ae6420a03ec5d30192092c12691e108f23c7a03dc033182901e6019807b00f2327403e8a4f288e306c6258167197a174c3348661131608ac78f839f036e30ca03ec079193a32c458a8c4b035e209203dc72f198d01e63978cc72202056c2a28c8e809713648844049a3223102021c0510226073c09f404184c2000201fc16713e60e7c4f8829f16a900e602d842c806f))) (q (ReplayFast.packedGroup 6 0x23c03589a7135626c44c993130cda20f47cf881313024b7c2a3815280d702bc048808d02d601ac376854701ce26fc4cf897d09264bc496f40e781ce2664081899a81cf06ac0548091011e4c142bd881120561fac41d82cf07360a9c97687d511c63a948e185f080d700e40358945074e23fa01cc091011a26fc4cf898f09264bc48c440078e621cac0578007039200e423f406b8122023424981030fce1ef44c3403982d606bc0cd400780d61cac44a80a9000e15cc6e987032181001e073872b00d60b3c4af823d0e6207340e780a9015e001c5ca872b112a046c01c893d1252265c4c183b71afd046e49c90cf0dda50fc78240399272021486782cf0e6200e447e86eb0bb237a48238f290d263734398872b0e0e3d8404381a30ab100e611e811b1b9a0fcc01c411b823604fe0ad8932800f02bc04281cf014602a40d381ab0102399c00388fd244237345e5813f127a046c499413f827e0e9c483413f827e046c1d388ec827f24544ba8bdb132d046e048808d0b9220c4208861b12f1039e395806b059e257c39880a3127626ac4d1839f01ce069c040861b11f901ae3958731023604940358111822224ea092c0a30152069c0d582ab10fa0204618406b82364bd439588950e6235540e6888300d600bc01685df08f20fe40df812518ae50e478788cb080e0512092c7311e220b52035c11b0e56225439880a9015e049416a806b1ba611ea035c0a3015e01ac67f81a91dda4292092c0a9055219744138f1e82371cac44a8731039e02bc0e4816b033605ac048808d034e06bc5c9848118d204fc467811b0fce4bb424a8d57082226d208dc7bd106a046c092898683930244047893b134e26ac4d89313107621d41cf8a9101ce244c0d786ef067638320e2c16b0337066c0ddc945073e24b20cdc19b12560e7c4a1419b82062e520b5c091126625bc4b8896d0d76259c0d7815b873e248a0acc95912c625344ae81031aa5051614286d2827f146c99284f7090104c61d788ae824b4bac4cb411b81224b7c83d8972820f0494063410381220234047930d092503d6100932881e30aac54a86830cc501ce1d38dac80e301cc03886d281c70eac45340d5801236ea056c9e7077e2182004c5470a8a00240568736801300240e78135027a152402884f301aa0c9412c91b7070e1cc40c587350d6203c40b38e0f185e0aa432f8c9301c503c61c39035153236c437b83e081c73c7c1fc82ab1bae11e47ca81bf019e34648db87c681ab00240e782db027a04d404e8f1f0e6215240838d8a801313cc28d85450a92014405680e3001203d406a80f10a8a152427980af1c06396404e40f58a92151406a80f5015e4d0c72c87c920de4f7a06ac5470a8a02b406a40f58a9213cc28d854501e310b40a283571cb20b6a004c54702ce15241c7854509e6146c669802315a20fc407881d30f9246bc0f190b507b600240988f948013152466985450a8e13cc28d838f02ce03c40e981e30f92008c1fb83f1005a00bc0d7859f287e056c5cd87950ede0022078c1cd240e247406f40e38a8e1524028838f09e6146c2a280ad0e6e006c07180f500460fcc1f883f70336032410a8f95160a08749c580f11ce903d6279851b085a051410d835705cd038e05685470a8a1cdc00d854900a20e3c10b80af2686396473a87c903c61ea467083db26d2128c4e38f9516ba10c466f40ad80a21cbc05680e3020603d42a4811b19a604fc72c821b015e0b340ac90430daa08ca09fc0f50a9202b402880e302061bcc279813d026a010c78f888912fd046e05680f50a920144071810309e604fc08d851a827f04f409a8043013a3c7a08dc11b01ea02b402880e302061bcc10d8159189a4f4c08f83451a620aa416a411b81ea1bcc2798c8702423e5c91940f5a0d6038e05682ab1c0a1cac39786f309e6038c10b8d5906c243041ab8ce3089a238c39092dd0a71038e05680e30e5a1cac702935f1365038e0568e0500a228742a480e301ea110c73b40f58de613cc86080ad0d9a0d0c86880c91ab6146a071c54919a61b52056c72b015902c672282611a0902b60b386f300a213cca3e8549015a10040d78f97171a43045b540ada8fa1cb42a4872f00a213cc1c780ad0e96038c513847f016203d41ff851a81eb146466991ff04cd038e05784a328b2106c24140ada8fa02b4071872d0e5e1bcc2798cad09ba4d0c9ef8c87026a22240df841b07360ae2071c72d0e5e31dc056d47d0e5a152439780511f76289c23f838f1fb202c482e8ca30402366204ed19505b50216017806b8bc20aa411940518df6014427990c1039208fa028c54900a23a5c04280ad03921bec279806b05b60154071896880d701ac04281c900aa03d490380ad0a8a151c37d84f327e64d844b4842d02d21274057809d023607bc29791d50c25046e05693f30c3e046a04ec6010c060272035c4f300a2021405685450392151c0af86fb05b20bcc9f993612a3a01ac06e8737079a21ec653947f02d205ac9fc8ea10d2d01ae17988cd027e046c5e88391282e06ec19786b5160a282c0e2931b02d601aa0e2c37128ee24720ddc3250411046e3098537023504fe300860316e604fc39b826d0d2e354428781ba828b3bc428d413f8df605a401d8382810b01442a281c90a8e02b40af86fb09e6021474b828915a208749f985e32766) (q (ReplayFast.packedGroup 6 0x44e08981168283059c602406b855601aa087c8bb03e6038e1b1814124c5015e60a8d66802b059c00a86ff1b76005402b801520d6038c00a872d04360d04087947a81c700542e992f50bda0504a3d4057843a51ea00ac0330e5a015c04286ff002a059c10d85d324c64bd404f850b19e6464490c8195282502160b3935f1c0a188a02bc033182a1a3402b872f0a2e059c0cd8a4f0496374c38e8595111a4c4202bc0e30066059c28b8121010a015c13b86f10e5a2a1a071c033182a1a3202bc03302ce086c34a80570416068c2e98c4126220ab415980e319ca375c27f87b88347059c34a805704161cb40d1420b99fe0a949f38a3528b24cf4720405782ce1a5406b872d0e5e2b4c28b812119fe0a9472080af27f609543e48ebf00ae082a10fcd75074e31aa10ecdff20d5086e39786e92195085e52b86d281430cdc05082bf1e99023e2e8808f245a17b210ad1c318e908262e88b7c83eb154c9f44165836e05920f9c5af02ce1cc4a3e40dd800a03741178c0f03de4f4444a41e38ba60aac9f49242839f364c1d38c8a821f174c08741c59abe07146c3863f165d07262e889410c2107163988d89038a360c3158b2e838b30f40e28d8517c60a7c54241c58c8e1cc40b38d88837f39740ddc24b0475043e064810f24323c120d4d16d282e17c20d1c6ff0029066e1268a4e800f001c9184187800e0bc20c0c007044d0046003801082d7001c89c415b800e3c1a0acc0071f6d04fe003873c8263001c39c40cb800e032a096c0070ed5046e63686990d3e0adc6104113983e4e12088cebb03e5041697d8c968207397c64e41018302061c0e940e39a9611ea050c3370ace0b0c7f8409182fa076c0e18935007a0ea48c7408f8dee50ca046c08d20761aac831408d8d4a1a9c81b407d8bf6416203dc2ab09c101ae09093df0a4a390202cc3b307bd00ee9fb93c68073044c5c74007800e00cc01d88bd007221748408006807700e442e8007210200ec0d18918807718f40034039822201640e4806b038a00ec0038039074e01ec58a88f90ba604044758d4e80f700ec40681ce80d701ec088808f0076071401c800715b22c54035407b8222023c0e2803b26be046a02cc03b00f602840468059038a00ec03e8091049a092c4548dd30e3a15c4988409180fa1fa4048407d811a016401d81c51bfe01f408d408d80b200ec3f481c500f6056404681af00fa038c0cd815a81c704c4476408d82b21fa404680918206066c09f408d80b2056404881c50076001c37f808d049a092c071812d1152257c6e981a905960a9416785bd0b7203640e981050ae234947ab412da95a001a071c50701c60714003812d10ce23f20acc0a1007501ee406850703750166283803b038a01640ac807b186e05aa0acc091101a4b7c3f48007147607d40cd81e2823700e40038c1500d5038e01d8111037e046c42d90870072001c0ac811701c600240d788f3100e23d20acc1c5055600e400386ff0a8a1cd439788f302e6241c36c815907660ee45e588e0839f024400481af11e64d2447a41b98202110a08dc1c90236073c4068039041206e4050c1c501420442104c091101a4b7c4b388ed07420ebc49181af115d078e4b381af027d01ee0e28007014201ec08141cf8072078c01c83a911aa024440692df11be0e841d788d7035e228a08dc1cf0076024440681c925be046c0fac007149e28ec4cb81af0205046e2428039074e20340e2803911f2046c1cf807d11c9078e1d488dc839f1fa40cd880d00720e7c49281bb00720eac0d788b0839300e41d388f0838b059c00341bf874e00e201dc03b007106ee01c81b9874e046a0d1c0070066001c31581670d1223f20cdc091011a4c9a0b5c80d0122046c0cd83a102d5066e40689250742046a0b5d2df124d046e048811a82b31c448e5815882b722d41d788f882b319a482388fc828b0aac08781b8823723c496f88f4811f00cc0034059949e001a01cc00702ce001c01c807b127900e64748059115a0e8448f935f11b1001e0038039115a01661d788e88073001c1d380e2800f001c4818007074e2522003c733000e00e401dc3a911b2235201cc00711b223a2003c111000e0234047803907321c1c7a440399bd606ac003811b00721cc401d94591562379c02c818280771cac398803b092e31dc9ef8ce1073631443818c0e80770484048808d011e128c7a58df7054e0a8c01d869d1eba3da48518f670e1a26fc4b18631136d00e639580390236001c0a281ed02e211fc7828ce10dde43da0a2c007023600e423f82e726be2eac9fc89e280731cac003808d0122023c7a583991eba069c155811b0e620234048808f1e963ee42cf8f691ece1c3401c89be823706bc088ced911d20e7c472410392520e8447c406b874e23e201cc0911362267c4b8803925da151c3f392ad12f9001e3958731000e01ac0d78111035206b408181af015e0712081c0a30152383c32f8ed30cc901ae398872b015e0244046806b0222040c3f381bb092604fa081c103126e0e7c49341038f7a02449828b9480d7001c398872b015202bc0d580e700d615dc2cd8547023605ac0a28103137a266c4bc8c6702b1040e048808d0926040c3f38ccd13310516048808d137e267c4be849325e24e1a08dc96b134e26ac4d882131325039e70780c880d7001c398872b0122) (ReplayFast.packedGroup 6 0x305405d8079256202146c880091bf5021603c8ce90db601440428da70e02216c402885d101a4ac40b380eb000606bc34640eb8af213b483d91050c76119c6d98dc11b69021603c80510e6a18ec6da4079873e0ea403c805125621cb430e80850c762ffa03ccdfb0f6a305c05d816700a218ec34681af00f211bc14f8e6280f30ee4004886d07ba0e9c39a80788177014437f8015132a36ec6fd868d035e02ec001885d025e1ff48d6821e817744049c040b780a202dc314862d206902de0288cbb0c822bd2018c0b90ba6498c97a8051213a02ec08c811f006232dc45d8cf3188202dc1b3811a816f02e405d8031196e310433488bb0c1a498c405802f0232047c2e9909d00a203ac04f81ed24420c1439a801b0d620f6c05b8bc1000200cc65d85fb0c5a4094573411b823631b48aa8b04806302e405d8119023e03ac2e9809f24c6324c018815524861a840f7801b05323a2c9ce80c907361c64a61411f8ba6027c08f85a30061047e97a8cb721821c5c6204119817202ec2e99263213a014497a809f0c8e00ac08f8575035a0594794811903261c24396872f0e2e2cac37a871b09ba198413f938f00022ba458281cf130a2c745a18e9f05de1a1c553881d172e06041764193817202ec08f81190ba615d497a92631e5200ac04f8165005a03ac72881930662314ca6a4193817202ec2e9811f0aea498c04f802b02ca03ac0d9873706ce2fac0c941b3817200ac05d811f0aea498c2e9809f02ca4bd47948e510232314c1bc411f8172498c86a85710ba64c44921871d0d16047c0d982990e320bf205cc5d3013e4bd457c847709de02e417f822b1ac23c7c98781b3036e1c747698c3b15161a820e4c0c716221e02086c28b1df503ae39587310e66498c028822702ea1d14075909d04662c12075c72b0ba6027c93192f50dd608b4075847927d20a1c2a3810d0391089e39585d324c64bd411386eb01d602ec794822d8ba61cac07580bb0e62027c93192f50aea03342a3808e81d71bac398926308ee3954277868f1a5e03ac3828f610a063ba498742278e561cc493192f50ba6427471b822d0aa633042e982268467174c26e811b09dd08b602880c70e8a1c2c63b8b04844f4fa4350408f80a2023c26e922d18c108765a08ea284131f1c02841f58c5a01420a2d05900ba3c02001c14500a2000c3988da10c7e2cca0d1c63100a10516001873100a20e9c64e863f1601041620f842711b50386312805080070384973872d000503860a280e100061c2408282bd00362e92082c1450346041497d41a383ea068c0a28e4d02ce038464b935f185107d61cf81450e12000c070801b1b35068e0a287090006038400d8bf6833702bc08581a71c910416384800300360382081d35f03e5000e00181671c99000e00181030c7a3932081c1031b422fc4070935f1295040e0828102828b39340a28c14820b39343178104832b18fc0284145806639320a0c33b033e0e7415780d9834e036207ac4c700a103ce207805081c303841d7944281c3504454940bd81fa16cc272405782a6272408b403b80762d8a028c0570e660144560838b01e6038461c80570dde1cac63286df0afe02f45058201073e308c38383df07662eea05ec0570aa602f2028c0e1017a014477240f3828203cc02b873101ea02f402b80e10dde51c4462805b11d60a1a05ec0570e6202f407acd67032a354a079c3a71ad102f6079814100ae02f46f28c5d1ba2377c0a28a0b0ffe1ff4411872b1bf203d46b44145828202f462e8be100ae03841c280f3028202f462e87310346066c1d08d33028a316c5cf8af08347015c395824b00ae03841c28141017a31740d18b7b067623da0d1c0bd0282015c39880f318ba2bc41d081451a6502f602b873101e6038437788c528e2174439586d3034605d41c2854d2542295445f80bd04ea021c15e8f01052640e476d82cb25a63d6ca24931f24ae12140fa41a381c251c40d1820919a2015ca3886ef0ba2231439886d303520ca4756818f0e150826a3880e10ba21564462805b01e6092c6fa82070d9e48b411641a380ae51c407088c500b61bbc2ac81a306b637cc04741a38ba208241398df481e7015c07980e1043a2314a38805b0d1e202c12b8f9481e7359c36981a30c66354a070c0f301c22aaa105c5d10dd6107c3878c7281c303cc10e80570dd630e410581c501c2359c46285d1013e107c1d08d150e1e238c3068a5481c33e54079820b038a337461c8335033635c43708d6500ae1cc46a980e11ad602942e58009158220244388853035e2d5a070c21d01e6082c0e28c3919ba359402b85d9035e358c8d0800901922b04233855301c2282a105c0f3187233746b2819b1ae20874113820b1ace08d43db8232846b203c0d78b631ac508ce37091a1046620b47f18fcb0a123422119c5c70b9635ac0d78c0d0192358c334846726cd082e11380f31872066c6b891a100ae1cc46a9812126be06bc10542279a1603ce079819b0e2903ce36983a718221b841dc80571dca3e5473082271ace18cc079422780ae1cc4090935f1aa6044c2d583170f3108760a092ae843713ac7f1420b9ad6358c6b2913b1ab905060d181411aa505169af814483471cc402b419b8e56015a0cac6330da5050631386d280af30140198e6102823b947ca935f00ae301209bc0a3026d)))) (q (q (ReplayFast.packedGroup 6 0x138c1429071025e00a40048e8315f5009e117935f0242043c3978103004e08aa117c121045b00ec0f7c3a704ad009e5a8872f071208b419d81ef28ba06ac0138878845b0e241c883cd03de16c443c422b89ba3b8209cc22b027220dc42582a51afa0a72115c66b0549066e39880050fb21cb444e819a80d701ac511413182621d72106c2530cda08e20bbcfb102ee3f620f9c1f3083e1f142a390be83e7144c6a441e98d7e068c2c441578afe0ee40ab41b9a2ee13920c2c731037607a40c281b903d207fc39884dd0842395a0f4c6a30372065426e842106bd06e639981b883c706ec58d81951a1906ee07081f5165906e615980e103ea1cd459641b789d6123a028c43700a106be21c8050835b10d4028419f88b201420b9c45700a101d603a805082e31194028415f88ba014203bc07700a1053e22f8050829b1154028414988c6014209dc4cb00a1047621d80508233158c282410f8ac611fa001c4770005042e23c800281e306ec08c400780c2001a05ac4f30169038e217842881ab0cfc08e40c39be22d32035c5e5143d00ee01d872d02e60654115403b80d605cc157803b01860aba059c4bd029901ae03581a3002901ae11a806b055e03540b9890f018606c40b98263029e09c4059903d00050356157806b0076043c0a492f4813b189c0a782b280671cb439a803280d70484035403b84fe4dd43968235000a1cd408b809d048e06bc001803b073a0cec06a403b852a00ea06acbdb049100ee06a81af00061cb439a809d048e045c0d881f3002a172c11a819b0076098a06ac7350e5a2272061c2ab018605cc002827f1756069c749930b0531030e13f935f268102ce0d7827e80fb3adc028407b947e273a035c22d07564dd2034d0c1047d014e0f48558800b1cb400280530e6a0272029c00500a603540af88bb01c5014e03483cb00a63a4c6704053800a01ac034833b07920f2c09b8a1d130a0b44029807d036e01ec605822901861c2c14b407d800a01ac0348137143a0cec0dc83cb1cc901a639a8399000a1cb40359177021601f40d780f100d211ea03ec649143901a64908e2122061bf48bb82b3005e008c27b83f308f2303c32680b30a22146c09d835900fa01a2085c72d0732042c0b8406b80d609fa002c72d0732001416a8323064a067c0b8c39717350016396800481bb13140284005800a0e6439a83b301ba078c0d68921056600542e4823d0dba05c41d38257038a10442f4827f105606bc84382830e2505c62e48289022e17a413f882b035e421c624800281bb09fc0d78005047a06c40f98015000600a405f84eb1551001600283990e6a09fc9ef81710d6a03720ffc63900a102fe05f8256835b08d41d3823a81bb01ac06e8e14813b09fc019c009006602bc15780050b3608bc59d87bb013a046a0aac1ad000500ce1578155006602fe1d3826280670554004803303ee06c40f980150b9606bc05f83a704e102fe0d88003027613b4234927d074e0ccc05f4155801207cc00a825704de01e40d88051081a07fc08f4033855e07cc0d880150b9600cc004833b035e000c23f813b0b3613b405f83a70476095c143820d0dbe28cc7c5927d056619a4407834706921be4584882d0bd23e6c2028a0502a902fe00181b1017e08d4131881110261b7c234883b10ee1c4c9a386528067002413883a7006506c65668244802b00540d842b5802a407206fc01501bd07de00a81f6841b005410640bf802a02fa159c01519750abe00a8aba855b00545db42a9802a0e8a152c0151c0100a600a8028853b00546cc4297802a29ea144c01522950a1e00a8ca2850b0054513413b802a04ea141c01519410a0600a874c84ff0054a3e427b802a3892138c015192109be00a8dae84db00546e3426b802a33e2131c01518e1097e00a8e0884af00546bc4253802a384a124c0151839091e00a8c80848b00546e14243802a33c2120c01519f508ee00a8dca8473005470b4237802a387211ac015199108ce00a8b5e845b005454f422b802a2c32113c015167d087e00a8b648417005470d41ed802a25ea0dfc399294506ce27a80028327391c13d86550b59062e0c58c03062e2f5a0c5c311062636f2064c6d10192223c90c80c88303152c5a38391109d00b6015801f005a39b20b3d36114590596992800282ab149c368411b8836046a099c5750005012e0258140825f102c028411f835e000a073c1ab0556039c0648663006e1764852411b8846238a08cc33b04960a9c62d912881d70cec0df8c84814f2f2c67080a7033d02ee1d3807881731cc426e40b7826601e2042c91d018d01e6019873100f236446ca8633166101e646080791b2a2d4c0198051010a18940e740858ba251c446288bb013e095c105922d0f8901e65a980791b220484508407980f22cc2019cd97002b00cc00a40798c6e365c31987311b2901262c793ac806337840b784f90a35006ea668dbe802b15440b380790dfe00540878689016d00563448079003600c40248669002a20bc93184050e6a02e4380800310ba216c3fe9087010901262e9809f00924bd2042c015230a054c7d28bee803701e437f8031002a293c042805b0856445400d81e320d502169318078806300c43448166806301e437f8085149e059c2e992630e86027c8c88d21071200c2042c0790dfe062c087906a80f3) (q (ReplayFast.packedGroup 6 0x3fd40b98ec682671b7436f81ce821f10a425f905280270944009810f11f504b609d85a8825306540ff8a5e824b07cc00a412381ba03d45fe411b8e560052087c0970af60a82086c01504fa5034365943882031394227820881b304ec07a8b58818b00cc77d80bb80660362059c2190b123c8a02cc19500b202cc0dd9112816706ec65c4059821a0654080805900ee07fc05d8c4b196208042e88745118a51c4759809f04323c2c04780b302422bba05dc01503fe01dc375810d032a0e9c0e28db5025217443a288c5018a3a3a02cc015021a0654080872b00b2043c05d83a7038a37246468cee821f323c6258cc702ae306a02cc0150dd61cac0878c8f1896331c100839f26720164619410f802a1bac39583a7038a04a41d08b0b00b2349a086c19503762b940ff8b21020700540f988c4820306544aa40eb802a1bac52a88c481cf3b3413b9471252503260648a4b14b503262c180c881bf01dc77d40db9dee3fcc146902e81b305c482b40d3800204343858c77006503363988014819315ec52240b98172005205fc733002902ce04480771dd502a636787be814700140668082813b2ef48304083836604ca040c0d70b41000e0018664802b005413f406582aa3c7a025c635033100ee901801b093d00de1c2854d006e00cc01d8efb1dfe053c9698ef880770e142a6814902e2414c9699056806f1cc439983850a9a05d401b801b1df613740a4904f093a3d542428c7720660a4c1648ce68037006c26e40378e661cc426e8485070a1cac2a68cad0b42154c0a6815f1df23c0424e84971cf63bf401b8041039e00ec29089bb1d461f9429a81890ece3a3c44f8eb2808317dc2fd8f0300020c0c34f403b839e160c26d403789ba125c77e8f01195a1cac37780370d961b342ec85d10bb604cc9c18a2916520a6c75380c320e500de2fa83ef096e019421984dd090a32b430a860f04b609d4069869d1d3a139477586471d66036c23681db0fc21f7c096915d05c611447548ef68067057c0cf8efe805306540d181f080133f743538fcc800b151c13f854700120aa42a38004804f414c77f817320ad005600282ae8017107421288e2800b0a040138015000a1cb40d182a4800b001439a81a7023e06ac00581bf072e00a40d880e7015200cc1e4813719c242b40e98a771c1e30fc37c81670192303c28a804b0232063c0c04033a1ee46fc01b4029800a002c0df83b3023e069c39a8027002a191c01483db21ee3bd418093df021e00cc01d854503ee0104234809d0cda4cc4893910e8077172c15e8393014600ec020c633046500ee336846904264384820902d203e161c2c281c503da0c6473e4033800a1cd4020826c8053191c0058397000a047c0d38735079200cc2a286fb007600a410584eb010500ee05782151ee231e2014c0050066151401380150b96047c051866d017e11a48708028806700ec05d800b0766047c1d38d7f0475002e00280330a8a047c00584ed008201e2005c0050066151408f8735004e0054005839d0b5a1b3c199833b03ee02cc04081b1047e02a2040c5cb107e203c439908f010102ce057811b27c9002e0028545023e069c39a8027002a0a5415581b10b9602cc005883d1076204c43a908f04be08e45df825281670a9c15180af1d36046c2534033823e001439a8027002a00cc979839d03620a8c0598083804e00542e5811f034e001439a803b00520e9c041860921c2095c2338e9b1c2902ce275820b0c66087a019c11f0456001401d839b0676047c39a8033101e21cc05981b101ce2eac233866925be08dc0e2948b048102ce439884d101e423c04093df060e0a94041856b01661ab2040c239041a095ca45826a8067009c01d833b002a02040d885cb074e00ca040c7b7000a009c01d8333034e1cd400a80a9047a0d340918029054a04a430d80df05660844675808081530494173403384763f8c121400b8c9e4f1c1064005823e1cdc0cd822d000a02740138015008209bc00581b10b9602a4407881110764f1c14a839d007600cc19d80290436090a005c57b000a0a7c54a8bab17960acc233866900164be498240a988d24c146e28dfd04f600240a940a3847208dc15681b6806f00dc733409d847601061d3803a804f047c013810326be06c4090804081070a941d3866d0475010601d81ef054a0e9c11d8227207a027403c40278e5e00ec081812126be047c013804101061bd419d8d9f28fe069c14a80a30566517434b80eb238624fc28740a38cd206c42e6864f054a0e9c14e883d04ae04e43f68469060e20e424940838712010404180a905b5020e08f80270082020c05180d88153040c08f935f0242043c397803b03624eac05f83a708d209b45e4826e81071cbc0688d43079e0b540ee82f90d921ca2020c11f0e5e0484081935f036200ec0208d43294a043c0414041849a092c081811f0e5e00ec9af81b10242043c02085d101060cec07589050aad020e1c483a704ae09bc234826d0992137482e4041849600ec159827901060e2415a8041074e090a041c6f50676367c1e689a50706020c6b682cf0201009e0818027080a15dc397803b26be06c409080a903de11a4152802924f2204414e87eb108508ae275802881531cbc9af8427083e1c840fe88e2804f4d7c0d8822f08d22d44090810f0e5e040c01380a90146) (ReplayFast.packedGroup 6 0x2ac06680bf165a02dc46381a3166d02c605580bf016203b406380cd165a04ec0038cad18ee00cc03c811b00ce16842bf8ec90d4e40e2076c0cf006601e43738195023601e40668dc90afe03b407588c50e0a10147c6806a81db07fc6da40cf819a065450b40b18a0e033405f80b1165a03260ba8058816305d405580cd008a02fc09d80071c9e1d2c48e949b21d2046c0dc80590392068c4718b370ba2027a055c0bf019e032406684dd000e02c4000811b0caa3b046db8ebb032603b459680db01560ed2064c0bf019a03244a9811b01e1032605f811b01e22cb409d80070372079c13e80bf18ee2cb402281bb06be078c09080c927ad03c606780bf01e2064c54c80d303421132078c045017e033c1ea80f11d823aec06d81f50a7903c600781211532034c6c5844c81df40cc0b99030819f033c02280ad832e067405640ed800e04ec1da82ec816302c407680b70276074470540ed965a38441308cf68163037407a80b1165902b678781d28143137400380ad01422f9c09d8be8819f2d04022401f80a2022c0448155019e007c753401784a2005c0768ff081b3014426e8163000d01160669425032a0112060c0c11131035e09d919a81a3050c10c810713823dd200cc2190166034402b813b000e393c00c810a81a3050c09c89c10c661afa065c741041d03260c58aed16720c5459640c1836a19c466b404b84b2012a056c0dd01ea048c0568dad165a0c4481840bb83ca40ca05bc0d909ba001a056c12f01ba054a055c0dd0159009e06680f1014900860178021004d02762bc8a9c808b01145938af6802b061400a4037806e005204bc5410029024ea44801480d7512400a4065a8720052031c6ef0029017e375801480a3154c00a4045874e29b201ec707002900ce2a68014804f0ac40fe402598b60442003c01500be009c2a6804501d6113c82b8033002a009c2a6805f008a03ac22790570e62000403180d1031a065c787819d00ca3ec47c48f5916863f6481b8109007a075c1708025000e06b4028815a804b0054013818d1f6206747ec81d7032e3e247878f59007a070c012804d00be1534075800101a2088412782bd25863e44132825d00d6073a003c16b035e001a022c01500be00040318025004e15342a98bfb1b16094482990bf057a415c10483eb031a065c787819d009a3ec47c48f591fb209540848045163e0884098405f802a009404380271dfe024c04b9119206e03bc2fa805f045215542a6827726d6035c16e830320921cac2d0906320c22f1c25d81e1030e019c06583170f86313c1e14097802a021c01b4093802a021c01b8eba804b00543988093012e40dc03281d5004a0002032c329057a3c3c0328f58804b005401294710e62025c81b832905ea4ef476e409781260a3c7fc4093802a009c2a680b7002a00943989471165a009c2aa806b01c22de2035c0150e622cb42c98015025a1cac033402580d6286c00a8ff900d6024c77f80270aaa0a842a681d5004a0a34000903705ea0ca4193872d078202ac04b4093802a009c2aa81971e1e06747ec81d3012501ae7fc802701a20af404e903701763d640358eff031a065c0ce8fb11f123f640eb83e51cfd01ae146806a81773c3c77f828d019a2cb400a80270aaa15343958028813b3fe404e8f591e1e3bfc1488015004e15542a680cd1db61cac04082f705f22f1c033409d802a1cc415e8ff900ca3bfc148806b802a009c2a980d1021e12146734065804e06340cb819d1ce638d47d88f891fb20bdc1a992c280ab39e473a402780aa414c0138149116e3bfa02ac015004e03448ff8eff018e0a4c1459037000203fc17a9240804f0054399806500d63e24068803f004e270c5474027804e505c03581d3002a3bfc035802700ca034402a80bb0e6248b49a18126804f070403285590a3a3f640358f8901a200fc5618eff004e039429b8fb103ae29348a8878b13590196032815720ae034401f809d023a030204ec00501a205b2032c0150a9e01ac398809d024a019482b8033240e47fc73a81e91fb1027600a854f000a01ac0b2872b01a2032404e406b802a034409a872b00d600142a785192406414c0a48eff240e267424f8ee1078228e45188a2f015715fc830406b802a04d4068814302ce1ccc2ac852b022a414c462814900d63bfc25380ab1b4504565c78569022a19fa0b3c13d0269055e00a80052406153c06893510e56290c830413d889e1134002949a826b415c9f7803281a3005409a8fd9027a0344133817502ae153c0ec4157826a3f6409e80d104ce05d40e58218827b04f40688eff0a6e02ea09ec1751a0504d60688eff02ea05f42738f89012a254410440d1802a05d49038f59026a3f649f79417011245b404586171f12414c00f8ff901a2033c81b81770aba05fca0e919902de1d841a786ef20ae418428e852d22ba1e5c1f584b7088e07e42fa8321000104d60ba88b6824f03b4641410b824e00fa051c13b1429010e021944c80cb00149694043914a010c0b280a307ea109c45d8064814700543818731036605942a780690306220c0514043914a005409e85530112146405f813500ce1c0c383895b036601a40ab804315323c7c9de8e4704ea4bfca8e810b0145055e0d980692766010e02182d882ab505c9f78164827300543998d4c816709a405941379fee))) (q (q (ReplayFast.packedGroup 6 0xd3c09e844d00460fa40448ef91d463c04747804700c2077c084815d0efa04fc111822500024ef47714027910a3b1a006c045005e01bc00a8033000a147400180cd01f2079c6568c770d3e01743628097006a0f6404c81a506764ef413c8a09187e43a4026800d004e280202ec06f0006018c29b852d0642034a026c07500ee01bc001834f0132069476f800d277a042404d82eb017612e469e815901b601f49498ab4805f03340178015008a11340028033293614dc03780f9010901160b88006805f0054019802f00e2031a017c15f005d010e04a81d2805f005428e8003069e010c2998fad005e00c47eb80e514a205ec8e340438086033400a800326aa011402680b9042e001a026c00300662e3c7c38df3084a3a940638b4715e5010e00a9059005e010c022c149209d010e0188fd7006600142b48429093a3e1c0488f54806300cc00181790f5100be03780c48057000c1a78fab1f0a3d4c9618fd4804b34dc0608f02802b000c00a8037004a0054028800300c6063478786c500620cec0b0809306fe0df460c93bd156a4fd4015802f01f6046408f80430a7601fc78c404385a6014440580cd014100c600a8f0f032e3cf41014025802a000c03180310086063485780870d8a00941bc87b11701010e00a8037000500d60018063004a025c3d883d88063000c00a804d006d00960018c19275e213a010c2190922011200ac0cd0ab200540108b41003d008622780c4802b156400a85590006079c656802100c600c404b86c507b20cec049837f016a08c49de802520ea02a2010c043019a00d402e8559004204ec003844f01f2137465681e70d3e2f1401885a1163a017c03389d30ce207ea033c00300c62af456a8121275e445405a90091f2e236a02fcfd71fb614847ce40218ab2017401a8043019a01ac0338dc91cd20084100811d089e10847eb805f043245fc56a406780d6017401a80cd0afe019c08e8dbd040201cc5964067806a01742bf806b0ab2010c066800300c6019c05c800701ba35dc1cf820115960cec5d990591e9e3f5a033c0cd00cd01ae2ac805d006a010c0668a6314ce036408e857f00cf113c2109059177a0f040b2899d020101762ac8043019a000c031805d0ba6113c0d4823111a640243d88105041232b40f3803107b2025a02ec035019a1a6406081bd141e2cd46d48077023a3c0c02e905a806b010c6c7807916ea03340e7855900f2019c100806b00062cb403b80810cd219dc71585d3089e06a41188034810304cc03c800306ee0e7c0d98d470126340c362406b827619c400380f903ce1a7c7ee40678ab2073c0668a4901b204ec338844f0842001c65681e70d3e168482d905520ca05cc2bd81551e05010e0458043148e2984529811d0afe031c033844f20b1019e2ac800300c62ef404093510366055419080691df650c400040438116020c7148db9113208042ac806700ee01ac047809d008501ae2bb8f4f00d5020e2ac808b01062cdc03c8da700ee04742bf8145177a4d440aa8efa81071564001806301062ef404081b30642440c4a340838ab2022c047808303ea2d9a041c11d013a15fc041815516ee10c406f408f811e3f6c1008b771c4601dc08e8144811f38c4780844f00ee416408e8b668117073c71d8db31cb62974100857f170601ce03b806b1c623d3c780406b9fb63acc1e0808a8007000c035803319a501ae9a9800280bf08243a5807c8097231400280cd011d01160fd8f748043226426e80a3000d003e00280330165000e00180ab019a011405f800f0066254c02585d1004203ac2f6830325a601aa025c11700be012c26e800700e603d46b9405f86520944150805f1fe2071c6d6404b806637540578dbf01a6391c025405f8652094415088491fe1003e05f800312a602fc0018117019a0324805400b819a001c0648162800702ac02280bf0162000c005800500660654066805f001e31dc0f38e4f0e9602dc2cb80ca816f51c4766870a801f033402f80b70242041c067800e816f03b406180ca80bf137407f80068017000c05880ab019a011405f80b70ab2002c26e80d9000e01dc06e813b1c0e33dc0a8821c8017011405f80ab0162000c05b8559019a231c00580cb01d202bc02f8dbf01a5017e05580cd0162000c05f8045016e1564463800b0196391c02f8e410452317a065c32904a2005c065820100ee3efc79e8ec680bf391c05f8045015602c400180b70ab2231c066805f18ee079c727874b27be50344f28016816f033402880b71c8e03c426e8c7703ce02b49ef802104ee3b34073802f217e04dc065831701de3baa078c0b700a20334003813b01e2041c07680c30652032c7f883a715dd041ea38812119ca45ca078c0cd01fd02de06680eb016e001c07880ff874e044a078c05101da030c19480ad0349030e0618e1528b20fcc51440ed9de6094205bcc77015a1c2a005c195000702ac066805f017e2cb405b813b000e079c00580510066046c00d80031ec2184a001c05f1c8e09dca06810d005600bc2ee811900061a72010d4711d9a03aa005c0bf019a2cb409d80070162031c727874b04023acc72780c7017e03343a5891d165a02dc022811b037205240e494630042002c2b440cfa40e0152058c0b1162603340ca8cee8163011405881c5000a014403c80ed019e054403b821c81db) (ReplayFast.packedGroup 5 0x53c353800700923baa00bc329002d002e063800300c60df41bc827511ce0334935801b000a112475a809f14ee009c63b800b01860ca2013c71f002d006e2ac9203003603642518e1521be3b6c00b4023804e000400180150026008c066806313be139426e8cad01f2176407b80d503a62e3c6c640278002000c0068013005607ac01383788057004c00a80010056000c031837906f601b47978ba28057000400680278c160312011c00300c60cec1ef814b1d95008604680591659007600183d9241a09d462a94028027005400080cd0006008426e81e7195a03e41ec802304e631dc01286cb00260194295801a8027008400080cd0006008c63b827306e200540f38cad07b2137407c800d13be050405380f714fe0074a38811f0026005a012c00301264bfc2ec8e030b2e0292011c001019a00840f38cad07b20054001801f280e024c4a885d9179d008600a8003001a0004062802129c22544a01940717d63152010c003001a031403186cf0a56159200fc00311a614b442740158006003e01b800d801a02b45a0400d800200843da81a3001a000406680fd0e960c7405e8021001e00542c48051031a31fc1eb8f0f165a4554079802b0e823fd200ac0cd0e96005400f8c7e802b03cc1eb8fd4801f03340078d0f1c7a3f6a006c001004203340068051002a31fc011802515b604ac6584025802a03340ff8b2c80470004066800d00a2005463f819d032e00cc010800300c63dd471e80f31f0a013c924833b215e051c1e09068802b035c003400d800e033400680148043000c03185d128e2027c2f6808701d62df46f9804a802b007c2ac4011819a003606b800e8003000c00a800500660334000800d240e4e2c8bf90d3010e03f4636890b000e38cc5ea800f0276015c740400d819a003400a8033000a00847478023001a000c0108e8f019a005428e834f004e14dc29784311d463c0477e80610212077c0ae84b322a2009463b80f903ce1a7c7758eb300223c0a012c00d000600540008021004e018c29590c1005a3be41a7851d1d1e14dc75181090a5e3c040ef815d0efa1d7c3ef84311dfa070406680071372336c3238e7b0d320734012402d800a0fc402d9253040e5242013c0c5001a000c0108e8f019a00541a7803109ba3acc24280271df212740218e7b10ae3a8a013c00d029a3bea010c0150066000c0008005005a4dda000c0cd001a0054019800100423bec062814d006213740208ef91d6607ec24e803903a5008e0078057140204ec7818dcf000d008600a8033240e001402a80cd002a00cc0028143004203840074001801a0054297853700661474013909d0006)) (q (ReplayFast.packedGroup 4 0x14b45d18cad0041001600f800180020044004821900060334031805901a22cb44e0800500d23efc014807a8003001c000800300c6002ca19853701d5002e00085d1000e000c1b8836f001600aa008c03f00120642003c0010006002c0038379280e0072003c001000609cc004800d0002033400880050206001c0098129018d004e10c891d14b207a401d807c800f137406c800700b2085a008c003019a00642ac85d128e2231404f82070095002e004800d019a32b400380c50022014a004c013002a000c0068001019a008c0058017003631dc65680f9004e0dbc01586cb0bb617443028059165a340c004800502d22ee40718a770e3e2ae409b401b83d6006a010c00300c60dbc2b280c48037000c013836f005618140624017819a008400b8c770652001c0b18de3000a340a00bc021019a000c00d800709ba32b4013827306de00ac36585d10bb2181400b93df004a2a5a015c00300c608145d140278006018c03686190a6e2e8a00dc0cd0006018c25e801a80430334001806301f23c2c003801b82c600842e881070c21002e0118013002a003400080cd00060de400580f91e16001c00d8163020e008629f8016803700040668015001a004c011800b01f23c2c010400b8006018c1be833f019a002c3b6891d171e4dbc02c8b2d0292) (ReplayFast.packedGroup 0 0x7a046c05f8003001e001c001800d019a018c00280010d96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42655 : (runProg 6 (evenMask 217) (s42655,get4 s42655 0) p42655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h77 h84 h90 h96 h100 h103 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u94 := (R u30 Z1500 30)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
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
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have good : Claims4 f s42655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,(R Z7568 u28 28),(R u1 Z3 1)⟩,⟨Z777,(R Z4798 u90 90),Z777,Z777⟩,⟨(R u65 Z1704 65),Z5302,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,(R Z5705 u100 100),Z2651,Z2651⟩⟩,⟨⟨Z166,Z3939,Z166,Z166⟩,⟨Z971,(R Z4924 u96 96),Z971,Z971⟩,⟨(R Z1922 u69 69),(R Z5380 u90 90),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2848,Z6725,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z369 71),(R Z4306 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5484,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6845 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z575,Z4595,Z575,Z575⟩,⟨Z1392,(R Z5177 u84 84),Z1392,Z1392⟩,⟨Z2411,(R Z5611 u96 96),Z2411,Z2411⟩,⟨Z3427,Z7121,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3758,(R Z7633 u28 28),(R u65 Z22 65)⟩,⟨Z811,(R Z4842 u100 100),Z811,Z811⟩,⟨Z1755,(R (R Z5327 u90 90) u96 96),Z1755,Z1755⟩,⟨(R u52 Z2670 52),Z5794,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z286,Z4046,Z286,Z286⟩,⟨Z1050,(R Z4951 u90 90),Z1050,Z1050⟩,⟨(R Z1973 u118 118),(R Z5396 u90 90),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2877 u103 103),Z6753,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4374 u100 100),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1207,(R (R Z5103 u84 84) u100 100),Z1207,Z1207⟩,⟨Z2207,(R Z5515 u96 96),Z2207,Z2207⟩,⟨(R u128 Z3247 128),Z6884,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u108 Z592 108),Z4650,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5195 u90 90) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2452 u103 103),(R Z5629 u96 96),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3519,(R Z7205 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,Z7722,(R u1 Z42 1)⟩,⟨Z877,Z4867,Z877,Z877⟩,⟨Z1788,(R (R Z5344 u90 90) u96 96),Z1788,Z1788⟩,⟨(R u52 Z2686 52),Z5842,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4142 u84 84) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,(R Z4990 u96 96),Z1079,Z1079⟩,⟨Z2036,(R Z5413 u90 90),Z2036,Z2036⟩,⟨(R u57 Z2947 57),Z6792,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z488,(R Z4451 u96 96),Z488,Z488⟩,⟨(R u121 Z1279 121),(R (R Z5126 u84 84) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,Z5540,Z2233,Z2233⟩,⟨Z3322,Z6939,Z3322,Z3322⟩⟩,⟨⟨Z652,(R Z4733 u84 84),Z652,Z652⟩,⟨Z1574,Z5228,Z1574,Z1574⟩,⟨(R u108 Z2498 108),(R Z5646 u96 96),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3609,Z7404,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R Z7760 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z4893,Z926,Z926⟩,⟨Z1831,(R (R Z5360 u90 90) u100 100),Z1831,Z1831⟩,⟨(R (R Z2767 u118 118) u125 125),Z5860,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4255 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5059 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5433 u96 96),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z3031 57),Z6815,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z525,(R Z4510 u100 100),Z525,Z525⟩,⟨Z1373,(R Z5151 u84 84),Z1373,Z1373⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R Z5589 u96 96) u100 100),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3375,Z7016,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z4762 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u30 Z1609 30),(R Z5253 u100 100),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2551 121),(R Z5686 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3665,Z7461,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3722,Z7583,(R u1 Z7 1)⟩,⟨Z783,Z4825,Z783,Z783⟩,⟨Z1714,Z5308,Z1714,Z1714⟩,⟨Z2657,Z5723,Z2657,Z2657⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z3979 u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u52 Z977 52),(R (R Z4939 u90 90) u96 96),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1928,(R Z5384 u90 90),Z1928,Z1928⟩,⟨Z2852,Z6733,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z389 1),(R Z4318 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1183,(R (R Z5084 u84 84) u90 90),Z1183,Z1183⟩,⟨Z2145,Z5495,Z2145,Z2145⟩,⟨Z3211,Z6851,Z3211,Z3211⟩⟩,⟨⟨(R u108 Z579 108),Z4610,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5181 u84 84),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2418,(R Z5615 u96 96),Z2418,Z2418⟩,⟨Z3470,(R Z7132 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,Z7668,(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4847 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u100 100),(R Z5332 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u52 Z2674 52),Z5806,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z290,Z4067,Z290,Z290⟩,⟨Z1056,Z4977,Z1056,Z1056⟩,⟨(R u7 Z1981 7),(R Z5400 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,Z6759,Z2888,Z2888⟩⟩,⟨⟨Z456,Z4399,Z456,Z456⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5113 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u108 Z2216 108),(R Z5519 u96 96),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R Z3263 u125 125),Z6889,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u77 Z629 77),Z4662,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5199 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5633 u96 96),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3546,(R Z7248 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R Z7736 u28 28),(R u65 Z62 65)⟩,⟨Z887,Z4873,Z887,Z887⟩,⟨Z1805,(R (R Z5348 u90 90) u96 96),Z1805,Z1805⟩,⟨Z2732,Z5846,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z316 7),(R Z4166 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1090 30),(R Z5001 u100 100),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2044,(R Z5417 u90 90),Z2044,Z2044⟩,⟨(R u121 Z2957 121),Z6799,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4463 u96 96),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u30 Z1294 30),(R (R Z5130 u84 84) u100 100),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u108 Z2272 108),Z5557,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3328,(R Z6972 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u30 Z669 30),Z4744,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1590,(R (R Z5235 u96 96) u100 100),Z1590,Z1590⟩,⟨(R u57 Z2509 57),(R Z5651 u96 96),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7418,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,Z7797,(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,(R Z4904 u84 84),Z940,Z940⟩,⟨Z1879,(R Z5366 u90 90),Z1879,Z1879⟩,⟨Z2825,Z5867,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4263 u90 90) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5066 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R Z5437 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),Z6824,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z535,Z4526,Z535,Z535⟩,⟨Z1377,(R Z5160 u84 84),Z1377,Z1377⟩,⟨(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R Z5593 u96 96) u100 100),(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R (R Z2319 u13 13) u46 46) u61 61)⟩,⟨Z3382,Z7026,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),(R Z4768 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z5265,Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5692 u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3672,(R Z7491 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R Z7590 u28 28),(R u1 Z13 1)⟩,⟨Z797,(R Z4832 u96 96),Z797,Z797⟩,⟨Z1729,(R (R Z5315 u90 90) u100 100),Z1729,Z1729⟩,⟨(R Z2661 u116 116),Z5744,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4003 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z986 52),(R Z4943 u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z1946 u46 46),(R Z5388 u90 90),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2862,Z6740,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z415 65),Z4342,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1193,(R Z5088 u84 84),Z1193,Z1193⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5503,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6860,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z583,Z4622,Z583,Z583⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5186 u84 84),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2427,(R Z5619 u96 96),Z2427,Z2427⟩,⟨Z3489,Z7152,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3782,(R Z7689 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),Z4852,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),(R Z5336 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u52 Z2678 52),Z5818,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R Z294 u69 69),Z4083,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1067,(R Z4982 u96 96),Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R Z5405 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u128 Z2913 128),Z6782,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z467,(R (R Z4423 u96 96) u100 100),Z467,Z467⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5118 u84 84) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u108 Z2221 108),(R Z5526 u100 100),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z6893,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u77 Z637 77),Z4671,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5203 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5637 u96 96),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3551,(R Z7252 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R Z7742 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4882,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1817 u103 103),(R (R Z5352 u90 90) u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5850,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4182 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,Z5036,Z1114,Z1114⟩,⟨Z2053,Z5421,Z2053,Z2053⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6806,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z503,(R Z4477 u100 100),Z503,Z503⟩,⟨Z1355,(R (R Z5135 u84 84) u100 100),Z1355,Z1355⟩,⟨(R u108 Z2281 108),Z5575,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3351,(R Z6992 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z689,Z4749,Z689,Z689⟩,⟨Z1595,(R Z5239 u96 96),Z1595,Z1595⟩,⟨(R u121 Z2535 121),(R Z5667 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,Z7437,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z155,Z3882,Z7803,Z155⟩,⟨Z954,(R Z4911 u84 84),Z954,Z954⟩,⟨Z1897,(R Z5371 u90 90),Z1897,Z1897⟩,⟨Z2830,Z6713,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z361 71),(R Z4275 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R Z5071 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),(R Z5441 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3055 121),Z6833,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z543,Z4551,Z543,Z543⟩,⟨Z1384,(R Z5166 u84 84),Z1384,Z1384⟩,⟨(R u77 Z2336 77),(R (R Z5597 u96 96) u100 100),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3388,Z7048,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R Z4785 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5277,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5697 u100 100),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3690,(R Z7512 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R Z7596 u28 28),(R u1 Z17 1)⟩,⟨(R Z807 u96 96),(R Z4836 u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1738,(R Z5323 u90 90),Z1738,Z1738⟩,⟨Z2665,Z5773,Z2665,Z2665⟩⟩,⟨⟨Z269,Z4022,Z269,Z269⟩,⟨Z1032,(R Z4947 u90 90),Z1032,Z1032⟩,⟨Z1954,(R Z5392 u90 90),Z1954,Z1954⟩,⟨(R Z2872 u103 103),Z6745,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4359,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1202,(R Z5095 u84 84),Z1202,Z1202⟩,⟨(R u108 Z2177 108),(R Z5511 u96 96),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u128 Z3243 128),Z6866,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u108 Z588 108),Z4635,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u77 Z1487 77),(R Z5191 u84 84),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2446,(R Z5625 u96 96),Z2446,Z2446⟩,⟨Z3503,Z7158,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,(R Z7694 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z4858,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,(R (R (R Z5340 u90 90) u96 96) u100 100),Z1770,Z1770⟩,⟨(R u52 Z2682 52),Z5837,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4126 u84 84) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1074 u69 69),(R Z4986 u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1996 7),(R Z5409 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6786,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z479,(R Z4442 u96 96),Z479,Z479⟩,⟨(R u57 Z1244 57),(R (R Z5122 u84 84) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2225 108),(R Z5530 u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3317,Z6898,Z3317,Z3317⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z4702,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1560,(R Z5207 u90 90),Z1560,Z1560⟩,⟨(R u128 Z2488 128),(R Z5642 u96 96),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3570,Z7273,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R Z7751 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4887,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u52 Z1824 52),(R (R Z5356 u90 90) u100 100),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2758,Z5855,Z2758,Z2758⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z4203 u96 96),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5041,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2071,Z5426,Z2071,Z2071⟩,⟨(R u57 Z3021 57),Z6810,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z517,(R Z4487 u100 100),Z517,Z517⟩,⟨Z1368,(R Z5141 u84 84),Z1368,Z1368⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5585,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3357,(R Z6996 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4755 u84 84) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1603 u96 96),(R Z5243 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2544 121),(R Z5677 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3649,(R Z7448 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z162,Z3895,Z7847,Z162⟩,⟨(R Z966 u84 84),(R Z4918 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1914,(R Z5376 u90 90),Z1914,Z1914⟩,⟨Z2838,Z6720,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z365 71),(R Z4291 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z5462,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R Z6840 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z548,Z4579,Z548,Z548⟩,⟨Z1388,(R Z5173 u84 84),Z1388,Z1388⟩,⟨Z2402,(R Z5606 u96 96),Z2402,Z2402⟩,⟨Z3415,(R Z7085 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z770,(R Z4793 u90 90),Z770,Z770⟩,⟨(R u65 Z1698 65),Z5289,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2620 52),(R Z5701 u100 100),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3696,(R Z7526 u28 28),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R Z7578 u28 28),(R u1 Z4 1)⟩,⟨Z779,Z4799,Z779,Z779⟩,⟨Z1706,Z5304,Z1706,Z1706⟩,⟨Z2652,(R Z5706 u100 100),Z2652,Z2652⟩⟩,⟨⟨(R Z188 u84 84),Z3947,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z973,Z4931,Z973,Z973⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5381 u90 90),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2849,Z6726,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z370 71),(R Z4307 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5486,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 (R u108 Z3103 108) 128),(R Z6847 u28 28),(R u128 (R u108 Z3103 108) 128),(R u128 (R u108 Z3103 108) 128)⟩⟩,⟨⟨(R u108 Z576 108),Z4599,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1393,(R Z5178 u84 84),Z1393,Z1393⟩,⟨Z2413,(R Z5612 u96 96),Z2413,Z2413⟩,⟨Z3428,(R Z7128 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3759,Z7636,(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4843 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R (R Z5328 u90 90) u100 100),Z1756,Z1756⟩,⟨(R u52 Z2671 52),Z5796,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z287,Z4055,Z287,Z287⟩,⟨Z1051,(R Z4953 u96 96),Z1051,Z1051⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5397 u90 90),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2878,(R Z6754 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z440,Z4379,Z440,Z440⟩,⟨Z1212,(R Z5104 u84 84),Z1212,Z1212⟩,⟨Z2209,(R Z5516 u96 96),Z2209,Z2209⟩,⟨Z3254,Z6886,Z3254,Z3254⟩⟩,⟨⟨Z593,Z4651,Z593,Z593⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5196 u90 90) u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2453 u103 103),(R Z5630 u96 96),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3521,(R Z7217 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z7724,(R u1 Z43 1)⟩,⟨Z879,Z4868,Z879,Z879⟩,⟨Z1789,(R (R Z5345 u90 90) u96 96),Z1789,Z1789⟩,⟨(R u52 Z2689 52),Z5843,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4150 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,(R Z4992 u100 100),Z1082,Z1082⟩,⟨Z2038,(R Z5414 u90 90),Z2038,Z2038⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6793,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4455 u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u121 Z1280 121),(R (R Z5127 u84 84) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z5541,Z2241,Z2241⟩,⟨Z3323,(R Z6949 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z663,(R Z4735 u90 90),Z663,Z663⟩,⟨Z1577,Z5230,Z1577,Z1577⟩,⟨(R u128 (R u108 Z2499 108) 128),(R Z5648 u96 96),(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,⟨Z3610,Z7412,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R Z7762 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4895,Z928,Z928⟩,⟨(R u52 Z1834 52),(R (R Z5361 u90 90) u100 100),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5861,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4258 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R (R Z5060 u84 84) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u103 103),(R Z5434 u96 96),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z3032 57),(R Z6819 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z526,(R Z4511 u100 100),Z526,Z526⟩,⟨Z1374,(R Z5152 u84 84),Z1374,Z1374⟩,⟨Z2295,(R (R Z5590 u96 96) u100 100),Z2295,Z2295⟩,⟨Z3376,Z7017,Z3376,Z3376⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R Z4763 u84 84),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1614,(R Z5256 u100 100),Z1614,Z1614⟩,⟨Z2556,(R Z5687 u100 100),Z2556,Z2556⟩,⟨Z3668,Z7468,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,Z7585,(R u1 Z9 1)⟩,⟨Z785,(R (R Z4826 u96 96) u100 100),Z785,Z785⟩,⟨Z1723,Z5312,Z1723,Z1723⟩,⟨Z2658,Z5733,Z2658,Z2658⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3990,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u52 Z980 52),(R (R Z4940 u90 90) u100 100),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1931,(R Z5385 u90 90),Z1931,Z1931⟩,⟨Z2855,Z6735,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z395 1),(R Z4322 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1184,(R (R Z5085 u84 84) u90 90),Z1184,Z1184⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5498,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3230,Z6856,Z3230,Z3230⟩⟩,⟨⟨Z580,Z4614,Z580,Z580⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5182 u84 84),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2423,(R Z5616 u96 96),Z2423,Z2423⟩,⟨Z3471,(R Z7134 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,Z7675,(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z4848 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),(R Z5333 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2675 52),Z5811,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z291,(R Z4070 u96 96),Z291,Z291⟩,⟨Z1058,(R (R Z4979 u96 96) u100 100),Z1058,Z1058⟩,⟨(R u7 Z1984 7),(R Z5401 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2897 52),Z6779,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z459,Z4407,Z459,Z459⟩,⟨(R Z1231 u84 84),(R Z5114 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2217 108),(R Z5520 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z6890,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u77 Z631 77),Z4663,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5200 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5634 u96 96),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3547,(R Z7249 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R Z7738 u28 28),(R u65 Z63 65)⟩,⟨Z897,Z4875,Z897,Z897⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5349 u90 90) u96 96),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2735,Z5847,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),(R Z4170 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,Z5016,Z1103,Z1103⟩,⟨Z2047,(R Z5418 u96 96),Z2047,Z2047⟩,⟨(R u121 Z2961 121),Z6800,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R Z4466 u96 96),Z493,Z493⟩,⟨(R u30 Z1305 30),(R (R Z5132 u84 84) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u108 Z2275 108),Z5564,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3333,Z6976,Z3333,Z3333⟩⟩,⟨⟨(R u77 Z679 77),Z4745,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1591,(R Z5236 u96 96),Z1591,Z1591⟩,⟨(R u57 Z2512 57),(R Z5652 u96 96),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7427,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,Z7798,(R u71 (R u65 Z126 65) 71)⟩,⟨Z941,(R (R Z4905 u84 84) u90 90),Z941,Z941⟩,⟨Z1893,(R Z5367 u90 90),Z1893,Z1893⟩,⟨Z2826,Z5868,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4266 u90 90) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5067 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z5438 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z6829 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z538,Z4527,Z538,Z538⟩,⟨Z1378,(R Z5163 u84 84),Z1378,Z1378⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R Z5594 u96 96) u100 100),(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨Z3384,Z7028,Z3384,Z3384⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z4771 u96 96),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u1 Z1663 1),Z5269,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,(R Z5693 u100 100),Z2596,Z2596⟩,⟨Z3675,Z7496,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7591 u28 28),(R u1 Z14 1)⟩,⟨Z799,(R Z4833 u96 96),Z799,Z799⟩,⟨Z1734,(R Z5319 u90 90),Z1734,Z1734⟩,⟨(R Z2662 u116 116),Z5750,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z247,Z4006,Z247,Z247⟩,⟨(R u52 Z989 52),(R Z4944 u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5389 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2864,Z6741,Z2864,Z2864⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4343,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1195,(R (R Z5089 u84 84) u96 96),Z1195,Z1195⟩,⟨(R u108 Z2164 108),Z5508,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6862,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z585 108),Z4623,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1447,(R Z5188 u84 84),Z1447,Z1447⟩,⟨Z2428,(R Z5620 u96 96),Z2428,Z2428⟩,⟨Z3498,Z7153,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R Z7690 u28 28),Z35⟩,⟨(R u65 Z851 65),Z4853,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5337 u90 90),Z1765,Z1765⟩,⟨(R u52 Z2679 52),Z5821,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R Z295 u69 69),Z4094,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1070 u69 69),(R Z4983 u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1992 7),(R Z5406 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2914,(R Z6783 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z470,(R Z4427 u96 96),Z470,Z470⟩,⟨Z1235,(R (R Z5119 u84 84) u96 96),Z1235,Z1235⟩,⟨(R u108 Z2222 108),(R Z5527 u100 100),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z6894,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u77 Z638 77),Z4674,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1553,(R Z5204 u90 90),Z1553,Z1553⟩,⟨(R u108 Z2485 108),(R Z5638 u96 96),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3563,(R Z7254 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R Z7743 u28 28),(R u65 Z67 65)⟩,⟨(R Z913 u84 84),Z4883,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1819,(R (R Z5353 u90 90) u100 100),Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),Z5851,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4187 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),Z5037,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2054,Z5423,Z2054,Z2054⟩,⟨Z3018,Z6807,Z3018,Z3018⟩⟩,⟨⟨Z512,(R Z4478 u100 100),Z512,Z512⟩,⟨Z1358,(R (R Z5136 u84 84) u100 100),Z1358,Z1358⟩,⟨(R u108 Z2284 108),Z5576,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3352,(R Z6993 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4750,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1600 u96 96),(R Z5240 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2538 121),(R Z5669 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3644,(R Z7444 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z156,Z3883,Z7809,Z156⟩,⟨Z958,(R Z4914 u84 84),Z958,Z958⟩,⟨Z1902,(R Z5372 u90 90),Z1902,Z1902⟩,⟨Z2832,Z6714,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z362 71),(R Z4279 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5072 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),(R Z5446 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3056 121),Z6834,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z545,Z4555,Z545,Z545⟩,⟨Z1385,(R Z5170 u84 84),Z1385,Z1385⟩,⟨(R u77 Z2339 77),(R Z5601 u96 96),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3390,Z7069,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4786 u90 90) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5279,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z5698 u100 100),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3691,(R Z7522 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,Z7605,(R u1 Z18 1)⟩,⟨(R Z808 u96 96),(R Z4837 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1743,(R Z5324 u90 90),Z1743,Z1743⟩,⟨(R u52 Z2667 52),Z5786,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z270,Z4026,Z270,Z270⟩,⟨Z1044,(R Z4948 u90 90),Z1044,Z1044⟩,⟨Z1957,(R Z5393 u90 90),Z1957,Z1957⟩,⟨(R Z2874 u103 103),Z6747,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u65 Z427 65),Z4362,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1203,(R Z5097 u84 84),Z1203,Z1203⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5512 u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u128 Z3244 128),Z6868,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z589,Z4639,Z589,Z589⟩,⟨(R u77 Z1490 77),(R Z5192 u84 84),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R Z2448 u103 103),(R Z5626 u96 96),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3505,Z7160,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,(R Z7696 u28 28),(R u1 Z39 1)⟩,⟨Z859,Z4862,Z859,Z859⟩,⟨Z1773,(R (R Z5341 u90 90) u96 96),Z1773,Z1773⟩,⟨(R u52 Z2683 52),Z5838,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4130 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1075 u69 69),(R Z4987 u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1997 7),(R Z5410 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6787,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z481,(R Z4443 u96 96),Z481,Z481⟩,⟨(R u121 Z1274 121),(R (R Z5123 u84 84) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,(R Z5531 u100 100),Z2226,Z2226⟩,⟨Z3318,Z6900,Z3318,Z3318⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z4706,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1562,Z5218,Z1562,Z1562⟩,⟨Z2489,(R Z5643 u96 96),Z2489,Z2489⟩,⟨Z3572,Z7275,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R Z7753 u28 28),(R u65 Z71 65)⟩,⟨Z917,Z4888,Z917,Z917⟩,⟨Z1825,(R (R Z5357 u90 90) u100 100),Z1825,Z1825⟩,⟨Z2761,Z5856,Z2761,Z2761⟩⟩,⟨⟨Z334,(R Z4206 u100 100),Z334,Z334⟩,⟨(R (R Z1128 u94 94) u118 118),Z5044,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2072,Z5429,Z2072,Z2072⟩,⟨(R u57 Z3022 57),Z6811,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z518,(R Z4494 u100 100),Z518,Z518⟩,⟨Z1369,(R Z5142 u84 84),Z1369,Z1369⟩,⟨(R u108 Z2291 108),Z5586,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3359,(R Z6998 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4756 u84 84) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1604 u96 96),(R Z5244 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2547 121),(R Z5679 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,(R Z7450 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z163,Z3899,Z163,Z163⟩,⟨(R Z967 u84 84),(R Z4919 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5377 u90 90),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2839,(R Z6721 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z366 71),(R Z4294 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z5471,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),(R Z6841 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z551,Z4581,Z551,Z551⟩,⟨Z1389,(R Z5174 u84 84),Z1389,Z1389⟩,⟨Z2404,(R Z5607 u96 96),Z2404,Z2404⟩,⟨Z3422,(R Z7097 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z771,(R Z4794 u90 90),Z771,Z771⟩,⟨(R u65 Z1700 65),Z5292,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2623 52),(R Z5702 u100 100),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3707,(R Z7528 u28 28),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z7581,(R u1 Z5 1)⟩,⟨Z780,(R Z4800 u96 96),Z780,Z780⟩,⟨Z1712,Z5305,Z1712,Z1712⟩,⟨Z2655,(R Z5707 u100 100),Z2655,Z2655⟩⟩,⟨⟨(R Z189 u100 100),Z3963,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u52 Z974 52),(R Z4937 u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1924,(R Z5382 u90 90),Z1924,Z1924⟩,⟨Z2850,Z6728,Z2850,Z2850⟩⟩,⟨⟨Z386,(R Z4310 u90 90),Z386,Z386⟩,⟨(R u71 Z1175 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,Z5491,Z2131,Z2131⟩,⟨(R u108 Z3107 108),Z6848,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z577,Z4602,Z577,Z577⟩,⟨Z1430,(R Z5179 u84 84),Z1430,Z1430⟩,⟨Z2415,(R Z5613 u96 96),Z2415,Z2415⟩,⟨Z3430,(R Z7129 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,(R Z7645 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z4844 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z5329 u90 90),Z1757,Z1757⟩,⟨(R u52 Z2672 52),Z5800,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z288,(R Z4058 u90 90),Z288,Z288⟩,⟨Z1053,(R Z4966 u96 96),Z1053,Z1053⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5398 u90 90),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u52 Z2884 52),Z6756,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z452,Z4383,Z452,Z452⟩,⟨Z1224,(R Z5109 u84 84),Z1224,Z1224⟩,⟨(R Z2210 u44 44),(R Z5517 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3255,Z6887,Z3255,Z3255⟩⟩,⟨⟨(R u77 Z626 77),Z4654,(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5197 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2454,(R Z5631 u96 96),Z2454,Z2454⟩,⟨Z3524,Z7220,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R Z7734 u28 28),(R u1 Z44 1)⟩,⟨Z882,Z4869,Z882,Z882⟩,⟨Z1790,(R (R Z5346 u90 90) u96 96),Z1790,Z1790⟩,⟨(R u52 Z2691 52),Z5844,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4154 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1084 30),(R Z4997 u100 100),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2041,(R Z5415 u90 90),Z2041,Z2041⟩,⟨(R u121 Z2955 121),Z6795,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4459 u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1282 u90 90),(R (R Z5128 u84 84) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2269 108),Z5549,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3325,(R Z6961 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u30 Z664 30),(R Z4738 u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1578,Z5231,Z1578,Z1578⟩,⟨(R u128 Z2500 128),(R Z5649 u96 96),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3611,(R Z7413 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R Z7767 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,Z4899,Z932,Z932⟩,⟨(R u52 Z1837 52),(R (R Z5362 u90 90) u100 100),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5864,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4259 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R (R Z5061 u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5435 u96 96),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u57 Z3033 57),Z6822,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z529,Z4518,Z529,Z529⟩,⟨Z1375,(R Z5155 u84 84),Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5591 u96 96) u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,Z7021,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z736 71),(R Z4765 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u30 Z1620 30),(R Z5257 u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2560,(R Z5688 u100 100),Z2560,Z2560⟩,⟨Z3670,Z7469,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R Z7588 u28 28),(R u1 Z11 1)⟩,⟨Z788,(R Z4829 u96 96),Z788,Z788⟩,⟨Z1724,(R Z5313 u90 90),Z1724,Z1724⟩,⟨Z2659,Z5736,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3998 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,(R Z4941 u90 90),Z982,Z982⟩,⟨Z1937,(R Z5386 u90 90),Z1937,Z1937⟩,⟨Z2856,Z6737,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z396 1),Z4330,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1187,(R (R Z5086 u84 84) u90 90),Z1187,Z1187⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5500,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3231,Z6857,Z3231,Z3231⟩⟩,⟨⟨(R u108 Z581 108),Z4618,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5184 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2425,(R Z5617 u96 96),Z2425,Z2425⟩,⟨Z3472,(R Z7136 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,Z7677,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4849,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u100 100),(R Z5334 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u52 Z2676 52),Z5816,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨Z292,(R Z4071 u96 96),Z292,Z292⟩,⟨Z1062,(R Z4980 u96 96),Z1062,Z1062⟩,⟨(R u7 Z1986 7),(R Z5402 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6780,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z461,Z4411,Z461,Z461⟩,⟨(R Z1232 u96 96),(R (R (R Z5115 u84 84) u96 96) u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u108 Z2219 108),(R Z5521 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z6891 u28 28),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R u77 Z632 77),Z4666,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5201 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5635 u96 96),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3548,(R Z7250 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R Z7740 u28 28),(R u65 Z64 65)⟩,⟨Z909,Z4876,Z909,Z909⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5350 u90 90) u96 96),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5848,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4177 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z5018,Z1105,Z1105⟩,⟨Z2048,(R Z5419 u100 100),Z2048,Z2048⟩,⟨(R u121 Z2962 121),Z6801,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z499,(R Z4471 u100 100),Z499,Z499⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5133 u84 84) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2278 108),Z5570,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3337,(R Z6982 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u77 Z680 77),Z4746,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1592,(R Z5237 u96 96),Z1592,Z1592⟩,⟨(R u57 Z2518 57),(R Z5657 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R Z7434 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,Z7800,(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,(R (R Z4908 u84 84) u96 96),Z942,Z942⟩,⟨Z1894,(R Z5369 u90 90),Z1894,Z1894⟩,⟨Z2827,Z5869,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z343 7),(R Z4271 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R Z5068 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z5439 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z6831,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z540,Z4539,Z540,Z540⟩,⟨Z1379,(R Z5164 u84 84),Z1379,Z1379⟩,⟨Z2332,(R (R Z5595 u96 96) u100 100),Z2332,Z2332⟩,⟨Z3385,(R Z7043 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),Z4778,(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u1 Z1666 1),Z5275,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z5695 u100 100),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3677,Z7498,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R Z7592 u28 28),(R u1 Z15 1)⟩,⟨(R Z805 u96 96),(R Z4834 u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1735,(R Z5320 u90 90),Z1735,Z1735⟩,⟨(R Z2663 u116 116),Z5751,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z267,Z4014,Z267,Z267⟩,⟨Z1023,(R Z4945 u90 90),Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5390 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2866,Z6742,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z421 65),Z4347,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,(R (R Z5090 u84 84) u100 100),Z1197,Z1197⟩,⟨(R u108 Z2166 108),(R (R Z5509 u96 96) u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6863,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z586,Z4626,Z586,Z586⟩,⟨Z1484,(R Z5189 u84 84),Z1484,Z1484⟩,⟨Z2439,(R Z5622 u96 96),Z2439,Z2439⟩,⟨Z3500,Z7155,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,(R Z7691 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4856,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1766,(R Z5338 u90 90),Z1766,Z1766⟩,⟨(R u52 Z2680 52),Z5822,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R Z296 u69 69),Z4099,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1072 u69 69),(R Z4984 u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1993 7),(R Z5407 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u128 Z2924 128),Z6784,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z473,(R Z4434 u96 96),Z473,Z473⟩,⟨(R u57 Z1239 57),(R (R Z5120 u84 84) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2223 108),(R Z5528 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z6895,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u77 Z641 77),Z4683,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1554,(R Z5205 u90 90),Z1554,Z1554⟩,⟨(R u128 (R u108 Z2486 108) 128),(R Z5640 u96 96),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,⟨Z3564,(R Z7256 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R Z7747 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4884,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1821 52),(R (R Z5354 u90 90) u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2745 u61 61),Z5852,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4191 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5039,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2055,Z5424,Z2055,Z2055⟩,⟨(R u57 Z3019 57),(R Z6808 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z514,(R Z4482 u100 100),Z514,Z514⟩,⟨(R Z1364 u28 28),(R (R Z5137 u84 84) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2287 108),Z5579,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3353,(R Z6994 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z705,(R Z4751 u84 84),Z705,Z705⟩,⟨(R Z1601 u96 96),(R Z5241 u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2541 121),(R Z5672 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R Z7445 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z160,Z3884,Z7824,Z160⟩,⟨Z961,(R Z4915 u84 84),Z961,Z961⟩,⟨Z1903,(R Z5374 u90 90),Z1903,Z1903⟩,⟨Z2834,Z6716,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z363 71),(R Z4283 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z5457,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3057 121),Z6836,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z546,Z4567,Z546,Z546⟩,⟨Z1386,(R Z5171 u84 84),Z1386,Z1386⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5602 u96 96),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3412,(R Z7072 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4787 u90 90) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5285,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z5699 u100 100),Z2613,Z2613⟩,⟨Z3692,(R Z7523 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7613,(R u65 Z19 65)⟩,⟨(R Z809 u96 96),(R Z4838 u100 100),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1744,(R Z5325 u90 90),Z1744,Z1744⟩,⟨(R u52 Z2668 52),Z5788,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z271,Z4038,Z271,Z271⟩,⟨Z1046,(R Z4949 u90 90),Z1046,Z1046⟩,⟨Z1963,(R Z5394 u90 90),Z1963,Z1963⟩,⟨(R Z2875 u103 103),Z6749,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R u65 Z428 65),Z4366,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1205,(R Z5101 u84 84),Z1205,Z1205⟩,⟨Z2189,(R Z5513 u96 96),Z2189,Z2189⟩,⟨(R u128 Z3245 128),Z6869,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u108 Z590 108),Z4642,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5193 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2449 u103 103),(R Z5627 u96 96),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3506,(R Z7192 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3808,Z7698,(R u1 Z40 1)⟩,⟨Z864,Z4863,Z864,Z864⟩,⟨Z1779,(R (R Z5342 u90 90) u96 96),Z1779,Z1779⟩,⟨(R u52 Z2684 52),Z5840,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4131 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R Z4988 u96 96),Z1076,Z1076⟩,⟨Z2030,(R Z5411 u90 90),Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6788,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,(R Z4447 u96 96),Z484,Z484⟩,⟨(R u121 Z1276 121),(R (R Z5124 u84 84) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,Z5533,Z2230,Z2230⟩,⟨Z3319,Z6910,Z3319,Z3319⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z4711,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1563,(R Z5222 u96 96),Z1563,Z1563⟩,⟨(R u128 Z2490 128),(R Z5644 u96 96),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3575,Z7398,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z7754 u28 28),Z88⟩,⟨Z919,Z4889,Z919,Z919⟩,⟨(R u52 Z1828 52),(R (R Z5358 u90 90) u100 100),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2764,Z5858,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z335 7),Z4215,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z5046,Z1129,Z1129⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5431 u96 96) u100 100),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u57 Z3029 57),Z6812,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z519,(R Z4499 u100 100),Z519,Z519⟩,⟨Z1370,(R Z5145 u84 84),Z1370,Z1370⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z5587 u96 96) u100 100),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3372,Z7003,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4758 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1605,(R Z5245 u96 96),Z1605,Z1605⟩,⟨(R u121 Z2548 121),(R Z5680 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R Z7452 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z164,(R Z3903 u84 84),Z164,Z164⟩,⟨(R Z968 u84 84),(R Z4920 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5378 u90 90),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2843,Z6723,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z367 71),(R Z4295 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z5479,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3069,(R Z6842 u28 28),Z3069,Z3069⟩⟩,⟨⟨Z557,Z4587,Z557,Z557⟩,⟨Z1390,(R Z5175 u84 84),Z1390,Z1390⟩,⟨Z2406,(R Z5609 u96 96),Z2406,Z2406⟩,⟨Z3424,Z7100,Z3424,Z3424⟩⟩,⟨⟨Z774,(R Z4796 u90 90),Z774,Z774⟩,⟨(R u65 Z1701 65),Z5295,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2625,(R Z5703 u100 100),Z2625,Z2625⟩,⟨Z3708,(R Z7530 u28 28),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,Z7582,(R u1 Z6 1)⟩,⟨Z782,Z4812,Z782,Z782⟩,⟨Z1713,Z5306,Z1713,Z1713⟩,⟨Z2656,Z5722,Z2656,Z2656⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z3978 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z976,(R Z4938 u90 90),Z976,Z976⟩,⟨Z1925,(R Z5383 u90 90),Z1925,Z1925⟩,⟨Z2851,Z6731,Z2851,Z2851⟩⟩,⟨⟨Z387,(R Z4311 u90 90),Z387,Z387⟩,⟨Z1182,(R (R Z5083 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2136,Z5493,Z2136,Z2136⟩,⟨(R u128 (R u108 Z3116 108) 128),Z6849,(R u128 (R u108 Z3116 108) 128),(R u128 (R u108 Z3116 108) 128)⟩⟩,⟨⟨Z578,Z4607,Z578,Z578⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5180 u84 84),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2417,(R Z5614 u96 96),Z2417,Z2417⟩,⟨Z3469,(R Z7130 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,(R Z7649 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z4846 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z5330 u90 90),Z1758,Z1758⟩,⟨(R u52 Z2673 52),Z5804,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z289,(R Z4059 u90 90),Z289,Z289⟩,⟨Z1054,Z4976,Z1054,Z1054⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5399 u90 90),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u52 Z2885 52),Z6757,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z453,Z4391,Z453,Z453⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5111 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2212 u44 44),(R Z5518 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3257,Z6888,Z3257,Z3257⟩⟩,⟨⟨(R u77 Z628 77),Z4659,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5198 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2463,(R Z5632 u96 96),Z2463,Z2463⟩,⟨Z3545,(R Z7238 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R Z7735 u28 28),(R u1 Z45 1)⟩,⟨Z885,Z4870,Z885,Z885⟩,⟨Z1791,(R (R Z5347 u90 90) u96 96),Z1791,Z1791⟩,⟨Z2719,Z5845,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),(R Z4162 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,(R Z5000 u100 100),Z1088,Z1088⟩,⟨Z2042,(R Z5416 u90 90),Z2042,Z2042⟩,⟨(R u121 Z2956 121),(R Z6796 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4462 u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u30 Z1293 30),(R (R Z5129 u84 84) u100 100),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u108 Z2271 108),Z5556,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3326,Z6964,Z3326,Z3326⟩⟩,⟨⟨(R u30 Z666 30),(R Z4739 u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1579,Z5233,Z1579,Z1579⟩,⟨Z2507,(R Z5650 u96 96),Z2507,Z2507⟩,⟨Z3613,Z7416,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,Z7777,(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,Z4902,Z938,Z938⟩,⟨Z1871,(R Z5363 u90 90),Z1871,Z1871⟩,⟨(R Z2771 u125 125),Z5866,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4262 u90 90) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5064 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z5436 u96 96),Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z6823,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z532,Z4523,Z532,Z532⟩,⟨Z1376,(R Z5159 u84 84),Z1376,Z1376⟩,⟨(R (R (R Z2318 u13 13) u46 46) u61 61),(R (R Z5592 u96 96) u100 100),(R (R (R Z2318 u13 13) u46 46) u61 61),(R (R (R Z2318 u13 13) u46 46) u61 61)⟩,⟨Z3380,Z7024,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z739 71),(R Z4766 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5261,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u52 Z2576 52),(R Z5691 u100 100),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3671,Z7490,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R Z7589 u28 28),(R u1 Z12 1)⟩,⟨Z795,(R Z4831 u96 96),Z795,Z795⟩,⟨Z1726,(R (R Z5314 u90 90) u96 96),Z1726,Z1726⟩,⟨(R Z2660 u116 116),Z5737,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4002 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z983 52),(R Z4942 u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5387 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2858,(R Z6738 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z402 1),Z4334,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1191,(R (R Z5087 u84 84) u90 90),Z1191,Z1191⟩,⟨(R (R Z2160 u44 44) u58 58),Z5502,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6858,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z582 108),Z4619,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5185 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2426,(R Z5618 u96 96),Z2426,Z2426⟩,⟨Z3475,Z7145,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R Z7688 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4850,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u100 100),(R Z5335 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2677 52),Z5817,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z293,Z4079,Z293,Z293⟩,⟨Z1064,(R Z4981 u96 96),Z1064,Z1064⟩,⟨(R u7 Z1987 7),(R Z5404 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u128 Z2912 128),Z6781,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z462,(R (R Z4422 u96 96) u100 100),Z462,Z462⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5117 u84 84) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2220 108),(R Z5523 u100 100),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z6892,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R u77 Z635 77),Z4670,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5202 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5636 u96 96),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3550,(R Z7251 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R Z7741 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4881,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5351 u90 90) u96 96),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5849,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4179 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z5020,Z1108,Z1108⟩,⟨Z2052,Z5420,Z2052,Z2052⟩,⟨(R u121 Z2963 121),Z6803,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z500,(R Z4474 u100 100),Z500,Z500⟩,⟨Z1341,(R (R Z5134 u84 84) u100 100),Z1341,Z1341⟩,⟨(R u108 Z2280 108),Z5571,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3341,Z6985,Z3341,Z3341⟩⟩,⟨⟨(R u77 Z683 77),Z4748,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1594,(R Z5238 u96 96),Z1594,Z1594⟩,⟨(R u57 Z2525 57),(R Z5661 u100 100),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3635,Z7436,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z7802,Z141⟩,⟨Z943,(R (R Z4909 u84 84) u100 100),Z943,Z943⟩,⟨Z1895,(R Z5370 u90 90),Z1895,Z1895⟩,⟨Z2829,Z5871,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z344 7),(R Z4274 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5070 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),(R Z5440 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),Z6832,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z541,Z4543,Z541,Z541⟩,⟨Z1381,(R Z5165 u84 84),Z1381,Z1381⟩,⟨(R u77 Z2334 77),(R (R Z5596 u96 96) u100 100),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3386,Z7046,Z3386,Z3386⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z4781,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u1 Z1672 1),Z5276,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5696 u100 100),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3689,(R Z7502 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R Z7594 u28 28),(R u1 Z16 1)⟩,⟨Z806,(R Z4835 u96 96),Z806,Z806⟩,⟨Z1736,(R Z5321 u90 90),Z1736,Z1736⟩,⟨(R Z2664 u116 116),Z5752,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z268,Z4018,Z268,Z268⟩,⟨Z1030,(R Z4946 u90 90),Z1030,Z1030⟩,⟨Z1951,(R Z5391 u90 90),Z1951,Z1951⟩,⟨Z2869,Z6743,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z422 65),Z4350,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1200,(R Z5094 u84 84),Z1200,Z1200⟩,⟨Z2171,(R Z5510 u96 96),Z2171,Z2171⟩,⟨(R u128 Z3242 128),Z6864,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u108 Z587 108),Z4627,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u77 Z1485 77),(R Z5190 u84 84),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2440,(R Z5623 u96 96),Z2440,Z2440⟩,⟨Z3501,Z7157,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,(R Z7692 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4857,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,(R Z5339 u90 90),Z1767,Z1767⟩,⟨(R u52 Z2681 52),Z5827,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R Z298 u69 69),Z4102,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1073 u69 69),(R Z4985 u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1995 7),(R Z5408 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6785,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z477,(R Z4439 u96 96),Z477,Z477⟩,⟨(R u57 Z1242 57),(R (R Z5121 u84 84) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2224 108),(R Z5529 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u128 (R Z3315 u96 96) 128),Z6896,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨(R u77 Z644 77),Z4691,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1557,(R Z5206 u90 90),Z1557,Z1557⟩,⟨(R u108 Z2487 108),(R Z5641 u96 96),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3566,Z7265,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R Z7749 u28 28),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),Z4886,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,(R (R Z5355 u90 90) u100 100),Z1822,Z1822⟩,⟨Z2757,Z5854,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z330 71),Z4199,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5040,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2070,Z5425,Z2070,Z2070⟩,⟨(R u57 Z3020 57),Z6809,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z515,(R Z4486 u100 100),Z515,Z515⟩,⟨(R Z1365 u28 28),(R Z5138 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5580,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3355,(R Z6995 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4752 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1602 u96 96),(R Z5242 u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 Z2542 121),(R Z5673 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R Z7446 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z161,Z3885,Z7834,Z161⟩,⟨(R Z964 u84 84),(R Z4916 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1905,(R Z5375 u90 90),Z1905,Z1905⟩,⟨Z2836,Z6718,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z364 71),(R Z4286 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z5461,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),(R Z6839 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z547,Z4570,Z547,Z547⟩,⟨Z1387,(R Z5172 u84 84),Z1387,Z1387⟩,⟨Z2401,(R Z5605 u96 96),Z2401,Z2401⟩,⟨Z3413,Z7075,Z3413,Z3413⟩⟩,⟨⟨Z758,(R Z4790 u90 90),Z758,Z758⟩,⟨(R u65 Z1695 65),Z5286,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2619 52),(R Z5700 u100 100),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3694,(R Z7524 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,Z7622,(R u65 Z21 65)⟩,⟨(R Z810 u96 96),(R Z4839 u100 100),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1746,(R Z5326 u90 90),Z1746,Z1746⟩,⟨(R u52 Z2669 52),Z5790,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z272,Z4042,Z272,Z272⟩,⟨Z1049,(R Z4950 u90 90),Z1049,Z1049⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5395 u90 90),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2876 u103 103),Z6751,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4371 u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1206,(R (R Z5102 u84 84) u96 96),Z1206,Z1206⟩,⟨Z2204,(R Z5514 u96 96),Z2204,Z2204⟩,⟨(R u128 Z3246 128),Z6875,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u108 Z591 108),Z4647,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5194 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2451 u103 103),(R Z5628 u96 96),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3517,Z7195,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,Z7713,(R u1 Z41 1)⟩,⟨Z875,Z4865,Z875,Z875⟩,⟨Z1787,(R (R Z5343 u90 90) u96 96),Z1787,Z1787⟩,⟨(R u52 Z2685 52),Z5841,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4138 u84 84) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R Z4989 u96 96),Z1077,Z1077⟩,⟨Z2035,(R Z5412 u90 90),Z2035,Z2035⟩,⟨(R u57 Z2946 57),Z6790,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4450 u96 96),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u121 Z1277 121),(R (R Z5125 u84 84) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2232,Z5539,Z2232,Z2232⟩,⟨Z3321,(R Z6936 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z4727,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1566,(R Z5223 u100 100),Z1566,Z1566⟩,⟨(R u128 (R u108 Z2497 108) 128),(R Z5645 u96 96),(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,⟨Z3606,(R Z7401 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R Z7756 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z4891,Z921,Z921⟩,⟨(R u52 Z1830 52),(R (R Z5359 u90 90) u100 100),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5859,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4223,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5432 u96 96),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u57 Z3030 57),Z6813,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z523,(R Z4506 u100 100),Z523,Z523⟩,⟨Z1372,(R Z5146 u84 84),Z1372,Z1372⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z5588 u96 96) u100 100),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3373,Z7009,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z4761 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u30 Z1608 30),(R Z5246 u96 96),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2550 121),(R Z5682 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,Z7454,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z165,Z3931,Z165,Z165⟩,⟨Z969,(R Z4921 u90 90),Z969,Z969⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5379 u90 90),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2847,Z6724,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z368 71),(R Z4303 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R (R Z5079 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z5480,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,(R Z6843 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z574,Z4594,Z574,Z574⟩,⟨Z1391,(R Z5176 u84 84),Z1391,Z1391⟩,⟨Z2407,(R Z5610 u96 96),Z2407,Z2407⟩,⟨Z3425,(R Z7118 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z775,(R Z4797 u90 90),Z775,Z775⟩,⟨(R u65 Z1703 65),Z5300,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z5704 u100 100),Z2632,Z2632⟩,⟨Z3710,Z7547,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42655 ok42655)
