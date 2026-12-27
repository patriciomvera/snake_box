import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32087 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 95119098552453) (lf 116561118134336) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687883331) (lf 8486511180285328752694) (lf 56630687883331) (lf 56630687883331)) (node (lf 15503777959) (lf 7305586274501646270484) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155211) (lf 15436144742) (lf 1155211) (lf 1155211)) (node (lf 102816082649251) (lf 7084306414808068325404) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 1117018059967332424) (lf 7449862223) (lf 7449862223)) (node (lf 16040911055) (lf 7969741125347505913888) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 1116992771199516683) (lf 12013707411) (lf 12013707411)) (node (lf 106114751733905) (lf 6863008542915004121128) (lf 106114751733905) (lf 106114751733905)) (node (lf 119311441748119) (lf 8855464099248444571744) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130777) (lf 7674737344151785357360) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214846491) (lf 105564391079976) (lf 2214846491) (lf 2214846491)) (node (lf 12550815914) (lf 7896161325630509187124) (lf 12550815914) (lf 12550815914)) (node (lf 140202833862871) (lf 7453367386077380771848) (lf 140202833862871) (lf 140202833862871)) (lf 3309873))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 16107044936) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 918836584605384762) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175112361) (lf 7674728321559367811092) (lf 16175112361) (lf 16175112361))) (node (node (lf 7527046286980976582794) (lf 864776894657298443) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 8264961085922410414108) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418185) (lf 8412724216084984234060) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191877809) (lf 7969759141945038684196) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136283269) (lf 136348770959432) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 954855485617012776) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 7231790284410349322248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3318163) (lf 8781541999571487998020) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 112161729380396) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608588390430) (lf 1080962874132348980) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510223393) (lf 5903624713299868942348) (lf 6510223393) (lf 6510223393)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 11543863340) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 126458065109076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980291) (lf 9371900858127027437632) (lf 13758980291) (lf 13758980291)) (node (lf 16040681643) (lf 8191102048734865047574) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695883) (lf 918826688060915723) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 1116978477548503068) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1117009263874228308) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 7305703377987562766374) (lf 1859795) (lf 1859795))) (node (node (lf 963857191810515078) (lf 123151745499147) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309031) (lf 8486322023603420708908) (lf 4228309031) (lf 4228309031)) (node (lf 136903762043093) (lf 7231844327605877866504) (lf 136903762043093) (lf 136903762043093)) (lf 3227927)) (node (node (lf 1008911880453079184) (lf 117659824472116) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033746499) (lf 864791190053584950) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 6125012663782550487052) (lf 15369789635) (lf 15369789635)) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 13691347020) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824393) (lf 17046683738) (lf 97318121824393) (lf 97318121824393)) (node (lf 130305886822541) (lf 116554273030216) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 7969930271034297679894) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 98960878764043) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446953) (lf 1008892084881145884) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307415701) (lf 9150621006130030886998) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 999892582073352234) (lf 7986798679) (lf 7986798679))) (node (node (lf 837756402512576650) (lf 105563585773596) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8120623145) (lf 7084369478396991160372) (lf 8120623145) (lf 8120623145)) (node (lf 794709) (lf 7305676339897124077576) (lf 794709) (lf 794709)) (lf 3309863)) (node (node (lf 55528894275619) (lf 125356540198966) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 954863182601158710) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 7231889365801174908940) (lf 15369543845) (lf 15369543845)) (lf 3391845)))) (node (node (node (node (lf 155659) (lf 3506545) (lf 155659) (lf 155659)) (node (lf 125905424130181) (lf 125357211287616) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821732469624815622) (lf 8855464076158700388406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941383) (lf 7305604288900155785236) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 16107044875) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 8412670172889455689804) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452495) (lf 891800691847708704) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161207443) (lf 105557948629003) (lf 14161207443) (lf 14161207443)) (node (lf 8855234388183685070992) (lf 8412535045109425029160) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441649815) (lf 9372063008604333998182) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826438225983) (lf 891820483057057854) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2080595991) (lf 117659019165736) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 8486457135990288580660) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699579599) (lf 8781532959386884407304) (lf 140202699579599) (lf 140202699579599)) (lf 3178809))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 117661435084876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453641) (lf 1116994970223067194) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664420122792) (lf 7674755343157132083220) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 385035) (lf 1080949681804935196) (lf 385035) (lf 385035)) (node (lf 130303739076749) (lf 7822257242551085383708) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553310987325458780586000) (lf 9371954907919625748556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16174948529) (lf 7969786163542802956324) (lf 16174948529) (lf 16174948529))) (node (node (lf 954862087049461892) (lf 112156226453515) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 6863008549520194945170) (lf 8265060171711282511912) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348821) (lf 6124994647185017716744) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 8191327254005001420868) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164884652048) (lf 123156845821996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362592289) (lf 8855446060660679245876) (lf 4362592289) (lf 4362592289)) (node (lf 123710025179297) (lf 6493920523659648335884) (lf 123710025179297) (lf 123710025179297)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 12214255627) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 14362034262) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 1116998268757950528) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857723052202) (lf 7969786155846221561878) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1433759) (lf 1035920282332479528) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 8265060165114212745244) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 8855446078252865290324) (lf 14430150867) (lf 14430150867)) (node (lf 2040053) (lf 972868784883220518) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 126453166162010) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 7822338316140471222316) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687700) (lf 6493992579054663139336) (lf 123159866687700) (lf 123159866687700)) (lf 3195163)) (node (node (lf 2885984291) (lf 126455917625396) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 9150449851752004452406) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 7305604284502109274124) (lf 15504007331) (lf 15504007331)) (lf 3342673))) (node (node (node (lf 9740205152083120300038) (lf 14362402902) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11879653541) (lf 136354475212896) (lf 11879653541) (lf 11879653541)) (node (lf 1062962225558880396) (lf 1117009263874179144) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503521126143398363182) (lf 6125039693076896153626) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10805715081) (lf 1026919680415924276) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491159056) (lf 1116978477548650524) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098995421161226388) (lf 1026943867054456922) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 7674737340853250474026) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214830107) (lf 117658213859356) (lf 2214830107) (lf 2214830107)) (node (lf 8120705065) (lf 8264961099116549947444) (lf 8120705065) (lf 8120705065)) (node (lf 696349) (lf 7231916385199915925512) (lf 696349) (lf 696349)) (lf 3195179)) (node (node (lf 55528894341157) (lf 139650191573046) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 8855392018564662329398) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 7674638245168773726220) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539301)))) (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 139650862661696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007486173379) (lf 9372062982216054931510) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870067985174806694) (lf 7305631310497920057364) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479126669) (lf 17046757502) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 7527082315773431414812) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 9371900864724097204300) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 7674728328156437577760) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 1026926274868150283) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 7084387486198430908456) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 5903588682303826657288) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310388959) (lf 972886377069330494) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375596055) (lf 126455112319016) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705591) (lf 963869282344288308) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621446814) (lf 8781541966586139164680) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3473723))) (node (node (node (lf 1597603) (lf 9060286475) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 126457528238156) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 954868679756546112) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355549839528) (lf 7305631311597431685142) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 81605370723245044590002182) (lf 774711497837576203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 864776896402423836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 8265105231896812109908) (lf 132506252353741) (lf 132506252353741)) (node (lf 1666396739890462770) (lf 7674728330355460833316) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256777031044682629126) (lf 1026932871938015243) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557072917) (lf 8412670153098246389800) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 7231799291609604079624) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 8191291226307494019142) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454623) (lf 136350985551916) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953452704) (lf 7896044233139708969014) (lf 12953452704) (lf 12953452704)) (node (lf 123709958062240) (lf 7453151215494289850380) (lf 123709958062240) (lf 123709958062240)) (lf 3342663))) (node (node (node (lf 73735) (lf 12885426187) (lf 73735) (lf 73735)) (node (lf 3288670245) (lf 131955757547606) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 9371954901322555981888) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941733) (lf 999881586957074454) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 1144006672784883723) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 9371864809538799108124) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 9150611997831264501844) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 7674728331454972461094) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 1117015862219309152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135252212596886) (lf 954857685043019820) (lf 135252212596886) (lf 135252212596886)) (node (lf 6376087627) (lf 7969732104954111623176) (lf 6376087627) (lf 6376087627)) (lf 3277089)) (node (node (lf 12013838499) (lf 102266795671606) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1008906378532159542) (lf 14161633475) (lf 14161633475)) (node (lf 195719848542276) (lf 7231844329804901122060) (lf 195719848542276) (lf 195719848542276)) (lf 3342681))) (node (node (node (lf 756683911430455428) (lf 1138778) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 136354743648356) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1117010363385823304) (lf 5436465223) (lf 5436465223)) (node (lf 16175194343) (lf 7674566195271317061658) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027071633) (lf 864791188308672519) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783081) (lf 6715389554328785485864) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232775721031) (lf 1144037459110920282) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 972874282441359408) (lf 17114783959) (lf 17114783959))) (node (node (lf 86322065875085) (lf 126454307012636) (lf 86322065875085) (lf 86322065875085)) (node (lf 1405189058061565992) (lf 9150449850652492824628) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 69825498701915) (lf 8191147077034557440008) (lf 69825498701915) (lf 69825498701915)) (lf 3375405)) (node (node (lf 88255274378863047984037892) (lf 116560715481146) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 8265105215404137693238) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911075) (lf 7674728317161321299980) (lf 16040911075) (lf 16040911075)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 737352) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035941177349128326) (lf 8412580091001303466042) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712081639) (lf 7969732111551181389844) (lf 16712081639) (lf 16712081639))) (node (node (lf 112711552966797) (lf 774704907143184412) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 7084369465202851627036) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1712209) (lf 1035940071327088716) (lf 1712209) (lf 1712209)) (node (lf 16175194349) (lf 6494001601647080685604) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136283283) (lf 116557292929096) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 8412580081105698816040) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 7969624018563054534664) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114710238) (lf 999917870841004094) (lf 17114710238) (lf 17114710238))) (node (node (lf 14966595743) (lf 98967589650476) (lf 14966595743) (lf 14966595743)) (node (lf 96111964126363120197550110) (lf 8855401024664405458996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 8191327221019652587528) (lf 1843297) (lf 1843297)) (lf 3309887))) (node (node (node (lf 2483101701) (lf 11274616843) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 117661971955796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 918839883140268096) (lf 1663051) (lf 1663051)) (node (lf 15906660523) (lf 6494001593950499291158) (lf 15906660523) (lf 15906660523))) (node (node (lf 1433745) (lf 864783491727163403) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 954848888547246108) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322190992) (lf 1008922871206723668) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007219) (lf 8191246171619522560036) (lf 2007219) (lf 2007219))) (node (node (lf 100615985488019) (lf 116557561413716) (lf 100615985488019) (lf 100615985488019)) (node (lf 134152566751380) (lf 7084369473998944649260) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526426865737) (lf 5903651732698609958920) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 8191327260602071187536) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454609) (lf 105565196386356) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953452704) (lf 864791188845625398) (lf 12953452704) (lf 12953452704)) (node (lf 1859683) (lf 8781316788803793485836) (lf 1859683) (lf 1859683)) (lf 3162443))) (node (node (node (lf 1122439) (lf 589835) (lf 1122439) (lf 1122439)) (node (lf 10920688686960707141640) (lf 15301640282) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 130305886871693) (lf 954875276826345544) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177933) (lf 7969876227838769135638) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957257) (lf 954857688331354156) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 8486457122796149047324) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 1144031961552732246) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147447) (lf 7969930279830390702118) (lf 8121147447) (lf 8121147447))) (node (node (lf 6862900449933387776138) (lf 92369446043676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3691421737) (lf 1035922479141044268) (lf 3691421737) (lf 3691421737)) (node (lf 794715) (lf 7231871349203642138632) (lf 794715) (lf 794715)) (lf 3162407)) (node (node (lf 15235080355) (lf 116560447045686) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 918834385582129206) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789637) (lf 7305649320498383061004) (lf 15369789637) (lf 15369789637)) (lf 3318163))) (node (node (node (lf 106507) (lf 15033524320) (lf 106507) (lf 106507)) (node (lf 10994520702000933650442) (lf 136355548954736) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989323) (lf 139646433181768) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735783) (lf 7674737332057157451802) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675923) (lf 100061598367755) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 6715425583125804515368) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151174) (lf 1144040757645852762) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 7674728336952530599984) (lf 16577650871) (lf 16577650871))) (node (node (lf 87971467575436) (lf 94569274638376) (lf 87971467575436) (lf 87971467575436)) (node (lf 34638576050203) (lf 1116991671688036404) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 936823494652968968) (lf 69825364451415) (lf 69825364451415)) (lf 3178801)) (node (node (lf 125905424130211) (lf 136351925076026) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276495052932) (lf 9371909859828724056118) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 7969930265536739541004) (lf 16040911047) (lf 16040911047)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 117660629778496) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687948871) (lf 8855446061760190873654) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526599) (lf 6125012668180596998164) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 15435874315) (lf 1269899) (lf 1269899)) (node (lf 12550791339) (lf 7527028272577902870556) (lf 12550791339) (lf 12550791339)) (node (lf 14027448523) (lf 1117024657037197384) (lf 14027448523) (lf 14027448523)) (node (lf 16040911023) (lf 7231916398394055458848) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 864793392365174842) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607913) (lf 7084369471799921393704) (lf 132504104607913) (lf 132504104607913)) (node (lf 122610110881991) (lf 9150666047623862812768) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905708437720) (lf 7969885249331675054128) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214846487) (lf 11274879016) (lf 2214846487) (lf 2214846487)) (node (lf 12550815898) (lf 954862083089530932) (lf 12550815898) (lf 12550815898)) (node (lf 123710025162911) (lf 7674728314962298044424) (lf 123710025162911) (lf 123710025162911)) (lf 3391797))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 16643981384) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 954865381624414266) (lf 48933166964805) (lf 48933166964805)) (node (lf 16711983273) (lf 7969876226739257507860) (lf 16711983273) (lf 16711983273))) (node (node (lf 7527046286980775231620) (lf 85770967253020) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 8412535038512355262492) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 8486511192379956658252) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177937) (lf 7231916400593078714404) (lf 16175177937) (lf 16175177937))) (node (node (lf 810733704834072708) (lf 954875276826345483) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388627) (lf 92365017120808) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 7305577260705321746440) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 7969930296323065118788) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777233) (lf 116559775957036) (lf 53328528777233) (lf 53328528777233)) (node (lf 96114251522628260181950494) (lf 1116991671688183860) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332287299617) (lf 6051198665889813790732) (lf 53332287299617) (lf 53332287299617)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 12080701492) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 131955623329876) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 8486466149786613104704) (lf 13893198019) (lf 13893198019)) (node (lf 15235375275) (lf 792716001950433302) (lf 15235375275) (lf 15235375275))) (node (node (lf 1302663) (lf 954855485616750603) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 7822338307344378200092) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1144030862041104468) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 7674638259462424887334) (lf 1859763) (lf 1859763))) (node (node (lf 963870385950048390) (lf 123154631229530) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309015) (lf 8412553061706957799468) (lf 4228309015) (lf 4228309015)) (node (lf 136904298930391) (lf 7305631303900850290696) (lf 136904298930391) (lf 136904298930391)) (lf 3277079)) (node (node (lf 1008911880453062800) (lf 12080332852) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13356277955) (lf 8265006136212335362102) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 6272586616372495335436) (lf 15369789603) (lf 15369789603)) (lf 3178833))) (node (node (node (lf 9740061023700435124228) (lf 14228185172) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879653543) (lf 125359358771296) (lf 11879653543) (lf 11879653543)) (node (lf 1062963875027697860) (lf 1008922871206674504) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 8191291199919214952470) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 98965375221812) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 1026906483659063324) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098997070630109380) (lf 9371981935014948159574) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986798647) (lf 7305793452179133595690) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 10469572636) (lf 1286173) (lf 1286173)) (node (lf 4362510377) (lf 819754093060210740) (lf 4362510377) (lf 4362510377)) (node (lf 794701) (lf 7674611221371986198536) (lf 794701) (lf 794701)) (lf 3326247)) (node (node (lf 29140078370853) (lf 126456051843126) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 8265096208204882935862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 7674611223571009454092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424613)))) (node (node (node (node (lf 286731) (lf 3539313) (lf 286731) (lf 286731)) (node (lf 99517413499013) (lf 126456722931776) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 9371972910223507357750) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941351) (lf 7674539170375017906196) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42334217805837) (lf 16107266160) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 7822194192156302082076) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 8486457149184428113996) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452463) (lf 972865486348337184) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013756563) (lf 105562444988480) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 8486322021404397453352) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804250415255) (lf 1103463281961631756) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884563640414) (lf 936856480001851454) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 4228112411) (lf 11275026472) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956091) (lf 8855392017465150701620) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699579551) (lf 7674737322161552801800) (lf 140202699579551) (lf 140202699579551)) (lf 3227961))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 13690945612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 9371972912422530613306) (lf 48933166964745) (lf 48933166964745)) (node (lf 131956832239784) (lf 5903651740395191353366) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 385055) (lf 1116978477548142603) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 837755298638151708) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901283135817486237712) (lf 9150611993433217990732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919390896) (lf 972867685371592740) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 954862087519248516) (lf 112159514902604) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1482805) (lf 8412634124301227360296) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 6272568599774962565128) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 8781623064364780814404) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207516225552) (lf 125355869110316) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356162593) (lf 9150593965840568942644) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 666609714825691148) (lf 123710025113761) (lf 123710025113761)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 12214951990) (lf 11074183301) (lf 11074183301)) (node (lf 3288670247) (lf 123159664394326) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 8412724209487914467392) (lf 44535388921869) (lf 44535388921869)) (node (lf 129757540335786) (lf 882787994900611094) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695903) (lf 1080956278606266408) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 8486421093999130017820) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 9150593983432754987092) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 999890383050096678) (lf 2007269) (lf 2007269))) (node (node (lf 50031738724379) (lf 136347495645195) (lf 50031738724379) (lf 50031738724379)) (node (lf 135801968320663) (lf 918828888023990316) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354006221012) (lf 7231862342004387381256) (lf 136354006221012) (lf 136354006221012)) (lf 3277083)) (node (node (lf 2886000675) (lf 131953475846196) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 9371810780636921724982) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 7453178237092054122508) (lf 1859779) (lf 1859779)) (lf 3490133))) (node (node (node (lf 92918464454789) (lf 14362435670) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342749833) (lf 139653010145376) (lf 11342749833) (lf 11342749833)) (node (lf 1062963875027648652) (lf 1144030862041055304) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13503584177088541343790) (lf 720660606935629850) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 11879456905) (lf 1080962874132037643) (lf 11879456905) (lf 11879456905)) (node (lf 97318524526761) (lf 9150593952646429409308) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098997070629994644) (lf 1035951066443415642) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16712130775) (lf 7969885246033140170794) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 10469720092) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405158271735988264) (lf 8412535051706494795828) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 630813) (lf 7305703361494888349704) (lf 630813) (lf 630813)) (lf 3244331)) (node (node (lf 55528894275589) (lf 105565599039546) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377247941) (lf 9150539923744552026166) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219110) (lf 7969786150348663422988) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3539315) (lf 548899) (lf 548899)) (node (lf 8412526040113757855906) (lf 13690830920) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023044291) (lf 864793387868880954) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175128805) (lf 7674566191972782178324) (lf 16175128805) (lf 16175128805))) (node (node (lf 112711552868493) (lf 17046683659) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510458404) (lf 7822230220953321111580) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714439) (lf 963882476483821644) (lf 16040714439) (lf 16040714439)) (node (lf 202317723713616) (lf 7674737335355692335136) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 46732801187861) (lf 1116998268757737483) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 9371783751342576058408) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 7231754255613330292744) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204243271902) (lf 999907975236206654) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375858207) (lf 131952670539816) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705567) (lf 8265105214304626065460) (lf 69823216705567) (lf 69823216705567)) (node (lf 1144037465621381278) (lf 7674755336560062316552) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3162431))) (node (node (node (lf 7158066364012550996100) (lf 10470088732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 131955086458956) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852041) (lf 105559156654144) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960227) (lf 6125057705276382412822) (lf 16040960227) (lf 16040960227))) (node (node (lf 1187979) (lf 810740295393411083) (lf 1187979) (lf 1187979)) (node (lf 1062946280693858444) (lf 8265006121918684200988) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556881) (lf 8412679184486756958292) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023669) (lf 7969876235535350530084) (lf 2023669) (lf 2023669))) (node (node (lf 10256777044238822162438) (lf 1080976068271767563) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1387137825643986964) (lf 8855446054063609479208) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882121) (lf 7305586267904576503816) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 8191327255104513048646) (lf 3162383) (lf 3162383))) (node (node (lf 106113677893777) (lf 139649520484396) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581232) (lf 8412553067204515938358) (lf 1581232) (lf 1581232)) (node (lf 123709957996704) (lf 7674512144379207122956) (lf 123709957996704) (lf 123709957996704)) (lf 3408201))) (node (node (node (lf 188423) (lf 12886040640) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 136353804124246) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082885) (lf 9371972915721065496640) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941709) (lf 1071939182068744214) (lf 1941709) (lf 1941709))) (node (node (lf 1140957193) (lf 810742494416699403) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 954848888949997596) (lf 16040452267) (lf 16040452267)) (node (lf 963886882651390098) (lf 9150666041026793046100) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8523817079) (lf 7969876236634862157862) (lf 8523817079) (lf 8523817079))) (node (node (lf 87421711769747) (lf 1144037459983581280) (lf 87421711769747) (lf 87421711769747)) (node (lf 1107986125593821334) (lf 8265096202707324796972) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087579) (lf 8191093033839028895752) (lf 6376087579) (lf 6376087579)) (lf 3293473)) (node (node (lf 15235063971) (lf 105565330604086) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 1116992771199664182) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542244) (lf 7305631306099873546252) (lf 195719848542244) (lf 195719848542244)) (lf 3359067))) (node (node (node (lf 92368171745412) (lf 15033171975) (lf 92368171745412) (lf 92368171745412)) (node (lf 90067113590792198824411146) (lf 139653278580836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 123151745499208) (lf 6376005711) (lf 6376005711)) (node (lf 17114734831) (lf 8191102050933888303130) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027202705) (lf 864791188308672523) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607919) (lf 7084324435803647606824) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775720983) (lf 1035953265466703962) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783927) (lf 999895880608235568) (lf 17114783927) (lf 17114783927))) (node (node (lf 88521223348365) (lf 131951865233436) (lf 88521223348365) (lf 88521223348365)) (node (lf 1405189058732671016) (lf 954862082686779444) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 69825498701911) (lf 8781442887394336833544) (lf 69825498701911) (lf 69825498701911)) (lf 3391789)) (node (node (lf 88255274414894044227608580) (lf 117660227125306) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026937276964839618) (lf 8412679167994082541622) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007367) (lf 7969876222341210996748) (lf 15504007367) (lf 15504007367)) (lf 3162479)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 15033172040) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575395639430) (lf 8486367067296275890234) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175128745) (lf 7305658332095684329492) (lf 16175128745) (lf 16175128745))) (node (node (lf 6346382602072256233604) (lf 810733698323546123) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 7527091322972686172188) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 1080976068271882316) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107217) (lf 747687702258040868) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99516339626117) (lf 125353386082376) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 9150449844055423057960) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 5682263782215928414216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 7674737355146901635140) (lf 3162371) (lf 3162371))) (node (node (lf 10671579287) (lf 100067101294636) (lf 10671579287) (lf 10671579287)) (node (lf 96114251527134608856891438) (lf 9371909858729212428340) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 53332690018385) (lf 8781623031379431981064) (lf 53332690018385) (lf 53332690018385)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 11275427880) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 14227816532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175202411205714526218) (lf 7896161332227578953792) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906463915) (lf 747680005676646422) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695889) (lf 92368037019688) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 85767947354140) (lf 4228259887) (lf 4228259887)) (node (lf 1080978823360118928) (lf 1026937269984641108) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023651) (lf 7969930278730879074340) (lf 2023651) (lf 2023651))) (node (node (lf 118209782145171) (lf 1008922874092453972) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098977826827436180) (lf 7896026213243641315372) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769417) (lf 6272586614173472079880) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 8781650092559614853200) (lf 3293455) (lf 3293455))) (node (node (lf 864779649745649808) (lf 12080185396) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1597507) (lf 7527136373262611120182) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 5682272791614206427148) (lf 6913040483) (lf 6913040483)) (lf 3195211))) (node (node (node (lf 1237127) (lf 1138760) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 15435874394) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323589) (lf 112156226453576) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177901) (lf 8781532967083465801750) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 94564040146955) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 8855392004271011168284) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530437) (lf 8486511197877514797142) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800679) (lf 8191291208715307974694) (lf 8523800679) (lf 8523800679))) (node (node (lf 711654513434574986) (lf 94568469331996) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8120623157) (lf 8486511174787770613804) (lf 8120623157) (lf 8120623157)) (node (lf 745557) (lf 7305658325498614562824) (lf 745557) (lf 745557)) (lf 3211559)) (node (node (lf 12013887651) (lf 117659958689846) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 8265060179407863906358) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789605) (lf 7969732107153134878732) (lf 15369789605) (lf 15369789605)) (lf 3490145))) (node (node (node (lf 221195) (lf 15301927012) (lf 221195) (lf 221195)) (node (lf 11745468587) (lf 139654083887216) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 1026943867054456904) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735759) (lf 8191291202118238208026) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1812127763) (lf 1035927976698888199) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 7084360464600666636328) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151126) (lf 1144046255204073562) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372063017957162926262) (lf 7969876242132420296752) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 86321998758028) (lf 98967321215016) (lf 86321998758028) (lf 86321998758028)) (node (lf 1414164371814629418) (lf 7822338320538517733428) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424664121374) (lf 972852292208803848) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211569)) (node (node (lf 99517413499043) (lf 139650460008506) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839556) (lf 1008906378532306998) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911015) (lf 8191291194421656813580) (lf 16040911015) (lf 16040911015)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 99517145063557) (lf 12885639232) (lf 99517145063557) (lf 99517145063557)) (node (lf 98530627489893313900199942) (lf 9150593966940080570422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526567) (lf 693635710636474388) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1400971) (lf 15436177510) (lf 1400971) (lf 1400971)) (node (lf 12550758563) (lf 7822176177757792567324) (lf 12550758563) (lf 12550758563)) (node (lf 14027448519) (lf 954875277229064268) (lf 14027448519) (lf 14027448519)) (node (lf 17114718415) (lf 7305703374689027883040) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403111059) (lf 102263910252602) (lf 10403111059) (lf 10403111059)) (node (lf 7084346957107568115856) (lf 819747495990444072) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122610110881943) (lf 9372026976508780085344) (lf 122610110881943) (lf 122610110881943)) (node (lf 1999084) (lf 7969930285327948841008) (lf 1999084) (lf 1999084))) (node (node (lf 4228128799) (lf 112161460944936) (lf 4228128799) (lf 4228128799)) (node (lf 12550750362) (lf 8265096207105371308084) (lf 12550750362) (lf 12550750362)) (node (lf 140202833862863) (lf 7969876220142187741192) (lf 140202833862863) (lf 140202833862863)) (lf 3473717))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 17046683720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 9371900854828492554298) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081577) (lf 7674737328758622568468) (lf 16712081577) (lf 16712081577))) (node (node (lf 253969) (lf 1026906486276390940) (lf 253969) (lf 253969)) (node (lf 130304007577765) (lf 9150404801462079504412) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 8855446073854818779212) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177905) (lf 7305703376888051138596) (lf 16175177905) (lf 16175177905))) (node (node (lf 954848892909928580) (lf 954875280517398604) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 1026913080728682536) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 7674512142180183867400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 8191291225207982391364) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293661) (lf 117659287601196) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 1144013269855060020) (lf 1581121) (lf 1581121)) (node (lf 12986944728738332016672) (lf 6124985642184786214924) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3293509))) (node (node (node (lf 10000375941) (lf 12080734260) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 136353669906516) (lf 26940786663461) (lf 26940786663461)) (node (lf 927853687049044106) (lf 9371909865326282195008) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 130857723248842) (lf 7231916392896497319958) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1433735) (lf 92365016858635) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 7896125283639350624284) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 8412724220483030745172) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 7969786164642314584102) (lf 1728691) (lf 1728691))) (node (node (lf 963870386419851398) (lf 125351037190155) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3691307031) (lf 864785691287486508) (lf 3691307031) (lf 3691307031)) (node (lf 136904298930389) (lf 7674566185375712411656) (lf 136904298930389) (lf 136904298930389)) (lf 3293463)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 8412580088802280210486) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 693631312589963276) (lf 1892579) (lf 1892579)) (lf 3211601))) (node (node (node (lf 9740205138888510980100) (lf 14227767307) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11342766217) (lf 126458870415456) (lf 11342766217) (lf 11342766217)) (node (lf 936861435992506508) (lf 1035944469373550664) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574823) (lf 8781587010278994346006) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456909) (lf 918833285130780683) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 1035913683048022044) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1098997070630109332) (lf 9372026971011221946454) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986667575) (lf 7674728333653995716650) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236565) (lf 112160655638556) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705077) (lf 7822239241346715402292) (lf 8120705077) (lf 8120705077)) (node (lf 794653) (lf 8781415865796572561416) (lf 794653) (lf 794653)) (lf 3522857)) (node (node (lf 55528357437477) (lf 131953610063926) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289283) (lf 8412670160794827784246) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 7969759128750899150860) (lf 1892455) (lf 1892455)) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 125906229502117) (lf 131954281152576) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 8855473083357955145782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 720657308400746516) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 80999653353768227677749252) (lf 16644104312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 774704903854850076) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 8855392030659290234956) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762097385646) (lf 999887084515213344) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161240211) (lf 918839882200645643) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497287824) (lf 9150404808059149271080) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 122609976631495) (lf 5460866824533992112136) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563640382) (lf 972885277557686334) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375596059) (lf 123156577386536) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956087) (lf 9150539922645040398388) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621446862) (lf 7969885227341442498568) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 123158993305676) (lf 100616656707747) (lf 100616656707747)) (node (lf 48933703852101) (lf 9371981919621785370682) (lf 48933703852101) (lf 48933703852101)) (node (lf 136354878750888) (lf 8191048005539336503318) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 647199) (lf 1116978478823964700) (lf 647199) (lf 647199)) (node (lf 1062946280693907620) (lf 7527136358968959959068) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461298454544) (lf 9150666036628746534988) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 999889283538468900) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1008918473160097803) (lf 1237015) (lf 1237015)) (node (lf 3557187621) (lf 8855355982071061905448) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882133) (lf 6493929528659879837704) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 7969903275824812474438) (lf 3293449) (lf 3293449))) (node (node (lf 106113677910173) (lf 126455380754476) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362477601) (lf 837769591081353270) (lf 4362477601) (lf 4362477601)) (node (lf 123709622460577) (lf 7231790286609372577804) (lf 123709622460577) (lf 123709622460577)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 12482723851) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 125358687682646) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 8486511185782886891584) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857051963562) (lf 891795194289569814) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695919) (lf 1116985074618007563) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 8855355975473992138780) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 9371954912317672259668) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 1071947978161766438) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 136348770959450) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 100617260679318) (lf 8265060173910305767468) (lf 100617260679318) (lf 100617260679318)) (node (lf 136354476007638) (lf 7305649318299359805448) (lf 136354476007638) (lf 136354476007638)) (lf 3178785)) (node (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 954863182198407222) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 7674539165976971395084) (lf 1859747) (lf 1859747)) (lf 3359063))) (node (node (node (lf 756683911430455428) (lf 1106010) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879653513) (lf 126459138850916) (lf 11879653513) (lf 11879653513)) (node (lf 1695823) (lf 117653784674376) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332299202606) (lf 7231844337501482516506) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14026940553) (lf 1116991672695062580) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783085) (lf 9371972895929856196636) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 1080987063388209242) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 891809487940730928) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 123155772080156) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511308769138041061416) (lf 9150404814656219037748) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1826911) (lf 7674638242969750470664) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 88253503491431971867082756) (lf 12482838586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 9371900852629469298742) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238163494748198) (lf 972854491232059404) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 14227767368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023109831) (lf 7822284280641524072506) (lf 127008023109831) (lf 127008023109831)) (node (lf 16711999717) (lf 7231862348601457147924) (lf 16711999717) (lf 16711999717))) (node (node (lf 95118293049477) (lf 17046790270) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458380) (lf 810733700873879580) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040845519) (lf 1008918473160212556) (lf 16040845519) (lf 16040845519)) (node (lf 202317723713584) (lf 7969885240535582031904) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 99516339626131) (lf 112155286896647) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 864783492264230952) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 7453115184498247565320) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114775790) (lf 1071965570347876414) (lf 17114775790) (lf 17114775790))) (node (node (lf 10805829787) (lf 136350717116456) (lf 10805829787) (lf 10805829787)) (node (lf 69823216672815) (lf 8412679166894570913844) (lf 69823216672815) (lf 69823216672815)) (node (lf 9371954918370892693662) (lf 7969930263337716285448) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3244351))) (node (node (node (lf 1089541) (lf 10470121500) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 136353133035596) (lf 127005338427555) (lf 127005338427555)) (node (lf 12101460473106039095364) (lf 1144019866924679232) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040960203) (lf 738672806421889046) (lf 16040960203) (lf 16040960203))) (node (node (lf 1187975) (lf 810740301231980584) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 9150449837458353291292) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 8855401042256591503444) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007267) (lf 7674737337554715590692) (lf 2007267) (lf 2007267))) (node (node (lf 10256777044239291965446) (lf 1144026463994478603) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 99517816152213) (lf 8486529186987256873000) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332425) (lf 7674521149379438624776) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 8781623065464292442182) (lf 3211535) (lf 3211535))) (node (node (lf 123705863938193) (lf 100067638165556) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581216) (lf 8486340043499488362550) (lf 1581216) (lf 1581216)) (node (lf 1013431976446263456) (lf 7969660049559096819724) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424585))) (node (node (node (lf 319495) (lf 589831) (lf 319495) (lf 319495)) (node (lf 2751766537) (lf 139652339056726) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323595) (lf 9371981922920320254016) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941677) (lf 7305793441184017317910) (lf 1941677) (lf 1941677))) (node (node (lf 2214731785) (lf 819749693805658123) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 8265096193911231774748) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1080981565830021206) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 7674737338654227218470) (lf 8121147495) (lf 8121147495))) (node (node (lf 102815008792731) (lf 1080989262411497483) (lf 102815008792731) (lf 102815008792731)) (node (lf 135252212498582) (lf 8486466138791496826924) (lf 135252212498582) (lf 135252212498582)) (node (lf 52232909840411) (lf 6494001586253917896712) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)) (node (node (lf 11476983971) (lf 12214403126) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1144014369366540342) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603336999258325028) (lf 7674566187574735667212) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162463))) (node (node (node (lf 92368641532038) (lf 15033491552) (lf 92368641532038) (lf 92368641532038)) (node (lf 10994466657705893576714) (lf 136354877866086) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 126450683035720) (lf 7449747535) (lf 7449747535)) (node (lf 16175194319) (lf 972862187813453850) (lf 16175194319) (lf 16175194319))) (node (node (lf 7674638256168252833928) (lf 100060390408203) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766697) (lf 774711499716657192) (lf 106114751766697) (lf 106114751766697)) (node (lf 48934106488855) (lf 1144039658134208602) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 7305793455477668479024) (lf 16577781975) (lf 16577781975))) (node (node (lf 720662262378037388) (lf 136349911810076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1405189058732654632) (lf 98962086887476) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 53332690001951) (lf 882780298319216648) (lf 53332690001951) (lf 53332690001951)) (lf 3457325)) (node (node (lf 95119098552483) (lf 12482986042) (lf 95119098552483) (lf 95119098552483)) (node (lf 954875284410613892) (lf 8486466144289054965814) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007335) (lf 7674737324360576057356) (lf 15504007335) (lf 15504007335)) (lf 3244399)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 15301640264) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442438) (lf 9150449853951027707962) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16711999657) (lf 7305793440084505690132) (lf 16711999657) (lf 16711999657))) (node (node (lf 7526974222789667537028) (lf 819740897712504843) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 7822239228152575868956) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 1117004865827717196) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194321) (lf 7674593222366639472676) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108525670533) (lf 126452897726536) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 9371810772940340330536) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 5903624711100845686792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3187075) (lf 7969885260326791331908) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 105564659515436) (lf 14966579355) (lf 14966579355)) (node (lf 96114251527134608856891422) (lf 1008905279020679220) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 53332690018337) (lf 5534689831825006821388) (lf 53332690018337) (lf 53332690018337)) (lf 3473729))) (node (node (node (lf 9463472261) (lf 11543830572) (lf 9463472261) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 123159530176596) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175256455500754599946) (lf 954868680159297600) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878283) (lf 7305658333195195957270) (lf 16040878283) (lf 16040878283))) (node (node (lf 1302667) (lf 92363808899083) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 1008892084880998428) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670224) (lf 1035944469373599828) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023635) (lf 792724798043455526) (lf 2023635) (lf 2023635))) (node (node (lf 118209782210711) (lf 1026938369496236043) (lf 118209782210711) (lf 118209782210711)) (node (lf 134152566636692) (lf 819749696221659180) (lf 134152566636692) (lf 134152566636692)) (node (lf 12691792317210438565960) (lf 7674539163777948139528) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326223)) (node (node (lf 1008894837821505680) (lf 112162266251316) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294659) (lf 7822284278442500816950) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 7231799293808627335180) (lf 15504023779) (lf 15504023779)) (lf 3244363))) (node (node (node (lf 1368199) (lf 13691314252) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 16107044954) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 1008918473160097864) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 7674737329858134196246) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 819754091852234763) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 9150539909450900865052) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530389) (lf 8855446079352376918102) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800663) (lf 7969786166841337839658) (lf 8523800663) (lf 8523800663))) (node (node (lf 837756402579759242) (lf 98966515908636) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4362526761) (lf 8855473077860397006892) (lf 4362526761) (lf 4362526761)) (node (lf 745549) (lf 7674593206973476683784) (lf 745549) (lf 745549)) (lf 3227943)) (node (node (lf 15235113123) (lf 12214550582) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 8412634131997808754742) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676933) (lf 8191102043237306908684) (lf 15906676933) (lf 15906676933)) (lf 3514795))) (node (node (node (lf 352267) (lf 15301640203) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 139654620758136) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 1035951066443415624) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735727) (lf 747685503234785312) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10134659219) (lf 1080963975187660854) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 810740297943646248) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038389123694614) (lf 1144050653250650202) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2039929) (lf 8191237171017337569328) (lf 2039929) (lf 2039929))) (node (node (lf 87971467526284) (lf 100066832859176) (lf 87971467526284) (lf 87971467526284)) (node (lf 1414164371814629402) (lf 918833286070501428) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424395685918) (lf 999873890375680008) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244337)) (node (node (lf 125906229436579) (lf 12885491776) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1116992771199811638) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 5682272796012252938260) (lf 16577781959) (lf 16577781959)) (lf 3342703))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 125906229469349) (lf 123158187999296) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 9371954895824997842998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 7231817312605183361044) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 16107233392) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 9150341751067296202780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 8265096220299510841420) (lf 14966989007) (lf 14966989007)) (node (lf 17114718383) (lf 7969786161343779700768) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 1008908580441292858) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497320616) (lf 819747497198403624) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 135804250415303) (lf 9372063005305799114848) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 8191291214212866113584) (lf 2089087) (lf 2089087))) (node (node (lf 6375612447) (lf 116559507521576) (lf 6375612447) (lf 6375612447)) (node (lf 102816283967642) (lf 8412670159695316156468) (lf 102816283967642) (lf 102816283967642)) (node (lf 140202833862815) (lf 8191237149027105013768) (lf 140202833862815) (lf 140202833862815)) (lf 3522869))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 116561923440716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 9371909862027747311674) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355549855972) (lf 7969885233938512265236) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 647185) (lf 1035913685531148316) (lf 647185) (lf 647185)) (node (lf 130304007577741) (lf 9371765730346996776988) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192721) (lf 9150593979034708475980) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 7674638258362913259556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 954862087519248530) (lf 963882476215304203) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824083) (lf 7822338313941447966760) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 8191020976244990836744) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 8781587035567761784900) (lf 3178761) (lf 3178761))) (node (node (lf 10625612834976808796176) (lf 11543461932) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592305) (lf 8486511179185817124916) (lf 4362592305) (lf 4362592305)) (node (lf 123710025179345) (lf 6272559594774731063308) (lf 123710025179345) (lf 123710025179345)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 12214919222) (lf 11074117765) (lf 11074117765)) (node (lf 2751782949) (lf 139652204838996) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1008911876090445888) (lf 1679437) (lf 1679437)) (node (lf 130857723248810) (lf 7305703369191469744150) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1695879) (lf 1026913083346157608) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 918820091930968092) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 8486511196778003169364) (lf 5839151123) (lf 5839151123)) (node (lf 1108019663920054450) (lf 891803990382592038) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7896026205551422750854) (lf 125353654517850) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 1035922479140896812) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570708) (lf 6125057697579801018376) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326231)) (node (node (lf 2617548835) (lf 125356405981236) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 8486367065097252634678) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 7231817308207136849932) (lf 15504007363) (lf 15504007363)) (lf 3244369))) (node (node (node (lf 79791760605864921497911300) (lf 14228217940) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 131956428636256) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062963875027697804) (lf 1080980466318344264) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826572574799) (lf 8781623039076013375510) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14026940557) (lf 1008905279020367883) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191824) (lf 1080949679992815644) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9002984002601856041108) (lf 9372062999808240975958) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114800375) (lf 7969876238833885413418) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888236557) (lf 116558702215196) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120606761) (lf 819754094268170292) (lf 8120606761) (lf 8120606761)) (node (lf 696397) (lf 792708305369038856) (lf 696397) (lf 696397)) (lf 3162411)) (node (node (lf 55528894308389) (lf 136351656640566) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 8486457137089800208438) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 7453277316283856453644) (lf 61029808136231) (lf 61029808136231)) (lf 3506533)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 136352327729216) (lf 125906229436549) (lf 125906229436549)) (node (lf 118211393151171) (lf 9371981917422762115126) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805189808295) (lf 7231844334202947633172) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293082253) (lf 16644137080) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 6715425576528734748700) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 9150539935839179931724) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 7305793446681575456800) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 105559156588555) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827363070096) (lf 9371765736944066543656) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122609976631447) (lf 5682227753418909384712) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884563509310) (lf 936857579513495614) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228112407) (lf 125355600674856) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956063) (lf 9371900851529957670964) (lf 69823350956063) (lf 69823350956063)) (node (lf 1008928926440472734) (lf 8191246156226359771144) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 125358016593996) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 9372062984415078187066) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355549855912) (lf 720658407912374294) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 647215) (lf 1144000076588236828) (lf 647215) (lf 647215)) (node (lf 1062946280693907596) (lf 7822284264148849655836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573325) (lf 963886874530332756) (lf 123709085573325) (lf 123709085573325)) (node (lf 811059) (lf 7305793448880598712356) (lf 811059) (lf 811059))) (node (node (lf 10256632915856606773254) (lf 1008918476045942860) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557187605) (lf 7896161319033439420456) (lf 3557187605) (lf 3557187605)) (node (lf 53332287348809) (lf 675614715057192968) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 7969930297422576746566) (lf 3326217) (lf 3326217))) (node (node (lf 123705863954589) (lf 131952938975276) (lf 123705863954589) (lf 123705863954589)) (node (lf 1441187619047604256) (lf 7822257256844736544822) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709958062288) (lf 7305577262904345001996) (lf 123709958062288) (lf 123709958062288)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 12886007872) (lf 13221798021) (lf 13221798021)) (node (lf 2751782921) (lf 126458199326806) (lf 2751782921) (lf 2751782921)) (node (lf 5436448837) (lf 8855446067257749012544) (lf 5436448837) (lf 5436448837)) (node (lf 1974509) (lf 972859988790198294) (lf 1974509) (lf 1974509))) (node (node (lf 7600842271574581133446) (lf 1144006673389568040) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 9150503880653881835548) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 8855464092651374805076) (lf 14430134467) (lf 14430134467)) (node (lf 2007221) (lf 7305793449980110340134) (lf 2007221) (lf 2007221))) (node (node (lf 85232590831888008332066826) (lf 139647305891930) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135252212596902) (lf 7896161321232462676012) (lf 135252212596902) (lf 135252212596902)) (node (lf 136354476007636) (lf 7674584199774221926408) (lf 136354476007636) (lf 136354476007636)) (lf 3244321)) (node (node (lf 11476967587) (lf 139650057355316) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 100061598515254) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 720652910354235404) (lf 1876069) (lf 1876069)) (lf 3424599))) (node (node (node (lf 79174032212100) (lf 737291) (lf 79174032212100) (lf 79174032212100)) (node (lf 792726454291169416) (lf 131956697071716) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465227) (lf 1008923970718318664) (lf 5436465227) (lf 5436465227)) (node (lf 13503584176538181550126) (lf 7305631313796454940698) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879587985) (lf 1116991671687872523) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 6641602578033813061672) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775721043) (lf 1117015860944044122) (lf 52232775721043) (lf 52232775721043)) (node (lf 17114783975) (lf 936845484885524528) (lf 17114783975) (lf 17114783975))) (node (node (lf 88521223397525) (lf 125354795368476) (lf 88521223397525) (lf 88521223397525)) (node (lf 1405189058732671028) (lf 864790090541957172) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 53332690034775) (lf 7969786148149640167432) (lf 53332690034775) (lf 53332690034775)) (lf 3326251)) (node (node (lf 88255274414894044227608610) (lf 112162668904506) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125907840311429) (lf 963870381855916086) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012120989734) (lf 999876089398935564) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3424615)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 14362001480) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 963883583311200390) (lf 7896071256936496496698) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15504023721) (lf 7305649324896429572116) (lf 15504023721) (lf 15504023721))) (node (node (lf 112710479093893) (lf 756690501989793803) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351104630041640972) (lf 8264952078723155656732) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8781650092566125297862) (lf 1026932871938129996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 202317723467824) (lf 8191291205416773091360) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 117108525670547) (lf 112155286896651) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 864783493472190504) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068439) (lf 7674476113383164837896) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114775774) (lf 972891874627551294) (lf 17114775774) (lf 17114775774))) (node (node (lf 10805829783) (lf 139649252048936) (lf 10805829783) (lf 10805829783)) (node (lf 69823216672799) (lf 8486466143189543338036) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144036915261587614) (lf 8191291192222633558024) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3277119))) (node (node (node (lf 872488965) (lf 11275395112) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 139651667968076) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101460473106039078920) (lf 7822338327135587500096) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040960171) (lf 7231862349700968775702) (lf 16040960171) (lf 16040960171))) (node (node (lf 1302673) (lf 819747494782369803) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 918820090991411228) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670284) (lf 9371909876321398472788) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2007251) (lf 7969885242734605287460) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546408279781031942) (lf 116554273030155) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134152566751396) (lf 6715425585324827770924) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526963769429) (lf 7969669054559328321544) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 8781650087062056714310) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454621) (lf 102266661453876) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953452704) (lf 9150422830154240180278) (lf 12953452704) (lf 12953452704)) (node (lf 123709555343520) (lf 8191020978444014092300) (lf 123709555343520) (lf 123709555343520)) (lf 3490121))) (node (node (node (lf 581639) (lf 1105992) (lf 581639) (lf 581639)) (node (lf 3288670217) (lf 15033172058) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 9372062987713613070400) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 7674728322658879438870) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473609) (lf 918828887084204043) (lf 3288473609) (lf 3288473609)) (node (lf 1071953480082866342) (lf 8412670146501176623132) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5704818709) (lf 1117010363385856086) (lf 5704818709) (lf 5704818709)) (node (lf 8121147479) (lf 7969885243834116915238) (lf 8121147479) (lf 8121147479))) (node (node (lf 102814874558611) (lf 1144039658134208523) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362526773) (lf 1008900880974168108) (lf 4362526773) (lf 4362526773)) (node (lf 12765570287405265141786) (lf 747672309095251976) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309861)) (node (node (lf 12013854883) (lf 112162400469046) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 7822338321638029361206) (lf 1613893) (lf 1613893)) (node (lf 195719848296484) (lf 7231862344203410636812) (lf 195719848296484) (lf 195719848296484)) (lf 3277151))) (node (node (node (lf 92368641532036) (lf 15033171979) (lf 92368641532036) (lf 92368641532036)) (node (lf 10994520702001000833034) (lf 139653412798566) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5302214727) (lf 136347495645256) (lf 5302214727) (lf 5302214727)) (node (lf 16175194287) (lf 999883785980330010) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 918834384642424843) (lf 1204243) (lf 1204243)) (node (lf 97318390276241) (lf 8486276985408123666472) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641372183) (lf 1117019159478976602) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 7453367408067613327408) (lf 16577781943) (lf 16577781943))) (node (node (lf 87971467575444) (lf 139648446742556) (lf 87971467575444) (lf 87971467575444)) (node (lf 1531963) (lf 1008905279020531764) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 891787497708175368) (lf 69825498701903) (lf 69825498701903)) (lf 3522861)) (node (node (lf 99517145063587) (lf 123157785346106) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026932878448541828) (lf 8855401025763917086774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577847527) (lf 7969885229540465754124) (lf 16577847527) (lf 16577847527)) (lf 3260783)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 15435874376) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 1144016568389795898) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081637) (lf 7453367392674450538516) (lf 16712081637) (lf 16712081637))) (node (node (lf 7527046280383705464964) (lf 837755301926486044) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 819740900128636956) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 1144026463994593356) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194289) (lf 8191102056431446442020) (lf 16175194289) (lf 16175194289))) (node (node (lf 117110136348821) (lf 131950455947336) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 918826688061177896) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 6051198663690790535176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3252619) (lf 8191246189211708604484) (lf 3252619) (lf 3252619))) (node (node (lf 14966579351) (lf 11543314476) (lf 14966579351) (lf 14966579351)) (node (lf 96114251527134608856825886) (lf 1035926877187555380) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332689952801) (lf 5682263784414951669772) (lf 53332689952801) (lf 53332689952801)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 11543085067) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707362447494) (lf 125358553464916) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13893214411) (lf 9150539929242110165056) (lf 13893214411) (lf 13893214411)) (node (lf 16040878251) (lf 7969741119849947774998) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433739) (lf 92368305455144) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 1035913683047874588) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898653840) (lf 1080980466318393428) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023603) (lf 7231916401692590342182) (lf 2023603) (lf 2023603))) (node (node (lf 819742003734659206) (lf 1144031961552699403) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 8412535047308448284716) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 6493974564656153624584) (lf 123709622509781) (lf 123709622509781)) (lf 3162391)) (node (node (lf 1008911880453079196) (lf 116560312827956) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5033730115) (lf 7896071254737473241142) (lf 5033730115) (lf 5033730115)) (node (lf 1876195) (lf 8191029985643268849676) (lf 1876195) (lf 1876195)) (lf 3293515))) (node (node (node (lf 1630343) (lf 13690830859) (lf 1630343) (lf 1630343)) (node (lf 11342766245) (lf 16643981402) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 1117004865827602504) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 7969885235038023893014) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 864790088797028363) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 9371900838335818137628) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 9150593984532266614870) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 972870983906476074) (lf 8523800631) (lf 8523800631))) (node (node (lf 837755303000948874) (lf 100066027552796) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8120705079) (lf 9371981911925203976236) (lf 8120705079) (lf 8120705079)) (node (lf 745501) (lf 7969741112153366380552) (lf 745501) (lf 745501)) (lf 3260711)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 7896161326730020814902) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 6494019602851450667020) (lf 15906676901) (lf 15906676901)) (lf 3375461))) (node (node (node (lf 614411) (lf 15301959780) (lf 614411) (lf 614411)) (node (lf 12550774955) (lf 6715371533333206204444) (lf 12550774955) (lf 12550774955)) (node (lf 7449731143) (lf 1117015860944044104) (lf 7449731143) (lf 7449731143)) (node (lf 17114718439) (lf 7305658338692754096160) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 1116992772206690358) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 9150395800859894513704) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748167) (lf 8486529217773582450784) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716307161176) (lf 8781532981377116962864) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302559) (lf 102265856147496) (lf 1302559) (lf 1302559)) (node (lf 1414162721943142426) (lf 8265060178308352278580) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162959) (lf 7305793433487435923464) (lf 123710025162959) (lf 123710025162959)) (lf 3260721)) (node (node (lf 99517413531813) (lf 112163071557696) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 8412724203990356328502) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781927) (lf 6124994653782087483412) (lf 16577781927) (lf 16577781927)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p32087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c13680768e67014405880510e661cdc41088150e4e1d040319095025d426e34884aaa133039c0be50978b52148284ac243067e08e2849c07d202942463d38726a11f014403f872120cd40d602e9034a11b17a4845c80f0fd940e681c81aaa1130f0421e406980a201a27f0cfe10161421e15f8fbc99f333e41ff8c78a10b1ea43ddc8230f75420e04282cb019d42061a0822aa0ff093c02880b10e6620843938067000a415a17fc2ff019d41f607781bca0f3014483c507b829620d27f4c0b11fd204c23d5c0b10e661cdc41088150e4e1eac83cc065000e101283bc0e520eb017416680cea0e701a480b81aaa0df062c03d906ea0e30d1c3b0506f81f60d1c80a506d81760c32835c5990af9419e23780510782419a834c05120cf10a42035063a0c602c2832c7c309553f0e7e180b0a0c71cdc3948066a0c31c24530473d8e7a02c282fc05102613d962cf8f648e3f014438f505d8aca15ea82dc7330161416618183b6a0af086c112480f904a203c358505581ae1d82580c38b1601414e02882490072018a828c3790731413e394877c9f6f3edc034504d81aa093415c8760a0970eac1744fcb82fe02dc06487090cda0e8434783a506191d860288ff90fb21d84111800f000a3f2a7fcc0510e5a1d147fc4fe19fc208a2824c70907411e5e3fc8796a08f1aa41844fcf81623f3c0d5476d8fb21db2822c05b033e14140a047a3902a1e8a3d8c79b0f611cd639a80b09ecb02c42568f650e65410e80b81a6a08302dc18247318e521cc281fc0fb025d09ce1bc82729f1301747c4503d80fa09ca3c7c8250f1d40ee02880d50306069c09790399fda1d3a81bc059007e03ac03850358c021072805c08101ca0a8c8055033859a08e27c9c0e9076d01b605b80c300d93e261668f929037207440d473b8e7602c23b3c7671f120b8a818c233069d40be36e85730e1d40b601e80e100dd40ae18a839106f9209e41488271f4540a60208072a04f12240675025892a164a811c03f00e53ece05b80bd1f653f4e0588fd30ed1408641087669f1b01047c6501f8b4e148280ec1cb0bce08aa80dc0b11fc23ef280cc8150eb9405e3a78729902a1ca280ac05301623fa409b50138ef20ba2808cfb905c9403e7a487dea01b174c7e2c6b11f8a1f7a805c0470135400e03e80550396400c13a875b1fcf208c3b44fe19fce1d723acc1b707711c8e02a90028e431ec405887230e791c763ac87610e3a1c8439387af1fc1402639b80b08e3f02c439987370e3a1c7c39387ab1fc33f840335007902a1eaa802c7610fb21eba801c1cb044940061e084f708193ffe029803701a63f727fec03f1ee13fee02980d704ae02c439987370e3a1c7c39387411ff3018c001812e9ecf01047b34fe39fc602c27fbc8230ef501b601f806c9feb00fc07480769fe7021c7f8c483019d3fbe7f480b09fcb3f940584fed902a1d027f5c0db075a3eea7f4c7411fcf205439b4fe58e723e040974fe38e760b9c3c0c7210f013f8600384068e7f208439f4fdf80a600e406a8fdd80c63ede0588fb70e4d1d2e3fc874a9f8f3f1c3ac4fdb831204ba7ecc3ad05c53f5e41087589fab0164036474990461d223d3c8210f4d3f4e41187349f873f0c39d4fd1834e02c47e7cfb70e990576041815c9f9b03f409f47438e861fe43af4fcb825e018c7e4c73f1f8f20843934fc5905220327e1c2231f831c843b04fbf836e16ca10dc76101621c8439d42138426007410d4fbd8396088a7ddc2e31f7302c43bc8fb790421cca7dac26907713ece022809a9f27073411c48059f261c32039c05900e51c9639288049f631b4c3868f4b9e961bfa7aec0431eb93ebe103833682c3020c0b04fad87863d7c20c84910b5d19e633c87148e071b342a087029f57075c0ec86c69f531b343824fa7894a1a5a7d2c09108d53e8e369870e8f0720943c14fa18d9e3e8227cc6e107fe13e27d0c31706713e7e3768f989f3b07440194f9b8d9213242a0811f09c93e663648702902320443584f978dce1c523e9c8290fa51f360db85b68f4320a43e646998d321c1238dc6b50e0900561f080150f42208438d4f958e163e4e34984bf904e20a43ff44b7896e02ec25f4f91803600bc1fa4df39be60a4477d4f8f8a2a14340874f8d80b209ac0394f8b866a040409145238796148a19bc6cf066d3e2641087788f2720843c94f878176032c0de4f8580be106437a84169f071eb47c0c7f90e853dfe20c85f30bfa1b1a7bec319066d3dee06080c7006507460e881d30d8d3de602f848b082d3dde074819703753dd635d86c10a3d3dce0cc858e9ee303a4037c05900dd1f5641087d4838703f409241bf838602dc0df4f6f8d921b9c3814f6d8b563dae24384bc9ed318c431586e90e05099e02c80eb04ce01c27b3c05904d601c27b2c8210f853d8e37386ef0c4d3d86167868c8a47021c24584448a3b148c35e851c9eaf021c1e28f569ebf12142c8c05f078610622c6c591019616327aec05901da01c27adc1990b56121c2c94f5980b203b40374f5788a6120c2224f55890a105a35bc4cf09a21b1435b83371ea7083c0fe80329ea307541434f4f90321f8641287e09e9b19843824f4b902e3d2641488269e8f04340ad4f45899613340194f4385be1a5a7a0c1d505a2090279fc5310a662f42149c2df05253cf625084a5194d) (ReplayFast.packedGroup 6 0x13928bbc6550e0945d602a87af200e3f04804800b044945ce03f847b0fb945c604080e3019d422e84585ea87470de41d1516f832606447214de981b2034c06b8de8a2db101c848d09100cd1cde0cc80f10e6d3e0e02984f7102a3e0c09b516b85760eac1cc51698d9e1b2c10b51678b8a19128b2c2bb07561cec3cc8398a2c700ec212840722c34244032515fa2be3c0c2188ef4a2bf10942158efaa17b041485e515d833604140ac515b8cc211a2823c269208d45661a1812ea2af1a7c185515582160c640ac407781d601da8a9c18f068e04ba8a8c0ff032a05bc0ac514f8426085418d8338a17f194485f4fc380f60154162818b1f8545363598704a187173486146098c061824363514b879e0f3436351498f6210127e9c07d05820de47e9514781d63ffa8a2c347207e1d0c1115143890a10628a0c4c909c519ee33d8712a27f0ea4821513d838e414c7e38222a277124c20c5139862e0cda89bc491083d44d63528704a26716ac0e051318de2160438b512f8e5e1f24256512d833e04fa895c6530c9544a63428712a24f0d14097512580323f52891c6730c91448600c806ea23f0b3c34f8308a23b090c7ea511b8682421a853c05b214d1a9e3538704a2330a94382511786f2062c0a6510ba216027a88ac1250256040419b51138d1a44462e2864aa21f0ef420246758cea033a886c4ed0281442e32c8704a2131954158510781fa051a882c141005e105a881d07307f1440600d806ea1ff0f0c20b50178922405a87ec64f0c95405e28a841c8353405c0d450fb8922105a86bd0d7210d43e63c6875ea1ef1a3c31550f587f2197423350f38a2a105a878c6a30e0943be1e18503082d43b601883f6a1cf1f7439e87270f62439a875c43300d143a60e88214a1cf019c0038404a1cb1b2438250e389ee04da832c7dd20c943860168218a1bf13b42c750dd8786107a86dc1d1043143663948066a1af1d7c3c6836aa1ab00b408383390431434e1a290870e863f6a868c5e107f1433e39f8fdaa12b1ca4034508f87860fda22ec0e708ba027a3b3c07d051607243b3508980823f5222fc0e308be0272839c3c9078e1b1a837c0470552118404f506980c63f247ed505f85521c1282dc6f10b021c4a82bc5df0e09413680c9086a09705041aac6f9069d0d361a686bf06a9407680284068e6701743994fcb89023f2a801c05120e51d9e15b8766a003015482b4fe180aa3f827bfc05f1efd3ffe01f806e9fbf11dc847471d80ae1c727d6c1831fbd20a603c8ffe84e701f413948258576412a411c07f21112086162906e903b015c80e481588f24002409c05f1f5901c602f80709023017c84a480d8306417a403c18320991ff623890688ff70afc801406780a2019a031c05100c501960288064829b01ec0a6422380aa088a13ac07d04e9053e03d814e82a301ec0a8440980ae1022203c057080d023603c808c887701fc21d440580ae1012206c0570819102e02b840a844f0154113422b80aa08aa112c055044908a602a8228826f014c09b413180a604c2099c053026504d60298134825f014c097427980fa09e221ec07f087909de03e82768fe7207440847ef903a1fba3e7c81d0f9d1ed640e87b48fc720743f14773904a1dca3c5c8150f151f76410905a8f7320843f9479f90421ee23c3c79f0f0d1dde3cf87768ecb1e7c3b247db8fba1f6a3e5c7dd0f951ede3ee87b68fe3201c3f847e5900e1f923fcc82910191fae41487ea8f371e6c3fe47d18f361f423e4c79b0f911f663ec87fa8eaf1f643ab47d78ff21f5a3c6c7f90f191d463fc87508eab208c3aa46b190261ac2406c80d0d61410e06a8051208543361bc818b05820e62843c055210d3f6e07d80531fb5432e070803d1fa940d62429034a067017481947038dd61c0a7c5c04b1f153d5602f8f549edb03c47b64445810e1112051c0810145027e040809e86771b3c19d423980ba08e2120c05d048108f602e823c8477017411d423f80ba08fa143c085050d3d460428f5089cb1b34272441980be106209fc05b027d051602d8144828f016c0a3407580b201d204ec0810139026e040809a81430204050414380b6050a0a0c05b0281178e36585e289d71b3427544e78d9a139a271c6cd09c513a636684e886731b3c19c433d8d9e0cf27a3c0831e8d056e041815a82b3020c0ac415f8106057a20dc05f0835107602f841c882f017c20b4f7d8d9e3df27bcc3cb1ef143260218f709e8301747a047678ece09d2863c65d0e09410e8218062a18b065c7e6c05b1f9941ce2d1843320e5430e2e58032a183194c3824775900e1dd285fc5bf0c95117e22f8704a17b016c0cb813e9fef0aec06d83ab05c51d761a0875c8ed33fdc3b450bb80823dc281fc18b00aa0d1c81f50b9804200bc20c50b7833216a40de50b58b5206fa20fc05f083d42ce0cc8596a0ab093482a50518ce61c627dec0f109751e663ec87988ebb0b1402a818b20a21d747de50b1831242be1a287608ebb1d7440a87948f831e6c3e050ad868a092c58150ab810606743a050a9805e006c1fc42678082099a853c197019d429624a9074a147073410a50a18d5203ac13082cd076a0c327e9cfd304f1427e0218f58a13b16640d5508180aa420239cc0411eb102c639c80b0a12b03cc24280ce8e8303cc39bc487019d01c6136807080ef)) (q (ReplayFast.packedGroup 6 0x215c942853510c54a1e43a88570a5e21a2942c05f00b61324290528384561d0c09b528190ea1564436527f802e008c32e8661043149f614d8304a4f70d3442352799102215c1ff8868a4ef20dc427835d108d49d632f820d236746cc19b52738cba467a938d26b24df211c41b8359108549b602e926d04ae095474c526d80ba01646aa82511a8d49ae02e805b069949a61368074a4cf09847ea801d047141e639587ad085241e28b5c18522d549961d3824b05d1498e15c9000a4c31c74112525f863e0e0a92ec5090281496e0e39259858e089292bc4e30251436686c87c6a4ab010c03947a38f461ef2929cf7b083149462e2864ca49f1804902524d92ea25841b2895ca497032c05d81c0a4930b4414f864f0611491e1e284449fa306141d48fd0a48b1bcc38a52439f5608e20a8c55502a149060c480fb026d48fe26783d387a61b1a91ec101003a0c6c091523b857e08aa91cc18f026d48de3678f4ca46b05e40be80ff02c148ce4e3896f2463044c51f522f9066218c0898842a45b016c0a08027019d48ae02e823b0052033a914c99b0116257a913c6ef0e25487636a86fea4371324888c6f90d8d43d63798716a0f71b4c37f4ecd82f205dc022809e9d971be428d4e9b863a046419d42af8cc202641574e73810e02148884dfd8b9e18aa6ddc7e110020ecc4a8c2d90d29253632f87049277021c04290bf029637f431549078d2a4704482c7e31005236604080850cbe0834158489f8102021417a81ff0555052e0a588d9120e373c44f855f120923662ac890491330d0c74d414b909624ec6e7894d0296254444c85450ad22362463c3451d99052e6e78835244e373c70688710296231c4a8c9511f31231e04180811b76022c01380190a8a049446385ad10c2377604380810056006487a846492a3030405f8087010a1aec37486e72431253e2d48716929b24ec90e894d1b9e157c456493ba43a24ec4a88559129919e637786789277253c6ee8e731276156c4a14e73929e377490d4e2d9da20d1472b4ddd8e0621aa4a7c4ed1bba38b42b6894f0dce1c4c7cc8e730a9138b66ee84ed1096030405e8e2d0dce3e642c787131ce613b42a44e738d9202040138029010605ec38284dd023e0ca431986c69c5b13b49138e0d018202f42ca8953072222524a9ce51068a3b2a4a7c953128615cc4a749538ade15e44a94ddd89da030405e858f109638349138ddd10e215bc43c4ddd8106377483d88709bbb38b41a28e729b7f36fc1a28ddca44f02fc0148239244b1874120522386120ee2910c5491f31487e2a191b0a43b487490f9123906a157c4384e6b810e021485f80810056006432991229b83193c7354dbb9b760d146e0521f9b9e21e290ec5651096486c41a8081010605ec08f835b1089486e2b08866a433192c326864f0d19485e3318714a2470fe42344e2b8ad6157c49547858fca1e126fec081010a0bf48914dcf8102020c71548e98a7e4692463c081010637f46e748b5916a078c0f488c6916b22d40f288e89c5706dc0bc4e03906a211408988669bfb380c1a38dfd1c5605b46dd5211806e018a734c5f10d8d380e04080831cd2380c0b68dc0a247196c1574e6b810e02148914dcf8102020c6e2cdcf1b89383601380bd027d373e9088e0d02d6373a6e2cdc51cd5485613383b8a42739d474581671bd93816040808302f137360b681651b993716702816d1b8948460b281671b55483e16881d5047548367e4812ea41703bc12d81cd059a085418486570e09482616681cd04b608ea598c049013d2c865988b2707b62c820edc1db03ba1b1a903c07d056e1cea902c1cd04be08ea901c5a90b29480623d83c10bce10328ffc07f08f21f728fec2c5032640220f6c249038e07b28fdc59b0af947e636d870ca3ef03bc0cc80cea3eb124c20e51f38d52121425d51f185960a6c8f7c1cf050d47b601791d71e8a0492413c827102d45e629f84c922f147ae0279102a3d3112c2248daca3cf1c9440f5161a2c210128f2c64d0ca611128f1c4930e25478607880e31b65424623884292122102a301c503079e1c4c30184189cb310cc2178e58a3bf012c09447318c1a0902046c7310119148e29191dd8ca6191a07cc0f901f6367a8edc10b02c13fa60298fe8a3b3013c01951d78b8e40f637b86c68ed30adc17187692079475615b81c9051609d28e9c0cd0176474611d801d1fa9473e34882e8a39b066c0828146a397140c8e4c491083946e624591b89fdf060c7f78134a38f0a9c187c0e5013d0c1e18780b9060d471618f8380a38702640be4e3f868638fa8e0c5bb0ba546fe2f591bd8fd61f7a806c5bb201904ae35f8338824f04ac00d8126a377193c38251b9879610628dbc4e307f71af47cc43f387e6007c1fd51b581ce027a8d9c6c30bc546c63758f98a35f0c641c345578af2155a8d6c20d067546ae18c8338a3530fac27451a78df20d428d2c4c909c9468e18b833aa3430fac2f1519f8d9e1c128cec5bf0c89466e0db83b4a3331b3c8bb519783fe44e28cac6cb218d464e1eb85d0a323047427442ff8b86170401942ef85de0bfa8c7d18d0b651a6e34d8704a31b06d40d780cea317047c19d518985be0a528c3c4c50aad461631a8704a3071b2c382518186320e021bfc31306fd45fe08f833ca2fb0bd41d9517b890e12d40675179823e) (ReplayFast.packedGroup 6 0x2baa9d0c5590aca2ba29cfc6f50a994e7604b83ed08d52a5e9ce8a970abe2e729cec5590aca2a529cdc9dd0ab2277a9ccc36506b6274a9cbcf4f0dfd2ace558855915654e5618f921aa7271bd4363539187ae04442744acfa7222b3c2b18aeaa72315ac2b28ca6a71f013c02584e8a71b32f42ae8c8aa717157464853898d920c7c37686c697c32f842ac8be295ab2f5c2ae8be095a72b4c2ac855f15a92b4e65c856515a530de2ae8c36a70f15746475385998215646655383863e0e1a9c0cb830aba2dea9bfc65921c94df632b9182a6f707a40f38af295c315a45704c978ab6159c64b4ae18ab6158457053798ab6159c64f53778ab6270a9bac55b26e94c5e1e29316a69708cc9a553758ace2df29b9c5610ab633ba9b8c56719394dbe2ad85670ac23252678c55b0ac233c29b6c0e3013536fe0458dbea6d713dc6db53698ad62d229b3c567159d4d9694b8da4a6c715a454453618ae61c2a9afc6ed069d4d7618183b296e714ec5b9535b8dee0d4a9acc4b10b654d5e25885aea6ab1b9c38953538ad62dea9a8c56715594d3e02380a287a70f441e9534d86220cca9a5c6f711c92b0e9a5934d1586158c56a534d8aca15ac643534b8ace15842b48ac895bb2b742b58c8ea69330dc2b58aae8f0b1e1419953478dae31129a2c4990b5d2ff61b08afa96db0d5c5fe4aff95fe0d745b6534381e60eda9a0c6f10d8d4cfe3748610a67b0694531462d8d560be4316533b810e3d1427184e5078a045c019519187da464299cc02f003e04a299bc36514012f061ad8bc0a66b133c01953338dbe0e343864b6786be2d9a177c2ef0d554cc637a851aa65f1bbc308532d8cca3ec2995c19b020a056a994c0f109794c9e2ac8ba2a64b1b6c332870aa647470434a82450bd54c86079830ca63f0b14857531d822625da98dc033064e4c6626886c6a62f013c1fc531581920702989d07b0dfe1b5c5cd5311882e184227dc12d09f54c3e027846aa3f319948fc4fef80a63fba986ca0307fe282a985c2fd076531c637387168a5314d429b852918e14c2629a8529142d4c1e4e689b906be26d2982c5350a6e2de20d4c0d50351180e28386029fa7062c7e950b1849e42c2801c0d92005435607e90d4a5431b6c950507981b241e2932c2bb24c942be12790aea39f037c8e751fd80aa47f28fdc47323f5424606c90909fb3036c7ec4f8383223e0a1d1c2c1074545161629144a0ab0ae482a530381da3ffa7efc0d91fbd499e166926682a306340a8521b8d9a486a0f6c03903d947ce07991f2a4070664901504781e6411a8acc18f22b1155e262855684e70b04139482581b6209240ec2c31039205602b8814a5b3013c96c52c5833a4b12980c19d02b54bfe0cb81408e630b54398407181d601c28cec65123394b2e0ce92caa57f17d495f4f5185a23d4297ec5590ac624a2473c6590d1e239a772cee91dca10946b152fb8c36106297cc5e724c10dfe03d807d06fd4bde24a82d3019d43be24890ee926707a414b48eb8d7e0e0a473c64f1265239618f834e91c315147cc42958c9e23ac14a88e111be0b7c32a88d291c30a5416c92f711ca15ac44d88e10eb2239a97bc2950c9e23ac33088d305be237c16c83b291c3158c32988e490171b5c37f4295852a193c47542958caa234c03c807d052a194c472877710161a5c25088e0a5eb07948e052f3859a08fa978c02d0036085a3d5c7ab000200348b052ef839a08f2976c34525c947968f28646a5d73f2403252e986320e0a7c4c25b1f114b9e07380a09fef0a2c7fb5261a51e4982972c1c7048e088a91dc1cb24754b8e2ad85690ace2b1a684c6e10dae1b7468452e1a5be156c2b38a2aa5bf28ec2af8966963f27f41b289ba811b0f7c1ee8b1e806f00dc04652dd8bae241434a52db838e0b1411152d984d20a6c2f092d7839e085296ac5c900653d2e3698f4b0e154b4e1e18f54a5a327a44e7835b14f94b3e2fc913aa59b0b141a08fe0811b034c0468062a59704340b052c981d201d2963c0d500c54b162468592a587194c2e584410c890c16182865b06194b061829299061944fe0c2913ea37f16ec8e08665237d4afe35d86b50d82098c7d582cd04751d563aa875aa57b012404d52bb808601ba95cc0eb24d14ade03a807301764ad600f8416a4b3179c92c5297838e4a5a959c5a70b1d4ac60c180db1fd14abe1ee852b1e394ab636084e8a557153c2a68d45899213a26a0cd411a8a10846a152a9884234d2953d1e70d254a9632e8626a5470d1c40341a98352018a950c6650bd14a7e332838d23f14a760e590008e470afc391513d849244f294dc4231ad54a6632d8704a52f09149314d939b26113468b4e91804a005c1fc865d07e93a3e74784291d2104c63d690071f0240240048130a3531b0435d8520a1a3031405a86a50c62197c1844fa38b761742737c2c520e1374e012801721a137266e48e6f02d6374a6e4c16d02ca372269cc73f025d347626491a89a37198404c846a9a230e2c7d14d0f9a1e347468681671a35343e6878d1102d634e2687c16d02ca343a94ac1e90bad4a4e72a83451d9d4a461ae8836a51f004c002916ca51b130c27c528b80be4a2c70ec429085e3872945c05f00b2348669184211a414a261a28d2e929b253410b528790ea12944435285a50a1bac9435163877a458a942c875250e))) (q (q (ReplayFast.packedGroup 6 0xde44bf4f0186d2265a5e9d04b06992f366b68ef9084a3c0229bcbcd17a214dc5e953d79ea651bca3b503d8dee0d3a5e4c6f728d21b1a5dbcbb717912eb61c58bac963b0f0ca374b13961e2c4c1c48b1c9603518c5808b028a6314c49eb4edf9de23aac1458ede999b40f4666547986a604243635477822a0ce2a3ac6f9263151ce3258677050d51c608a8032a8df0c6c18e8032a7d70fa49f55469864251a222ec04908b951b6285946b8a021b1aa34c3230065519e24384b8a8cb35ac27b8d2ca8c70e341c88b10a8c30b5411d545f942a14dc50d53eb823e517a60ed3eb279d2f2660e83911791335e2b98cd6a8bf3a6c19d831b006530c62b085631921283e6188a0ea8bb1be426883230d8d13e6262857909f1516e7a28033022e1392a2cc09908cd2fae362834e94fb284453e8365139d2ec61c5838d17612de65bc8beaa8af270c2bc89c0a827508c5004e87874e0ea474349fb871227ea9f6d41314ae15e45255309a6124fb2a2aca6128a715bc52a47ab80ae1eaa983c9cd260e283aa28c36912f5513e50789e706ba265260ac35f06d225f25decc1507222ef25dbc38d07162edaa26c6ed2891512e08081030d8d5126191834ea88f06642ca53eb833205da671c1cb1fa52d861c591f88a6b127c29a408fa31a033c0479234961b1b546714aff96c22bfa29ac3d90a6a3c8a57fcb0d15fd2d869f58b60a88b1b2c8bb5443948e28942958a54986330c42968a02a883156c4d3543f93b20d5c4df538b804e4e2a5efcbdf170132be4d1852d134930ee630855b142a14cc51c4c31986214cc61d4c6198c214e42968c6c98c332bc2998c60901f13044074e578b2e16ba698ce571a6210a472a512d86b2265228dc521225a146a9a3d07b0dfe0d949a343fb87f61392a1eca5f0aba28d2670c6db19c150ee35f8f98a87316bc2db8585231950de1e1841aa86b0d6c4e154338ab6159c5ec4cbf997e1574646542d96de0cda91fc4cf247e0f529c0c3df28594dd69ba9380a717006409493d4a6f313143fc4b8f98822e3c1ab8bec9be737cc7594cc39986156c9c54cc3a6f2330aa06ca5f0ab629129c3d40d05314dc605d8596998333042ad938699834dc466054319f8a4702a17c155070550b61ee8c5ea85712cc25780cea85315644e154278ab2297aa12c6f50d8e4b562e392d497830f942744ba3806208525b7c1f7040a00ca58bcb1706be2c1a5b3cb6f06ca2d9a5b7cbc116dd2db65b68ba297f7156c5fd54238ab62812674c55b19d14b7633292dca843295c2ad8a3c999b33c46664b5796ae156c5a9541f98e24ff42c7541d8ab2158451d541b8f6e1f9aa0cc04b2145505e2ac8a58a82b15644d34cd58ae215cc66a4b518ab215845a85225a44a09baa09c5710ae62922a08c55914c14f4e9e9835706c625f2a07d1b502f10a5e0f49295052e50363bb87e898df158463754058ac25012a05c5610ab23182a04c1e512f5501e4828696970715845c154058ab232eaa01c55919795006074817c970715645c152218dce48829ffc35713b94ff67cb849518e1134e01884d2a7f741cc1fb4bdf86ae2f7a9fcc51f0a4212442c953eda7da28529f7d3ef14351e76392879ca7ef133c7a953f586c2274a9f9c10902854d062679340a7e3133c36353ef8a56292a9f6c52f14712e7608d820f06752e165c2855b17394dbe2b99324a60b32148f3c04902f540f62ac85611985332e16f8694995333342b38ca8994b159c6524b7b8ac2158c5bd4b7f970a159c5bf4ca7994e15842b18c8e994f332c2b38ca699734ec48f3921c990f207c3f885ea980b4dbc6024c8582ee05ec071809e98c7007401883f4980b30142b1855919093016643855d19712ff636585bd20792f8e62c856318c52eae29b853914352d865b0835f17f92d8657c836916c12e362e181f90bc50c96192838096f3301429a8bd296e72dcc5bc8bab0a6a2e325b9cbe3260a2dca5f1cb770a722e1258fcbe30a722f4258dcb1f14452c36586835706b22c6a9f5c36506ce0d6c58153e986ca0d9c4c0539994d2288c29a8a44a60f0d8c4ca4cdfa7324c1a658c4a5137531be2ac8cbe864f0c9c1c0452998de14a42988a4498df32c46378cde996332c4665853318c531be296853918dd337e63f852b19bd4f9e0a0834ca7cb12342479354a7c70c6408f8338a54f4a9c5d2856f17354a9e2b9857117212dd62ac8b7496e312849534aff95fe2dc29f0d1c707714f7e2a684e2a7bb158c2ac8b7ca7b7020c0428384a7b312547b945318a6214ec50b4e05816602f40e08e0482af0c9c019815707054f5e50d853314950c9e192832700654f56041808102f54f4e4e9835913014f460e08178a7334e649e848eb91d61c5a9ccc3a527320d5c4f353d1a732283a9e7c17702f6038c0e04b0d961a0d8c5e453cd93be0d5c50353cb87aa00ca9e4c58f092a1c529e3c3810c7e1b1a9d9d3b314ad4f161ad856313ad4f0e1ad89dea7831b2c19285c30d8d4efe0b78382a77b15642b18a2aa77706cc1db53b98da64ede3328f94a76b195c87253b38aba28b29d8c6650d254ebe24984169c6f3abc27b8e36a75b0ffc95053ab894a4ea636d86650ae63e52628cc0706ae31429d3d3a70aba156465353a799de158c64e46af8d5e0cca9d2c04501ca026a9d1c5790ae2337a5b6cb6d18912bae9d08cef0abe) (ReplayFast.packedGroup 6 0x8cc313555b8c22189aaacc5671429089e0e38249044d555e36486cf15fd55561b3898c88af0d9c4c740e788ae039c24184baaaa706dc2d84fc59f8a1742aa8c72700c5553e120826ea8ab27044b4811314714fb69f6945514d53ee606f8fb8a94719542e2864684ff09fc1428214a7fb4ff463894a31f2d553617b82b2aa9708e40eb8336aa7f140c7bc53c3a78629a4364954ca787553c4e293c32a9654fc35c8704aa7f1bbca9f90311319553e367954d8e0a552e32993b2aa9325b42af8a569d6b353c2158eb4a1db0074876554786360cdaaa2c365140d550e9e189c49df710bc77d554187d6138aa4ad495006554fe43c887506c20da44ef8a072a7b43d492283b50766528624a94a0aa77095412b9407a80e175a2c5c6f10b161c5aa9cc495091a459a827c19d07051e8e028805300ae34ca1f1d51f04a6413a070c3bf08761e8c1f1403d807a0382a9bc8e90a7e0dee02684e2862b0e4418a837a9d4317147504f958cca1b6c7ca53b98ce2459a97cc08505a6529a80ec96112ea0d7c4af4c558d7a2faa60dcc5518360e445e34e6d88fe4be26e8c4850839371e1ed85d0967f16bc07885b0915f22bc0b581651ba122be6e3816d1cd922b659f8dae915322b445788a92772229a704c26107612dae70381671c1d2cfe70881671c112cde6d68da51b5e11fc0e383bd084640720f2c1e516d6078c59f41e583ce079459b5535819e00a411c551f8072547aa99c03900c954c61269160aa5f00b4091552d80560fdaa95c6510e0954a60ed8286aa4f123492355258bf608eaa91c78105c554861e483f6a9e71784a79504fa09e0b8aa8fc25300c51a9e382845b0d4d54763a881aa8d4f1a9ca8dc0f30975546605b80cb0975545e0848146aa2b006ca865513805e006c329865107ed0df618a837caa23067c0a24fb9857a3ee48e7476983920a2c3b4550f9b52368c3b38da6aa1b00bc1fb4329806200bc1949072a073060c81c812eaa1701f415b828b1f7554263c292949c670d047194e53868a394aa83c0ed00e9541632a90e4a54f4a9c4e2550383aa0b4411c406d81fa01b409f550181723f529e7d3cf032e05daa42c105290944060a28143016e4402a7fc48b0796107aa7ec31700960ce2800c00d00264002a7dca1114d606944bb54d18ca25342a7cc4810cdd1c2e816826e8aef199c2bb870aa9ef03f40a154f585aa08fa255c46f095553ce0278218995f047c7d049b1995e26c28ebc6cf23ad53c632990e4a9cb1994a7254ef89420f6c482c693120a174287cc34129760db687c836ca9db09a41d954eb862e0d3aa74c3dd0a724e5e9cb85d6920f199448351bfa37e0d04a7054e784660d32a72cdbb2381538e3f8882ea9bf081c89c439583260e54a6f54e1a3f2403c8e054df81be11cc7dd54dd809e0a427f8c195010603c47f8509b832a0562831c0df21352f460289062979f2f3c2ac8bd0a9b718042c854d9839a08e2a6bc08505a2033aa6ac477078210120eec28703ba1912871c19121c5534e07685a728cd53462df8646a99f19cc32354cd81ae019aa65c47f038e4072729c3431d8d38ee02f805d00b6394c71d85e71c9939061a183411c8153268de85eca43b47047a7921c9c6f0f7471b54c78c56531632890e4a64716ec415882d105e1f843f787252645530e3069460a9833e8410b51bf8db646fa8e7c2bd239d0e8e0c583a2a0ab0d1482a4ea18c9e3a82570c09922b52b4e5708ad2a34319748d054bf81fa4bfa8f6c03123d952f622d8fa89f970b247e54fe580a63f928b2c18522c9455e16791568263014c09854bb86824b6a80ec5e7203a4962a5cc42f007601928b0c75f0e56018c0028224a0f341e42148f81101a00440019160a96f0bec17680cea96b01347c88124a9671b9c63885a71f3152c60ff8336a95f1bbc3458714a95b198c34954ab809a0fd2a54c31d0671529e0789026875f0b7c1d754a58e2a1c5ca51c3b50766528616791f6a93f1c541678758904f209c83d549d8c8e3d44308549b8102021c234549982761484617851ea92f04ec1a95495a8d251d2a49c6bd0d7e043aa48c36510890386070809e9d0f3a1c77883ad1d1530de61b8c390ace30f2a47c55b0ace24aaa46c8790a76216aa28c6c30d760d42670c6d319c1182e30586c6a7e306dc0be4be3871627425bccbe30ac2159c62e45378a6e2de29f5c3f127d54e8e2668160a62b02e498a51df832a0582677c17d02f203fc8ef4cd7809a04a262bd3a319ae33ba608cc1118ad4fa626783d4a60f16fc2f14d098df24fc2586cd0916194446983911127d251429ebc20f27ad52069fa8980a63305bc9744ca982fa05e408a8ca8a3af0c5c8eb4c378ab630da235c3eb08d53b761f484cb09d13a8633886469bcb1bd498c4ca9810600ca618cc311951376e0b081788523021ca40428d851a3b746f5828f1d510a36146828b05223792146cddb051a3a82a45c4870b29522679487091e55521e1658286a90b066c0a0504181924102a41c19b020a04faa40c3c5006551f6a3e89cea8ff0334143547d86ce265aa3dc3d1088951de08f946389d22c7e36283388a6f2c7c29d8536a7ef1b2c82586cb28ea4fda9b8c0b726e12d161458b4499c334246705111a7d226e2617c4910831054e0a98177032e043a608cc2f071230425e9c31717a5412e18b911092ff)) (q (ReplayFast.packedGroup 6 0x56bc1a28dab069a101447a818f0e413daea698f6b26fe4aaa995d1cb0a064adc30e854ca1bf015c237807f01ba4cac21084272b3e36b46da8db700ee36a4ad7956f20121f74803901921bd55be0bf8183030236746cf8505020a0502995c0dd0342015c237807f257236a4ad7956f2012060c0c08d9d1b3e05f499555b3833e0502ad8c1851b5555beab78f8d1b4555be16c9019034255bc1d6825126cb0ec458a50df88de01fc7c68da326ca36bcad8956f0b32495403a8dad016e02ec21090df29a94d968e585e50c024d92ad8cf8d1b4611bc3e1956f24aa36b48f48421095155be12182652add567e03f84211b5a01dc6d495af20c6368406e847100ae061c39d8fc12b3d56be15a82b705720af46d38da51b7207541329524ab3f10846d6804300e63e3412182652ade368a85ec245038e0ae4238805701be02ec24a848f1b6e36c403f90bd1b42061c2cf87dd0f86567c21092bb1b5956a61d681aaab3f11c425492bb23d142f603f847100ae418cacf87af200e3f0480482230322063419f8d9d217a367a86cd06300ae36a406f82530072019c39387a71fae43646d282b9038e56341118db9067e12542478db71b6247fca6a8191031a13b46ce91cd1b3d43668318da901be094c01c80670e5e1f2439687810e4e1e9c23695a90bca56b46dc8495091e36dc6d8807f29aa13b427b8d9d290a367c6d5818b21b156b66d4825301be0af4ab48691241e0b94ad5c28b1b4d56a623680df20ce36c42478db90d2215d62ba84acab4f051c6ce52fb826a47460c78daa8ef701046dc80e905aa17ec13291d080831dec0208da88ef709b4964404181d24aec6d683bd00823d647ea877b1b65010607492bb1b5a4bec0208da32b4636941328074ab4b47546d355a3848a36142f387af1f82496aad0d2b91b514bee07484ed25f63674ad192bb077a36b297dc4f72b4236dc95c84871b524bec6d955a381d2065c0a0801b1eb23f546d9877b04da36a2acfc3c108ee5354203922d1b72179c6d28265259148b6276959f2b4236740cb922cab4313b427a84f71b6a36dc7b9c5a91ee548b60748141290a0514916801b1b3e0cfc16782d305aa3d647ea8da91b56369c6d28db30486037c0e58fc2ab3f13b406584951b6e13dc6ce814100363dc29b5c0e900b2429c0678d9d03324daaacec0d900cd566e15d8daaaadf3694a2fd4bb1b554bee8648dad077a1dec96450638852108468690c91b591dee97d945f1a191dbe3208db88aeb10a423f87fd20ce102c8328db10aea418c6db42e7856e01f48ea828b0ede3f9c3cd877b0e6a55bc1c782e6a53b01f494e559982fe061c0c18db71b3a121c2d385050b1d565eaa89595868236aaaa8c2291fc23f5c0009550ab270d147f05591848a09346d18d0d2b1e1ce46d9558fab1a3e34686558d81be0b1c126958b885239b2ac4c4531b59561e82a8d9ca0e341c46ce55279a161c12831c4712b0e1fd43dc90070f86101c83183bd088e549c6d65587857a1a442388668a733367c0c58daaa0cb003415e869101be11c402b873d20ca1f249cc558584a6368aab4cda928bf0af406f8243085239b46d2869108e2097c6d1803900ce1cbc3e490632733158c25652fb857a1a4412180df04ca09ac6d28da30bce532c92d8421203236b43be90c905d20eb46d050979eb23432835c2471b4539a61648475082e106427685150a1217946db8db50e12064c33691fb0fae1fda6c2c5e7077a11fc2064cf589da145497d8db7097a1204384819320d5314e84b85248bef17dc7344c2d985a36142148f22985b10842128d9498574e645d5d45f175614ec51e4c1b866e3e8460cc04b02492bb6576855f19e9304632d82f92ad12f1660d8c2d0712303a5dacc0b18a60e246154bb397662f141c88c1897670e341c58bb28a27306c1c6838b1769141e28384ff0d8d143628685131f5527ee5f189fb14212f8e5f189e8976f2edc608558381aa069a98ed31d148d560628c86c6aaff04f437c851eaafb28d44de836513fd38a68f48e20889b55f4714844d1b6555f622884491b61436615d8bd08957036486c84aaaaf704f48d354c38926530c3068031083d55e60c184f5026919ee2c2867aaaef12043ee47c5889212ac3e287bb087555d619f881c8957112425546b98d661ae41a9557380863f52ab8d20f24120ac2ab7c2c30cd539067f48131002210124a9ce4112a555b64e989df034a257a5f1cbe313a54c7698e89ce988b171499f4c41931a26040d28958975b0e345d64c2597da30941c48c40984f309c5fc838918894dee57d937b1631524600e803107f1523e32790e4928f13249c94943823e4f52471c36511c524be32e83eb293524ae4a1892f0ab224aa4a1c55d0ac6250a49cd49110a52496a4789390aba2492452c9470abe2292956c14106a139ce32a8e72913f311c44f814aa4a3021c04292509b93030405e85450a82163a456cdc9115944860599120a24b02cc8925219818202fc0438085243146be9ed917d0295311e0428083235d308e32d90e495570fac95691a095532aac2af855b15512aae555856918452ace55985650abe311aab5c085010e42faab4c1ff055909fe7be91ab009609faab3c6111ef21912549ca910ace2a4aab2d1c10bd6077c10e826e9e9f3d3c2ea5563936a2764ab0c11312bd557e21f8644aabb) (ReplayFast.packedGroup 6 0x32406180bd1a1600e401d8da31b5a073411d82390dee0d2409c8f6a81f73674aea95d701f53f2e300823a81f73674030817f0192343407d80d5221236d483481351f021cac0348063085600e46d7897fa49e368a07dcda11b5606646db81951b3e03244bf823b047254942f2833f1b723f6c24082c90e8a03ec3cc87d901ae3f2a4bfcda11b5606546cf806103ae07544bf8da6a213343403080d52ba236e4a9281cd03aa368c6d3803900c61cb43c08dab1fee4422ae8cd0d2bb6577401c95d11b45577603095d701aa05fcaee806300124832aeec05100c205fc06a91451fb941a66868061019236d427984f51b6e36bc0ce81991b3e368406a924f2bae41a401c8da2a56b032c05b92b51fa9018612180610486575605b8074a2c711fc6dc40618192343403092051e7d0186686805102fe02dc06485e50bf618042ff8db91b5e11fc0308d9d0336067c0cb8dab1b3e36dc6d082c90e1201ec06a91630e6a1cec6d68fe70fb219b434795d50472540c0e28da704e60a2416e83091b51575606180bd1a1608dc12a834902723dac6d140618bf636e43008daf08fe3434aee80611b6e0664aea55dd9a1a032411c81cd1e7d5756aea8da080c336bc27b8db90bca05fc19f81350e8e1ec4aec840d00c2003400891451fc95496064952492ff0e1c4bf5109a21236a2aedc47f090211ec6d78db72a7e36c27e5cfcb1b51576627b840aa2b31c9c39f9158abaf0d0c6d555d584863434ae88f3ea21302dc2fd911f241e4422ae9c1311fde01f40068da7081a179490755d19a1a035406481cd24ce493c9028daf0bca17ec6dc847f22c636b402785e1298156f67ed8d9ea6f70a6c1845267834236ac7c48da907620eac1a189d281f703ec03d817f06863f928a2c2c91b55429e87f8daca14b3f5468650a18926107a7f5d2091e7f09546d14de981de429a1cdc24309320994131825f0bf634346d48de91b4600e479f8daf08525674393872b0e5a40843c987510f020e6c86c84951b4236dc0c383ad0b3e06aa1cdcd0d1bd236a416a868d0e0e47546d38f41067e36ac1d382bb07360b8c1bb82891ea13cfe01c85fb0932124c2c88dad085e567439390210f3e47546d386411b62113423785a1877e10ea096c12d1b66015c0208da1030611c406e8afb1b4a0d0c1d48f3f1fd63fb43a785a09fd701046d0818300ae04d409784f7001203e46db80b10106067415d82c91b5236e407590a49e7f01046d080dd03061d442d0c5a103552bee1a181c7048e0b14111875f20323e048048009025d04b61a180411b420ea40c1812d1b4a071c12382c5044645143af8d9f1f021e5c09a83a109da13dc3838db7033a169ca45412d825a36b41328f5c825b03b41a180411b420ea40ef8183025a0f5c79f91a328a209948508da907620aec57d8b198ca2178a57dcda904a22bec45c81df00ae4dec58c81e905563fac907847f220b17ec6dc4f3f8082499c6d483b104a20994581466786863672020c6671b5e01046d5466781d2199c6d2826523a6007c7ea466781d2199c6dc92cf0ef7007c037466781d23d9c6d192c9048636aca5d90190efa1d7c3c68f8104da36a41d38341043a473c6d98f3f1b3a199c3bd8db49e7f03a47b38da32592090c6d594bb20321df41368da9074e473c6d984850ebe1f5c0cb910500de007c67a477b9b5604b40c7834d06e604d42798f3f0b5636da020c77b1b4a0104964536ba5ca368a390d1b91b61199e0c782bb074e1c8468680d7215e095c6d28ff90f321e041d0839905c60ba4383837705121a3c7a88da700fa3fec23686671b720b54306868c8e43063c07487211ece01bc03a8db71b46007cade879526d556f6121901925b609946d2536b85760e9c1d0870925f34b3c6dc404181d23d9c6d1824329761d7c7c0875b1fce09b46d48341008236e4ae88da7010a0b4c97c80cb032a065c9b595bd1b3d4be6169808501d2016497c8db3217a033aae8c0e91ece47546d155cfab1212eaae6c0cd01921c1c3848db70b2a16642d58da1075606aa06fc2d11b4e01f41668da905aa36e402982b5019a032406f84750d221cf43cd866d0e0e1c242cb8db69cd336e4348847501be179415a80cd09da39a46ce8053031e4a0c6d282d11b4e481c3ec8668a507063c029834724c6402480a9019001e08aa931c00900164a0a734c4131cd1422603e81cb252e498c6d18243049a422468655cb856a0b346d28dab03960d1c920c22b0e864902ae4cdb9019a11fc6d784130b8a4792ae3c2ab0516094c57a55c58d1e1a4425e8db28393072415f824904493f1e7e38066ab8743246d555c19a1611bc23884731b6236bc6db850d29fd56fe09f8d9cab4f13b427b95a6ab7b49046ce55bb8a2a36da7b2c4731ec956e68578da4a5db13b416395b90e724bb46d155b98ebe3e041a28134ab6f003c112506b848603b4844906aa3a718048e98418ab6b016407580ce873b1c1c19f83771b560ea41ce54d3885210ac6d985a71b694cae1bb922d82c605628ecc18505761f72160c3a9030a01f416080b11fa21e5c0b190cd0732367c1bb8158a19301f416090089ed741cc8ec48f580ba342ca8f80631b4600d40e6803b006641cc6d64721a19236b42d4932b1b5e03a47b58db3084211c41de80571ee201d400d90451b3a010495c82651b7236a46d2922d01be)))) (q (q (q (ReplayFast.packedGroup 6 0x368c16983b11b4e0aac5a2437382621012096c0711b5e36b421195af0082368406d82d90e72368c076848700b20184128812d29ae09946d382ab05162bd2096cdaf08ee01fc02b80411b4236946d58185043652ea038c12d003e3d6400f80711b5201046d080db079636c403f83c31b5a36cc232844d08de0dcc6da85a3085a12a448a87c323b236aa1b9d5af0082368406d91cb2ade17e43008db91b4a1a4402a87dd075a092c809412d985e04b40cfc6011b4904b624884170a2a36742768c2f0bca04b46d9819f01ba17e483f8db8833f04b46d9847525f104b624884170a2a02a497c40fb9f8248ea054c0411b4236740c192ec80c305fc0308da501f636cc06e837321de34340208da1015236dc0cf819d1b3a36ac6cf80f9058a0d1c03d8fe509363d92054d0ef1a1a03ec6d980dd025a36bc0308da502fe032c05b84731ece01bc6d1801f0832179405492972b4143be1b980fb1b6603740968daf00c236940658433085e36d46d6859121fe43bc2f285f909da14246db8db91b3a3fdc83fc2c7207f4a0c6d5437381f636cc1b9846f1b6211cc6db812d1b5e40fca9f8db4a07f01846d280fb1b660dcc2398db71b56067c6ce8347033236840ce80f901ba168c7b2c3a920710dce6d580fb1b6603747b2903f1a1a02a41b98da100c2369402a817f058a02c43a8907f1b3a067c6db859f221f0ea40d5507f80c2369407d8db301ba02a40bf82c5025a36bc1a392831fc213b412192b4815303ec6d980dd025a36bc0308da5019601fc03d80a91b62367c1e5819b1b3a36ac94184ed082d40fe07d8db301ba01846d2903f00f600040048d9f033636746d592eb22a540fe0308da52bb603ec6d980dd1eca01846d2817f20fd0dce07d8db301ba01846d2817f0082065c6868d9d263e36aa06ec0d901ba0dca7b2c5e51eca34340968daf019602dc3bd84189ecb17940968daf00c236940bf80cb1eca10648dc83c31b6236b403f803b049e2f427b2c0610a7b576c6d2412d80c236940968d9d1b560b1407d8db3032e368406e853d1a1a10a4238903f0bce3d946dc503f849e49827b2c0fb1b6604b46ce81971b420374238819b1b3e01ec0bf80611b4a01546d582c50fba1f0c0cf8db70b3e14f468684290952111c7b2868f01621f5c06580c90bca1a343838c710af618bc2aa82431b622f44923803b1b5914f60308da500aa03ec6d9812d1b3a065c6d080dd08e2066c6cf807b02fe36ac16290092032401c05b853d00de0cfc02191011b5a13b43e8c421221d04b607d8db308e201846d2817f0fa2368406e812d09ee36dc0ce8dab1b3e03e4162834700f63f9229ec0611b4a02dc7b380751b46090c96d412d9b5603ec6d987d11b4211c406e90791a1a14f46da80b71ece04b46d147d181f636cc23880611b4a01040ca81991a1a367c6db8dab01b213dc410453d81f636cc23880611b4a13d429e8da1008206546868d9f1b560364410453d89ea03ec6d9842708e203742d1903f0e8e1f243e884a90ace14f281fc0611b4a5744abc40fb81f634340208da100c2369468591271b520ae406d903ea24f02dc064826d0d520c247a69518a07f01846d2903f1b6e3fdcabb807b0012367c0cd8d9d1b56449c1a3936aa07f40fc0cf8d9ca07f06746cf8dab00c236941a3903f26d71d0c9b54ff788fa3fdc6d7536b80c2369407d8d0d0e724daaabbc0fb1a1a1ce46d180611b4a01540bf873b1f8201846d28dab06824b9257dcafb1b55449e0308da502fe449a07dc0fb1b553fde2408479104b36e44128db081f701846d2817f019602dc1628ff71b3a066c0cf81971b3e36dc6d0807b01aa03ec6d486a9075255dc3a681ab0b3212f2abbc0611b4a01540bf91ff0fba36c4240847d1b7236bc412c3cb259d03ee7fb8d9d032e368406a819b1b3e01ec0cf8db700c236940bf80cb016e09341d580fb0356166425e80611b4a0b1402a817f0d1e1a744128db92aee1de207dcff71b3a065c6d080d50336367c03d819f1b6e01846d282c500aa05fc3a687510fba458423e85e501f636ba7fbc0611b4a0d1c162817f2bba3fdc6d080d5215d57760308da50e8a3f0412780611b4a0d1c0bf80c91cde4b6c84380d71b46369c6d490478536411a350c6a10979576e1628daaabab3674ae8c3471b551c863208db081f711e4390406181f60184884547d819602dc25e406180c21ee606d80d706e736840208d0c80c301841d38daa80c303ec030877d0e5251f409ec2651a19018609e80fb00c236ac15d82e304be0aec68695d10f721e4c1b9817f1b4604e414583431b4e36747a0819f0bca17ec6db8db90e1253e2ae8c72728fa04f468655bd9b4e549615b828b1fb151f607d826304be36a46d180d72a3d0dce07d825f01f6368c1b9910984c636a2834cdad1ebe36ba7fbc197032a56f46ce4373827a343401c833f00c205fc06b80630e4e1e4c139cdab0273035c1d382bb07c60e64144828b027104f613280fa8273369c1bb8f5081f703ecaea8d0c81f704e407d81971b420354028819f1b6e066c6cf8dab00c205fc05b80c900c61c9c395872d0e5240843a8878d0f0204f411c9503038a07346d38da31fee43241398da9090211cc14483091b721a846d9413d81f6065c6d0819f1b6e36ac030817f067e04f44c483a906e60dac0d5832b0ae643d4a3e413981f6) (ReplayFast.packedGroup 6 0x33c1308db70efe1d7c6858db323c21d040768da11b5234341d5824d05d21a3c0d18daf08ee36c42bd85e50e4619046d3457b8d1a18f438886c68347342c0d142619a1611f46d781a38c1244ea0c6c021004e018406880dd019e12246d9414f820a367c0c5813d1b4a14f407b8021004e01846dc818d01a203740678db3090a121c6d78db70bce1c240a787f729f1053e06e8db3090e36dc2418db10aaa029c3a587d7029e15ec0b1859903463e1c6d0418d9b7204146cf818b027a369402a807b0a7a0634130873b016240247e087d7200e33642768cf91b5e179c2068013210133e627681051b3e062c01785150a1236dc6da870923f6450c6d94cd9820a367c03d853d031604f46d2805504c21cec3ec802f19b236dc67c85e7083636ba67cc7090a7a53e266cc13d1b4a01540828d9f00f614f40c582610e763f0401791371b5e179c1a092cd25ca56441278da31b52100e1338d0c84c3041c082848108fe11ec6db8daf1b623e3ca7f418d80c2063437a86f70289063608481071a161714363413d8212041c685813d06961b1c2e2818d1b5e04f46d5813b069604146cf8021004e018413080d101ba033c6d984830912121c6d88db91b6e1c4c2aa870919f23362130c02d0476090c0c68daf00ae04146cf813d1b56062c08381091a160d2c363833f00f614f47ec8db9080636cc238873b0f3241741d383a91b523684904826120c6368c686803917a14176866863f1b4d100e0828d9f027a0cfc6d5818d1b5e00b411d8fd91b72090c02b818b027601ec29e8021004e0184a5384891b42033c1d480f301da0ec46868a0b1406100c1ff8fb69fb3090c02b818b00f614f40108027005a018423f873b01621e643c0874b0fae41846d9905d019e47840798da11b523f641d4916b051243341bb82871b4d41766d9847f031603dc24184871b6236dc2aa870920ba053a830c2651a1a183e1319568831b04146cf813d1b56041c0848d0b06961b1c09d802f0c0e4284a7f841f1b7236c42488db70e261554830413d8212041c0168d0b048204f46d781818c0e183c363413d9a160424083802d048218146dc8239020a367c29e813d04ca34348848181031a36dc2438db321fe55a2884c0d722110606685860504ca34346dc847f00ae090c03d9126827b00b411c813d004e008403080cf01a2342c0848107005a09043028db908fe015c11c8243020a367c03d853d0302449e7ee8039224b097c6d14181804e008403080cf031a06046db8da123c247dcab4453da28a36e429e85fb0a7a0ad4016823b04c6182a87fc263047143be017802d0e62183431e832328ea428283fc4292b3e3432305d59b1b511816302860aa0e707640ea80310832122c326506b858e13dc2f39240a04f11d423f847b1b6636bc6d88087102103e66d080d11b52060c19f82d500c2095c1d68ff90f320e7407c812f1f021caca8f8da30bf6481207cc18301ee000c07c922d2085404e0c7872900a603748648da70e4e1e9c00480110fba0b1415d8da51b52404c686902704c6483a823c5650355409e2f2860d0ffa36ba809c2610bf6483a808c18f00a603747e98feb0e4e1ca43d3873f026a04bc276800900223f0c6dc94c31b5e11c43fe90c90bca483c6d34feb81ba342ca5c8dad20e6019421484331b5e36d495f86010a0e106a7e9c18f00a603740008007000600e40978da30e8e3fb490487b10bca1ff46d7860d1b723f0e23a82c920113d9602a81cb00fa037412783411f86421c6cf901923fa43246db818f1b3a041482290eb1b693d761659046968b0934a664b3781e649a257ac2cf204d1dae06a806487270e4c38fc1931b550e4e21480dd08fe015c161807d0fba1c9c1c9871f0bce36949048da300723fac033471f80fa0b0c23f839300ae037439d8fc10e7a1ec421480610e3e57642058d9d09da3fac6d2957502890e4e02b80dd0e7a1ec421480610bca1c7caec840b048636742768141028a0c8c084825517fa368c7d092f084ef0b341318309051211c4246849b1b62419c3d487af1fce1f643b58da705863f7c3378277072636aa3b5c48d1b62419c3d8872f0852037414d95331b4507166d381c504eb0b0c13a449b81ba01842f2849b1a1a10a457a8da5059a098c904920f245608ec1848da31b4e12540e28289007236e416182750ed61ca412a806695eb126c686847101ba015c03085e71b7212541678dab122a420c0678da70106072c7e98d9e922b0b1402d8d9d031e42ba24dc061008209b46d0912521be36c424690752b6a369416785e71b7104b60388daf0082368424380ed025a36d4ab785a7097a1ce43548da31b5209440208da10d5236a406d869d1b720af423f87391b461a3c076805700b2018424d8da529ae369c03e828b2021126e3548da90d3a36e415e87391b4603b424d412d81da121c0388daf00b2018439c8da3025a36a41368077224a36b40679075077a108c1678da51b7241aca65412d8e72368c076848700e236bc0208da101b656bc0968f5d048609946d283ad093636e434e8dab097a0614a5d85992a3a1d7a24dc0411b420eb40e380db24b21d7c80c87510efa0ba4ae285991b5606140d5412d85b21ce46d180ed090e01c46d780411b4201640308dad084604b46d88087019e0eb4128849b1b722cdc1329364893701046d083ad05b2)) (q (ReplayFast.packedGroup 6 0x3674010802700c211b423880cf1b6603b48f08d0d254636821d1c7b9096a36e40588da5020a0524a498d9d02a236bc03080cd05a636ac6d38347074611f42388db71b661a1c2cb902509a2407a25ac0b11b4a04146ce84b51b521ee428c44b58aaa03340a88daf016236942f381051b3a01841658da71b56072cae5834720d613b427a84b51b6e36d406e92b31b6515560a88daf016236942f381051b3a15541a280de8aab04146ce80b11b4a14661a284b582a236bc23f81051b3a062429e807b01ee3f9206fc1511b5e04146ce80f70042009c03080d101ba033c6d98487090636dc7c18db0816300b406f80b10f7236a4166814d84c608ea058c14901be12d40828d9d01620b441668da71b5636a41a183a2816305346dc807b020a36740c4853d00a6052406f84b501623e040a88daf01ee00b4030824104760cfc830901521c636cc27684f51b6e36d428bc48725650536082814901be524c01682d5029a090225ac1511b5e04146ce8021004e00b4030846d08fe11f42388db91b6e36cc16a94a70e820904067832301da043c68684d101f24dc206fc1050292524c01680df0f7212d206fc1050292524c01680df096b36a41319033029b0c8c1a840df820a36742f28dab0bf636e409e805302a236bc23f81890a7a01ec39d87990fba1d3407b901509da037c27a8db509ee36dc3ec802d0746369c0a68377050e0a2432a95390cde05446d7847f020a36740c4807b00a614f4030870707163f8c34885950b4e36ca0a6c1511b5e04146ce807b031203dc29e901509ea36d427b8db700a61cec3cc87350e9245941cc814d1b420e940b190b4874705446d781051b3a01ec0c480f70a7a405427a8db509ee36dc029873b0f321cd43a4911706f243340b19165074a42d46d040df83120b4416680df1b4e36a46d995cd074505460a8813d1b5508c608295d4833f093c6d2418b820a3674013806101e636ac83a83471b4906061a28da482a305442488db7020a36742368191090a36cc06e80f70a7a122c6d8807f1fc9054600d81511b66425c0c08da90f7200bc20c85e5082e14f41188f812a62067a0c0c1511b6600bc20c84170042009c030818b01e6204457a90832b91054601784190bca105c29e80dd030236dc2818db500e2343425a8231086636a43a28f8102a23f043958da500ca001411544b5805e105c0c08db70a0636d429e82310e8a3e047e084330e560e7c1308da48303037401784190bca105c26884ed020a367429e80f71a160644239901500f6498c6cf8da5021606021cfc7b92972536c6d64151804e0184685818b059a204481381511b65097612e806684c309345a2825d800a088a118c1051b3a03dc2768132831704146ce80f7005e062c16682cb1b4a36ac6d38417083213b42f2923903471d0c91d418b820a367429e80f7005e008401380611a16033c06880ef1b42060c7f2807b1b3e042c0868f7e82a311bc6dc90ef1b6104f608286668213060420c4105827a04246dc82cf1b520b546d2824b1b560b4c6d3911b027a04246dc82d51b4a04146cf8dab05a6369c1bc81cb0a7a0982084c13d021236a416582cd1b56369c6d281510eb6062c2f283412475062e0a8875b027a04246d482cd1b4a36ac1658da7031636bc1a0881c831704f406690b882a304146cf813d021236a46d582cb1b4e0de41668da5039614f40d14109827a03340848107005e00b468581511b4a062c6d782310302107c09d823c8463062c6d781511b4a04f4066802f046210620c5c1511b4a09746868257020a367c09e8dab05a2369c1bc818b074e1ee43b49124831704146cf813d02a236946d582d11b4e0de40c587b900f614f412e8d0d00a211fc0588797020e095c1c382d9074e0e7c7dc8b110e0e1c246d983b11eb636da12ec1051b3e04f40a88da51b560b446d38379020e0e1c05c801b223a36ac0208da107561ee416c87691b4609741d88b1082a304f405c801b02a210f6121824d214905463dc81511b6e12040c58055020a367c03d853d2012401c39d8fc100c210f46d785e724b23f84009833f081a13b40a2443d827a03340848107005e342c7bf4151805e10f423a847f1b6605446d7443d8f7236ac0c581051b3e01ec09e80cd005e43cc6d785e72599062e082939882a314547aa413d827a36aa0a7c46d092612542478daf1b6e10f46d8413d827a369402a81051b3e01ec29e818b029e06340a8846d09261254247873d1b5e36dc6d887c1087b15544114151829e04240838d0b0bee0542130c75b03473f9c13c4151805e053c0a8818d020a367c09e8da5020e0424013802100c2033c130805500c2342c0d186c70c7e12d20d1c7110a2e165a0a8c14f031a04146cf807b0a7a062c09e8da500aa00bc0838109004e008403080cf04c21cf43e081a30e9603dc6858db70af636c42aa815106f2369c31f86c7087a0f046d78519214115ee6cf80550c8212d66718da684c3342c1308db708fa11e46d78db1214218f4ac0426180c2342c1308daf08e236cc25a84771b6112d62bd84b50c7a19cc36385170b29098628a90a08347053c0c681051b3e062c09e8da500aa01ec08481070a7a00bc68580b104c236dc0d1847108de36bc6d885150c1253fa0d1c02f020e04240a781051b3e062c03d853d027a369402a818d0162009c010806108da) (ReplayFast.packedGroup 6 0x68eaca908682a3092c15c87b902a1062e3dc82b505a60b546d58da71b4a0d041d3824b210e054680c8fd70efa1c9c171828b1b461ce409bcd0d00d210c42158dad1b5e0f0c96740558d3a122425e84bb1b521ee403085a70b5a36dc6d08ff7030e0eb40c58da500aa092c0a885e5034604dc1698dab1b4e0d0482690c8826f04dc06741a380b2016c0c6d5871a19062e6d487b900c2017416a85fb2456535c12f82432a1d05463dc80610572092c84495971b4e343404282d300b2033a0a6c48901e61a74685813da18212ea09bd56b1cd61514313413384c648aa086d56b0c4d03ee19f86a904c64c846d583a5209103e605280612219037e0a08d9c816303cc57a40a79a1a029c05680af01be03dc03080b1059e1d0207bc0a50052006401580871b6211dc6d785f924a5037e02e95b8816336846868da9016211b403080cf01be369407b80f901f645ec082c5fb0d1903ee23680610b2503de6d583ab1a1a029c05792671b4617ec1f18f412b55037e05380ad015e42ba058c2d51b4a4a8c6d540a580c2342c0138021005e04146ce81511b5e02c46cf810b021a0294236847f08fa11dc2388db91b6e36c46d984450c7a1b1c3888f5b258a3684a1582d5059e36946d48dab025a4a8c68640a58162367c0828d9d0a7a03dc010802700c2037c6db818d014a03ec6dc8519092a033c0998db323c242ac6d092b11b5104ce05280df1b6e03ec6dc8519027a06340828d9d0a7a03dc0998da103063fa2099c1511b5e418c07d8db901be36dc09980411a1a04146ce853d00a60634052813d0a324744873413381f636e40998da501be36dc0108027048604dc6d08041294234341268da8826f029406f8db7027a06340a88daf020a367400d9079029903ee05280df1b6e06340828d9d0266369409e853d02a203ec6d740a5831a04cc6d281511b5e04146ce853d014a068c6dc80fb8bce40fa052c0cd031a04cc6d281511b5e04146ce80f7014a03743dc8db31b52062c16782cb026e36e46d387450bce03ea0d1c18d026636940828d9d0a7a03dc1698dab1b4e063c1a39092831b037c6db81511b5e04146ce806109da13d46da818d01ba04f46d980cd256506360828d9d23a236ac0828d9d09da04cc6d2853d01ee0d1c0c68db90a323f920c6c18d0266369406f8db70162367c0a88daf020a3674029853d0042179c0d190091fc2401c80c9591045636a400981c72156101c6d18db30852100a0d1c1511b5e04cc6d285e70cc6037c6db8021004e018403e807f1106369c6d8848d019e4dc4321932e831b04cc6d280df1b6e05446d78061019a063403e807f1b4e36c41698db90b2e190c2f3932f110506360c68da9017204cc6d281051b3a014c29e801b201240640d18db905a6369c21e9086834705446d7853d0bce5644114418d826636940a88daf020a3674029853d059e0b2c6dc8da70bce01f410d923a829b01cc686413381be36dc09982d11b4e01f429e82cd1b521ee40828d9d00a636ac0c787dd0e9a033407b8061029a36841d58fe9031e13b484e858e829b04cc0828d9d019a037c6db81511b5e053427684f51ee636d20a6c133059a36a43dc81051b3a36ac0c782d11b4e01f429e80f71fd104ce06f8db70162367c086810b020a367429e80f7005a342c09e818d026636e4302851904820cfc8e89014826706340a680df1b6e04f40a88daf020a367407b802d0346343421484d10bca102c3d687b11f021cbc2aa8239067e04ca2aac1511b5e10a4121806889a3068c68681511b5e00b4307823a84631bcc1a8418d831a34340d1c0b11b3e0434017801b0042009c0168d0b04ca08e411d85f5179106360a88daf020a3674276814d01be36dc09e853d01ee00b40d191d10319068e0a88daf0852037c6db802f00c201fc0008db100ca1234222872f0b1e111c3e48599095106360298fe50e7a1ccc19f87b1000e09042f287fc829b037c6db813d02a236bc0828d9d0042009c0308db30e6e121c6d080cf030603b4686814d09da13d49598db4829b05446d781051b3a14f407b8fe90f5601fc2128db11eae36b209ec021004e018406880dd019e121c6d940df831a36940168dab027a068c3dc8da9059a037c2f2814c834736ac0a88daf01ee04146ce813d21c61d1c3d88fed031a36940c884f70162367c08580530a7a00b480a90c9001a369c20682d10bca14641208db906a2469c3798709127d063611884d11b5205446d7818d1b72179c0d181051b3a064427b853d01ee037c9319014834705446d781051b3a03dc1658da71b560d1c0d190e2831b13446d481051b3a06440a88daf09ee14f407b82cf031a1464ae8901489a304146ce819102a236bc27b853d01ee1ee42688db91fd2146603e807f0e42369a268c7b9020a36740c881511b5e13dc29e84b58bce56440a743a3832242ba0a7d17520021032058c14f096a36e40588da5020a36740c4853d004e0184167818d074656d48578d0c874712d46dc81051b3a062403d81511b5e014c29e846d091e1254244873d1b6236dc6d987b1078213dc83f8404829f04146ce80b11b4a0d146d48dab07461ee425a8db9016236940828d9d031201ec0a88daf00a614f4010802700c2134439a873b10421eec3cc84ed09ee13d46db8db5029e033c9b8858f0e0e16a41d083ab1b4113460a88daf020a))) (q (q (ReplayFast.packedGroup 6 0x4ac47f7842100220cfc6d6840d2ae6179405c823f03010dce0548da92b5e015c6ce80431b6611c40208da1030603740068373025b108492a8dac80e302a46d480711b5e010c6d983bb1b4a56441cf4071808636cc23a80a91b5256bc06e80411b42015c6ce818300a60eb40388db70b3e140c3a9874d0f021f748e7807d0012092c6d390391b4a0cfca8140a981d601d2021d5a100aa36e402b8d9d008236840968db709021ce46d1818300a61ee402180a904ca2bec6d240a980aa36e402b80ed1faa007c7aa91d30151010ead787b900aa36e402b8d9d008236840968db70902060c6d78f5909ee007402181311b5a36141de8da5081a09942f295d3067e08f202bc1ab09da015c6d9873900aa368c6dc84451b6a142495c9507213e36bc6d482651b5a568c6d2444580ae36cc02a8db9035604b46db8481088a13b40208da10b3a2cdc6d485030e9a1f542be87091b55140e3dc95a8888b01046d08187025a36da02bc0411b4256c402b95a083570294030814080af1434ad780411b42015c6d783ad1b42037424c80a500c2050428485151b6e16d4239887710e63f3a02bc0411b42437c6d880a50a0636b402c8043052211c402b80dd00c2342c1d681ab084e36d47c692550282368c121850b0a02542c0ed8da6835701046d090df1b62140c6d683c508e2015c28695af01ba06ac00690650fba36e43e1848f0952111c222450d80823684052859f0b4614620d5c0411b420eb4052847100c206ac803910d080906ae06e874f0355140e23880572b5e01046d080dd014a018421083bd1f1a050409f8da309da0cfc20287af200e3f0480483ad04a24b9448488bd1c1236921ddc26508e24ae403a8073083e36a405c801d0f5e0af4348823b0fb21794334439f9b5e01046d0839f1b4a563c2f38da324b640643be83ba873f09941cf877d200e107e238807524aa01cc05c8dad003a10841de823b0bca101a1cfc041083d09766d78da504ba368c0e3839f1b72563492c8d0d203201043be841f9b420eee1d691ce84bb0ae402b80dd08da02ec05280612b1e36e424784951b6236dc03f83c120fe0eec39d87dd20123f043939007080a569c19f825d1ece34321ddc0a500c2061c0c88da11b3a010407c8d0d29aa1ebc3d88fc10e5e0e7412e439f85720b642478db1092a36dc83f807f01ba11b485e8d0d007243645e882c1830e36820d3cdb9091e36c424a8db700fe015c06e846d039a07546d18da7056e1c7c39d876d23a904ce099849304c641cc7e541338a7a018409941a380c212440d182cd0a7a04ca0d1c49100a2342c6d481a3083e13b428a850d1b3a0e7c39387290e7e0b040d382408583037416882d51b56369c6dc818f00fa3f0a0d3c33f25f5068e8e58db50866037401883bb07860f2c6d68db108de068c12194611b721a443e241a3878636b401d83cb1b62472c6da8433092203740d1806681ef56c406a833f00a2029403081a71b520b341d482c1204e03dc6dc8db306f2400c238846f08e636d46d78db11b6e183428194fe86f309546d185fb241103de07982cd00c211b4813907501ee36e20d3c27105b2069c121855486970ddc8b541a79b4e06846d48dab075615ec1a58da91b560eacad881a10f72029403083b10aaa08cc11789eb14160de46cf815902c6069c3a987810b4115ee6d58da70106367c9c183790762240a1f1cda9010a08b41178233075a095c3dc8dab05760d2c143828907c615ea1a5d5b1067e1ee40528377063e45ac3ca87990e523fe447a834b1b3916862f295250af748146d145559b520eb412b81a10762260229ed2091b4600e40778da101e636cc02880d1017256c412a806304c61ca411d920f2b82570c6d345199b6a41146db443d885602e49028da309a21c9c3d3843d085602e49028da309a21c9c810872900aa36cc238805701a253546d8851901de19046d08da72b62570a28ccda91b461904ad244d1807203443b580671b42094c0778da8887b029403084ed09ea037a201c24d0f7242521cec33f027d09ce1e187b9095a1a4497c421b9b3a063c83841a38e4e1e7c23785911b5a47a42d0418b885610c483440a9815236920a6c039057a1ee473680671b4a1c9c02e902100c20af48ea8e6d1b4e535c6d241378bf216449678627079e2c62086c2d50bf648aa02ac14d1b521a74244849900aa02cc05a80b923c203b46d08d0d021a369409b8da7031656c412b83ad0f72068c6d6803b258e410c3958751208d068e15c87b9067e44f46d181cf04ae01441d680a5009e0a440198db1078601fc6d784772aa23eec39d85e505121e64346839d050d062e6d48da11a1a36940c58d9d02a30294030813e826f05346d4849900aa47846d080ed1a1a04346d2818b1b3a04dc15c825700a21ee40a8418b868a201a0a8c07d014a0184822813f1b6e0cfc7fb8187203504de24c805523c203b46da84890d3a34340868da91b420eb405c81370bf236bc21583b113f904de6da8d0d1b4236a41d6868d1ede18bc313826f0bc236b41da843113f904366d482571b420eb405c87b90bf648146d1951f2a1e1c9c7a08793067e56c413940559b521a74244806100aa36d40c58151019e02146d381371b4a17ec3468f6f021905466da805900be34346d7842b10ad04de1258db50f72068c7eb81510e4e0eb46d08041026d) (ReplayFast.packedGroup 6 0x48146d1803904a604c439687812b5a010c11d81a72455010e0548daf00e20b649028da300223434129803902621cb43c095ad1b721ee41cd868f0086369c06e8f4080870adc02140dd80ba01c416c80111a1a0184a6b83e321b23682054c0710f72004468680a500c2180492781a31b4636dc01c825308e602a46dc9073057a1a4412082b1067e1c7c6da91b91b6201fc7fd8244815318040308493025901c60088d0d1b5201c40548da5059a180409940a98022343412780f91b6636a4038805f01520044686806101ba368c0e48da70e463f5c3938275049236c404380cf059e36e46d584751ec9092606e8da30392369c6d480a90e463f5c39380f91b660044686846f049109d607c8db30022343423682499eca36aa0e4c1c901f236cc6d4807100be004468680612106071496c848b0d1e36b46d8803b085e12aa06ec0f91b6636a4038805f01520044686806101b9072607c8db31b5201c402f80a900223434030824304d2098c6d18da501bb03743938fd70392496c6d38db90926420a06ec0111a1a037482940f99b5201840388485049203e46d2424984c60b34300922a81f301c424280551b72018402f90831b4e0b0c8f984470152072ca938dab08aa116c6d88dad08f60efc21d87bd0f7e40643b687d9247609e41c8866e80e302a46d7807101f201543548db909760924223847f00223434a93845508b636c46d6842508764214203424987820ef4ae78db083e33d3425d41c788a612ea086c0111a1a10ac25e85ad1b6903e60388daf015201846d980f91b6204346d38085210641d46d2805b1b3a004468691d12bb63f7a086c27101f236c46d78db300e201840e38da504c64afc086864c838f02a40088d0d20ce1ebc7e0824f0e4503e66d9807100c2021c83a8da51b5e03740088d0d01f236e416780cf122a36aa0e2c2cb26f50566165927c81f3004468682c7049e004468680dd2b1501c60548daf00e203340088d0d01f2056418486a5233e09541278da31b4a084c309920882b300446869527054a3cfa07cc0a91b5e01c40088d0d1a1603e46d98159223e123c6d890670f621cbc09880392232368a0acc46d1b5e004468680a901f236cc06e84290e3a4a3c0388d0b1b7249646d281591b6212346db83931b4e4924382415988da36bc05480111a1a03e46d9842901ba4a3c38e8db924b236946858439092e44d413b40f9815201c423680cd018e03040088d0d00c201543548741090636e41848db71b6203e401d80391b5a368c2f082a501f7439431840f985121aa407c8da501f6368c7ae87fb1b4d03ee92d875502b103e61e080f9081a1ea43d68fe70f2e03ec8199503038903ee38f914501f503e627b80f882b30a2492d81c70eb607c47f385cf0c6209d4872829f1b4d01c606680c7018200446868061048609a41318da31b4a00e40388db924b61d8c7eb87b10e4e04c46d98741090636dc6d88815240203e607c8d9c826310a4ace40718022343401c80a500c2015424a8db31b6e037484884292b4e0cfc03840a9815236940ac8daf0bce04c46dc91571a1645da0acc5e502b236cc354848523e63d7c6e884bd237211a490f92a482b30044686815904d2368c01c8243015236942f280dd049211b4248848b092636dc6d88db9058e0ba46d683c308360bb42198db50a120e8c6ce42ed80fe03740088d0d0e3e2f42174c499085e11341df959d0e4e1e7c21d4249802234340ac82691b4600e40548da5048617942c88dad085e0922098c0a91b4a056417881311b66004468682691b4600e41218429049356743938fd728bd091692e8d9c82b302a46d285e502b209146dc85e71b5e46e41248db30d5247cc7af915b060d09260ac8d0b04920b2c96042b18866166c897959c849303740ac82451b7202a46d285e71b5e17948dc8db1002234340708dad0b220334182864881c3126423d803b085e11341df80e10f8a173c87b42458d3e0b3c1864159815236942f281590d1e1a7c35482f31b7236cc16385e71b5e0374030902700223434028812d237212446d88db700fe36ac38481930e7a1e6c3354159815236942f28159223e0c246dc82cb0bce36bc31591b9217d05660548da505da04c46d982890bca0044686862f0c56173c0ac8daf0bce10a424d8db9048a368c14d8c711ec2123c85f42458492071c01c959d03e2089e3ab872c82b317943158061237204b40ac84931b710566331919c825b017c09680ce8263179403080551b72179c6d78485102204b601584188153179413182cd2412483c0548db30d520c24158865f0c5502a62f28263241e369c030812d1b720b3491580a91b5e004468692bf072636dc24d848d21f904b6131911f0caa55c2054c2cd002204cc6864071844e00e47e340579f5608ea029d5bb1b39010e14582e480830d2c0ac40118082368402b8d9d00a6060c0218db301ba0044121826d04ca09ac6d48da51b4656bc1d6834525ca1d7c80c8fc11f021d443be812f0a060ba4004849d0e7500460388db9002236bc967801f00e5004602080571b3a029400884f71b6e02a403d8d9f02fa4c02054c0411b42015c6ce80431b6603740548da92b5e11c40c180532012401c0968983083e3e346d282451b4504b6021812d1b6500460208da100ae36740218db301ba02a46d495af08e2060c09883731c82)) (q (ReplayFast.packedGroup 6 0x1be42768d0b00a617942fa800d0d8e143c6db40538f2600446868061014a04fc12b8dab074e0aec19f800b01a202e402892051b46014c6da90451b6e11f438f950b23fe0e846d38db10e121dba029c0111a1a00e412b833f001610f409c8db92b6203e48f08da080870184052813f069206ac37c800b0176342c288914b0211003623e87a7001603440088d0d00a2102c2068429001a478416087dc8017029403080671b5e002c02184911b6e06446ce80530281010e005804323a23672021c05300aa36cc05480671b5e01c40218da505720044686824d014a01840a3833f01c21c9c7eb8223045200142f294ff21ba36c41748dac81c3014c02a8db300ce36bc0088d0d00e2010c6d2824d01be429a029cdab0016019c6d7818f0326014a005c0551b6602a403880431b4a0ae40088d0d049a1ee40708dad007610bc06f8bd10e4e002c7eb9595044503860338daf078603846d3808500aa36cc0338daf00be01c4030810d0832033c20b8dab05a639a2086cdab00e2010c6d282b90f720044686805100ce36bc2458db1092236dc8ff877900aa36cc2498db90d224992070c0551b6602a40338daf00e2010c6d282b90022343412687b900a201f40e5929d240e40242f2876d0fb21ca406f8dad078644ec6dc86911f7209e4335838b1b55037e01d842f2b39015602a80671b5e038406f8db100fe04b40868daa825b01c40218da505721ee406f8db100fe004468680510152019c6d7824d0bca3d7c6d6803b1fb9043605480710086369415c80111a1a09343dc80a500c23f8419f83472b7d03866d5848500c2063c0c981851b3a36dc6d090170a2a3db42d586790b29037e0338daf23721794021806100ce36bc02f8ff300e20b646dc82d71b560f2c04384850152369415c87b9014a342c7bc8f8509da4a0c6ce85110a2a076c3898033006a36ac0338daf1ef202a403887b90086369415c84ed2506367428a8db70e12064c1e584850022343412680511fba458446887d719e902a603880431b4a0ae43dc80111a1a0934054821b1b5502a60338daf014a01840a085151fee36da033c0a500c2019c05680a880cf02940308067067e56fc03380430301019e0218da500ce36cc06e80111a1a01c412682b904523f5c39387630f361ec406f87b900aa36e4930842b1b6a02940308063000e56642068da109da05046ce81911b6e121c7b692030d1e1c1c33640df814a0184054c0a9221a037a06ec5e701b9037e070847708fa36c406f8db681c3019c6d980710086369415c87b9096a037206fc0671b66121c0088d0d01be1094a6995890971037e0338db300e2010c6d282b90022343412687b91cda037602a8db8815301c40218da500220632033c3fd00e2010c6d282b90022343412687b900c2563412e842908e236e40338da7010a0b4c067805b1b3a474441880511f6d019e6d580431b4a072c03e8471002234342148071057209343dc8051014a0184033900921ce40642768223068e037a033c4710022343421480710086369415c824d014a01840c78d9d00ce088c3b18fd70e4e2d14003814109da4522033c04306823692021c0710022343402182b505aa36e40548db301c236bc03385e504ae0372033c0111a1a01c43dc804305aa36e41688da71b5602a46d980e11b5e10a40338da305b255a40e38dad0076095c07cc01101f23432070c0a91b66010c6d582d11b4e0b546dc82b5019a01c43dc80111a1a536c3008dad237200ec2178db1034e038207cc1310e5a0e9c3c091ce81bb0b640088d0d2ad21a4406e80f880cf00e412980670e4e40848ea40a980860b446d3807d1b560b546dc82b500e200446868d0b015236bc3009035228646e41e78db108f6043412f92ef067e34241a48d9d031e3fea086cda70f7200446868da304a60e9c3b340a9808636ac16880710f720b64054824304be0e9ca8740a980860b446d382d51b7204cc096847f1b56033403887b905b2004468680510152071c6d1950f05ce05341d5868f021a36820e3c1cd009e1784a6092ee8267010c6d582d11b4e0ad403880111a1a36b401d84250266069e3dc80111a1a090c12f80671b461cb41d3828b2a4504ce0088d0d1b5a1094096804305a2369c03882d902664bbcae38da2826700446868dad084a00ec02182d51b7211fc1688da700fa36ac15a807101ee368412b87b9002234345e8871f1b6e49147ad412d80860b546dc847f05a2033403887b9002234342f285f5025a36c40998dad00760ef421280a922d904ce75081c6825b10e432640a98022095c686404380ba01c40088d0d00c2010c6d98ff31b6204b46d78257015104b60218db300ba018424280cf005618048a140a9808636cc02e8061087202a46db848729ae033c09680551b72121c03880111a1a12f4a69814d224a22fa096c0550d461922054c0431b6601c402a8db90e3e0af41e0847700fe1ee40088d0d00a2029403090090e76401c3cc80a9081a569c19f8dab074e4122054c2bd0f720044686805122e61c9c2f292052a3e368a021c07105b2004468680a91b5e010c2f285fb1b7255a415e869101ba095c07cc7b9002234340988035000e00ec01c87fd1b5a368c3d785e1039a1e0410a828905c9037634884710022343421487b90e4e1cbc3d387c90ae9010e0548daf00e20b640088d0d00c2) (q (ReplayFast.packedGroup 6 0x10e17a83b88083082c090833a80234dcc9c2400f8cc25162006c6c30d760d3a005cbe313f60e341c889ea80131a34247864a800f10fc001c65322cd00060038d9d2bae00043058dab001603cc6d980091b4a000c0038d9d0022343400080af015603441648fd31b72018c39390131a710026aed800080070044686819f000200446868dab05760b246d483791b7100060038d9d001603440088d0d000202b4004800300a64782004c0551b520044686824d00123692001c0010022015400580f5001a36c46d0800f1b5e001c6ce8d0d0086369400187270e7e3f5c7bc91b909da1794adb880c801b001c6ce801108f611e400640039b42010c6d280071b3a00446868055001603d46d48001001e36bc06880630082000c6d68f5f25a6179427695311f022032021c001001e36bc00580b912fe004468680551b52002c068951f0e5a1e04ade80430002003c6d786011e81002602a8da90002004468680092b09015600080ad000e367400580d1002234340798db300a7014cadc40438002003c6d7833f0086369402a847508de209202ac0071b3a002c0088d0d1b6647840798da1100e36a2021c33f001e36bc05680071b3a002c06880111a1a010c6d180531b6603cc6d4951f0e4e1cfc09a84ed2069014e0078daf0022343423984751b6e36e430681a28087002c05c800f249e36ba007c0071b3a002c008847108fe11f46d991e1001b36e40538db68013073400580b9048608ec92785fb22c636ba000c0071b3a002c06880bb002234340288dab031e00046d480f31b6600246d28347227a003c6d14009800e36740088d0d001600046d480ef1b4200346d580d11f12368c01c80431f5a018c0049158808700446868f891b4600e4005853d000e36740798db3031e034402882432066540c0eb8da70bfe43243948fea800300340088d0d0002094c12680531b4607346d24001801603440088d0d000e36746d5818f000239bc6d24001801a004468680010072368c0e6800b0172097c11c4001800e36746d5818f00223434028800b01a200047ee40418022343401d8042800300346d580071b3a01f400080091b4e01046d181cf00a645640214053801602e40088d0d0486093411c8da48087002c068801100c63432020cdab0022343400480071b3a063c00580d106860152006cdab001a369402180411b5a029403e8da703aa01fc6d8800b016a53746d18009067e001c6ce818f01a2004468680531b5201560978fc92a3d014e00580111a1a14f4119825510710106021800900020cfc0038d9d031e002c06880111a1a01046d480f31b6610bc90680648083010c03d8d9f00120cfc0038d9d031e002c0088d0d014a018402991e11b420eac097903b0e8a058c3cc804080a70cfc0038d9d1a720044686872704ae037a021c33f000e36740c7800b01a2004468680510fba40243a68fed0086001c6ce818f001603440088d0d00a202940308db323c203cc6d08da91fb60eac8b28d9f2656560a021c0071b3a063c0088d0d067e010c7fd8da88087002c06880111a1a01440038d9d031e40247f6833f014a0184077853d1b421bdc1198fdb2022367c18f922d1fa1003e02187dd20123f9439390190006003ca5c8065045636b421485e50b2236ba021c00b01e636cc0038d9d01a20044686807d0012369c09792d91f0236b439594b8801b001c10e834c800f014c0a88007048601540d586f911c9001e0298da50022343412780531b4a054419f80431fae002c00380ef1b4203cc6d980d100223434028800d1072421c3948da71b5606141628fc30fba36e4237872080ab014c6d280431fae054419f90871b4e001c8f88da325b636aa029c151067e010c3c9800b000e03bc6d080111a1a14f4ad88dab0752014c1bb839905924412029c0111a1a002c00380ef1b4205446d580f71b4e0ea429e8233046e521c8f882fb1b4609544c040438016001c0798db301de36840d580431b6a14146db859f0e9a0344ad8910f1b55010e0d5800b0022343400380431b4a14f437a872701e636cc06880b501660294685843309a252e46d18dad1f1207341a48f6a80871c9c0088d0d049e0036005800701e636cc0d580d1002234348758db50a1236bc2148068800f06ac0038daf0a1236d46d480431b4a0ae40088d0d049a002c0688053086636cc006818b0ea217948b040538356001c6d785151b6e14246da80111a1a36a40218da500160344201874f0f8e00346d984730b3612a4256827323d21a44412400d8356001c6d785151b6e14246da8da9001603c46d081870b3a140a003cda90086369415c80111a1a09340d584ed000e1c9c3d38fd7001a014c06e822500261022029c1ab09da001c39387a7001a36a40218da505720044686824d1fae02940308db308e21014009839d0445003600387271b52010c6d282b9035613b40088d0d085210ac6d98db501ba14140068db6800f0294030813f002234346d480431b4a09340d584ed0016034419f80071b6e14146da842b00d1001e15c80111a1a0934005847d00a6061c6d091e120c604c4130800722921d8a029c00b01a200446868051029e03746d9842900a5010e6d481ab0016034405980111a1a0294030813f0df20d2412b80430e4e23d2029d0e7000204c2021c0431b5e36a403080a5027e36ac15d83490356) (ReplayFast.packedGroup 6 0x85239cd05904e51cd613980b5002e4fc494c910a8e67047c274472f8d8a13a20bac09f02e91cb608f84ea89eb13d4728410d81320432139c05d00b60d34139884f111a0d7c4234273a4d6213c42382730c4a4a42139c733108e213c02c87350dbe1cb448f891b0e5e4ccc41787250d2a0b6417088bb0c3a09cc48e472f80be01743318665188a2472396c847109e1cd41c6872f0dbe1ce41ae872d0c3a1ba421488cb0e76198c402472f80be017402d872e8e77017c02e85c50c211ce60628739108e1cd4063868d110e213c1c6873b11011cf61a28ebc8e77017439d47358e722242399c847018a1ce442780c70c46187c30a87350d1a1ccc1c6805d06ba232439dc665118e38ea2e8c5bb07fe17448de92a08e73211c93b862310f63dbc93b86230c3a215c02f805d00b6009400b9281243e151493c83f910c60f7494947378a8a4a0239ac8fd06ba232a399c35d119d1cbe7298e4c8e5b017402d80592512355a394c24b1ab91c9e6b4929b1add1c8e02c926d048e1c861258d488e3f0c14315471d8cb6467a388ce531c9a0d0471e46cb89ea393a35ac04d23cd1ace9ed82768d631bbc054867f244e43ec30846af8d8a1392351c25f2ab50b4e322864b05a654a2350c24918e105ae36593c1263505960b2816b02ce384a0b2c00102ca3752348c6910ac2500a348cceb0ab6331a33ccc7d0ab231d233bc07900fe372a33ac48d28f5148637c852123521b14335449b8dae126a337cf4509d119ae684949489eb13d427b84f31e2113d678984f51e3119a618b83508ccf0ea41d68e428c87190c3338a9906c22ad2333c35d06d22a92321ca7f150e0d7c540460f87a2475a306c7150b2d182e12a92c68c134c8406680f28bff16dc0cc85ae8bdf158c2b5896c8b5728341b289ca84fb19542e6827d0c8d168e2d384b68b4307fc19e459f8a5a290a15ec08525ed014606b8051057a11fc7ee459d868a22622cdc56b0ace2ae22cacadd0ad24d9a2c8c9730226272a2c4c71529421c5a079c0f3097915f62988a228af71b1426584cd16de462a2bac52700d2126421385b50aab15b416844f189e213cc726453d88ce4af423145198b76371a28ad5410d824682288cbad183d1436a3480330b9a486a285c0192a5914262c1957e8a0b009c091410f8d861b0409d810e8a07157c50244fb8d06459a268c0d32421130659f81bb0b6112e65228975022627320d2ca67141a06944b944b59e82090416a94d0895b29c4254c4a9138d12ae5d98bb489530d94504449d8b12478a085c10b02bd126e36c86d317f1125ea0d84348923315c67e42e78b8a0b9a245c35904a5120636e936088fb1b344a34479833244ca1d5c6b507550ba607982e888e311c43e84477810241da237c2472975115632794ce88a71c1c67044078dfa101a04ec173013901c60b780708897193c9dc4447899254da222c02b23d910f6327947288771ba4988443981b6459220fc01b21a9102e367904a881324e444744078da62c32202cc3b2819100e1ad912c87c70f0c1e684e8878331b463c857318e50efe5b38b6c8777012c7ce40ab815630b421584270846360a055c0ab077610c42168d8a87773c6c2198d7e815702ac78e43af8a8a16ba1d5c6bb0d8606321d1c11d022e4b521d0c2d9073f126434b439d8cb63ea21cdc30127750e6633288048727130427d80dc86f31994991932486e71514272434baa2e441c27243498cc23ea21a3c0f507ed0c163748f98815702ac79742fb967e12ec2d742ed9e820e02174c4890d410b9e33f91670c9a19547a842e58de60d3a168c5bb264a0b2ea7192a08593192c32282d30d1901a6332806885874c249f78a3c83b713840ed42c181de070215dc52101fa146a15bc3130665029e18f80a724bd0ad67b7904518e10ac62ee862a853f50ec19b428b8ca21b1426584cd1ea64c1c26f833a8447088c87a4279862e4fda13bc2230e2d09d6328930684e716ec415882d0fc21fbcab242618fde4a8212ec1e90fc21e0c35785d284a70d744dc424d823a13849e541838306410a124c5052a2109162dd86e10d6108e62fd94f484531bbc2c286890e25088e1da83b329421c5210dc05f163907266c1844b1b01023604681c91655076e026933907f1075e4ea835d13f907568a584168397007401681248353060c0d441c9964202341ec8b24838f046c08a92d483570134881408d811a2c820d3c9711482044c4e440e381c602820d1c6732489067e1c483911869064e025804702f506460819334831f0bfc106806080e303fc038409d81c6011404e418da296106a0c5cbb1177d061e06682cf059647920c2cc571a0d06063598f4c82a300c414382d32585053e016801b042905369c385d28273128c34941358ce61c52099c6770ce904c61f684e8825f53f489c412d862e0cdc8d3820b027600ca086c66105650426367831722723e841d983b5069e012c90540f985be0ebc3ce869481ef161c38b40f5805e007c09140e18ade339206fcced19aa33ea06ec6bd0d8a0d42068c3ff0bdd02be064823a815b36646cd87091af502ae616842f1b1902a62e285bf0c4d029e36486ed1f3e4d7c1a883b3257e51aca4240a584c60eca038c19502b501a62dd890480cf193c8ce95210c89019618e81152359018632f85e280ab1954a5182ad0cc62542029c54d09c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ec1ab89d4902b1b3427284e3023a0ca41fb48118256203633d87d78a8a3dba3a7c12b0cf61b3408f87050e9e31c460e92cb0fae201e50d856314251d3e08f854506e61d3c27584cb009e0fdc22d8461075e4b2c0bd412b8cf604ac48589211286238a3fec6b507ed04ae58d867b023e1ff40958339183a06748ed480596ea2dda3fecb1b025619ec08f94771f420ce419e804f0d8a1afc10d84e50fee14942a647fb809e453a3fbd483279d1f7608f8b1e825704ac58d47d98d9a1c149ea87d90efe4e8c0bb47c58f8a1dfc84c80ce825719ec366811f0e0a04ac2c38b1f0fb3139427485a902fa05dc23080492a1a0582095c67b023e04ac38b40179286047c3668f4d041607ec9fd80168faf047c274894317820fb43d383388edf1dbc4b147d583960cea3e8d3c90e2d1f2637886b28b37166c62c466f8dce04d200bc0170cdd0af600b82bc8a43005c29046b3802e1aca335c0170cd505ae00b816a8a1b005c28643bb802e0eea2bdc0170af5162600b85888517005c14547c7802e4ff21d1c0170745093600b824c831f005c0c7412d802e04b20c8c01703211f1600b918e8f87005c96a47c1802e50920e3c017038d04ce00b81328f7f005c7f947bd802e3daa058c01701611eee00b8bc885ff005c17f4327802e0c9a3dcc0172a691ec600b94b68f5f005c7f84157802e055a148c01705211eb600b8ca88f57005c9eb4279802e09e23d4c01728b51e9e00b946e8f3f005c9f5479d802e50aa3cdc01728d1023e00b808e8f33005c5b74797802e4cea222c01708891e4e00b91708eff005c8c6477d802e3d4a35bc0170d6d033e00b80ce8067005c0194779802e3d123bbc2690d551dbe08989ba8edb172c9a04637a38a18dc7cb476ba4be1d26a4283508393320c62f81c90e9231fa3b4c01728711d8e2ad856718b51d7e2b48567156d1d6e36791ba8eab16ec37094308e9b005c0659519231d1d2e12b8d588e93128c79147438d7e04d23a0c55b0ac231ca39dc9bb0e6f0d6c4ea47358b8a527233dc67b14291c8e3648f4c8447005c111467b8ab62862177c0170cf645ec1774277802e09da35cc0172a79134e01684d28ceb1af4a3d867522510f8600b94a485331bbc33f871484e7556462d855b18b109162b5855f18b5084636691ba839331a49c08c80818f005c86140c5802e50b2061d1df02f902d60ca816f0375017e1f284e280bb005c08d947080b72dc437f405993fa288c1af89d4804b03f40a040238b8a19543268f51267d00860e48d12802f005c13983e100464a04010833d053e15148cd911480434a041f0921f250209cc1f086c9018a02d4010801700b2016c2a288570b4e04a44218869004a218c3a084c3245e0cc419790e50eb21cd49f882d901120a9c04f8309107a197430e829910f622043bb824480b701641f080c701863dbc2cb4059a5020f8402c86bd002e0084139805b2aa6048c1b98863245e1ba402f886910ae49e42958e2680b71c041f04059a5020f84011805d00b2008400b8f990a8a04a442b884310d2218c012805b042220dc3a58d270662354a108c3e1004609cc02f805d00b209bc30e862305ea49e443d883d03d23ae202dc3e11086008c139805f00ba016c02c927104de188c17a887b107a07a471b402587c2009400b83f903e317748724023804621a41f0921f2501008e01183e10e6e0f847cc86e90d7a3dbc01181df09c6178439d8762804709cc9408023076a24643ad827280470f8401193b50e75008e10883e10ed21b2406380b5002e008c3a1821503e220dc35c827307c21b240108017036e04948cf87490cc21c8c44384a110b91d0e1f087398bbe4392108c4ed0e9a0f8402f8021002e4a0409488570e7248bc10886e90e861d5493c8e268eab0f8436485ad0ebe1d023a1c3e10e021d0a39cc3e104e6005c87281b70eb233bc93f91c684230f846e98f99002e008409486c9018e02d4011922f0e821d5410887390c4607c410c475b836e1d6a3a8c4251da11d363a68527250a0f823a6c52704e60f843648021002e3e6435e86bf0e8606dc3a88339024a138c2f087690e9a3da23b4d4ed04e51d8e1398881112221eca7288868ea309cc2938743036e0f847cc86bd2362008400b812306e6218c434852b10ad1d0e13983e11f3e1ae47da926e8d7309cc1dc82690e8516762ce8e331c690f861f086b9233609ca3a2d1c702f91ae643a888d0ea209cc35c830305b2221c42b92870a761a5c401881b0dfe1b643a2475f9d221c121f0c8330abe21b21dec3bd07c11ae635c88368eb715a44514755818602d42d681bc8ea7194c8cf4751876609ca357c6af06711d1602e805b24f51d0602f80592516389471084251a491c8e3a0805d00b23b0c1278d6c8d73090c00b80230d721c8c8b487050bbe1d3431846b984861ae4868919e8d731d1412188ed06b223fc86886b88e8b017402d834d0e891cbe08f872f23151d3e08f86af23151d3600b802304221c7410a474384e6031405a801700461d0c8cf474b84aa093c74f474387720a943a183088e93031405a80170e0a0a94184937d229d1d161b088468423005c011874504211d1e32c919e8d731ae43824745802e008c8b4894c8d73017402d86b88e471c8c127926c8e874df410a474180ba0164394c2570e511cfe2128e928e77189400b80231846) (ReplayFast.packedGroup 6 0x246654d8563154121d643a8bd70ad62a7243ac5690ace2a6a439c8750ad221ca48ac55d0ac633aa485c1fd0ef11e3e47480f50f1d24264848acd0aba2b9a484c56b0abe326a482d3710b65240e7d788ff87d20c6c34448fd93ca0d6c4e546758d9a19d247ac0ff070523b64c0835f12f923ae2b5855f17b1238e4be835b12f523463d388cf8d120ce2465c56b17b50aee474878f08260aea464cc8d0ad62b6a463c5690ace2b3245fcccf0ac2340245ecbe50ad22a8a45dc1cd047516d609585b491472d445ab4899a8960492448c047009605f20fcc4cd03f1223617a8758910f31bc5334825904a328c2b38cc6910322046648563191922062b08ca48413158463341f9841207e4019487b8ab6159c64d4875964e15ac54248738ace2a0a2e1c5c10b861a22436c0c9016e0c22006c6bb0d860d4407e814101920032434d337137d218e2af856b19312176264853f0a11215e90794610c8d213e09d8350801b170c11d800c908f0da44ac48438df2526241ec9c906ca282a41cc77d0b8209e232bc6571f5120de90483b281ef1bcc07b46798cf22932419c567146120c6520852d149d209e2b48abe904b15842b18c8a90470d945cb48218062007c10a481da90a0d3240ad2e31976157c56b40dda5c64e3202bc0dd00ad2036264852483bb077432447fd835a0ed23eec7790d8d115e22b89c68fa31b343bc87ba888b007c222468982421a221d1c6c1074613923b5c31f0ed51f2636086070a491f0602e8fa08f1f111c3c7437b86f613923c7c3f722811d7e11986f729d51d3e52a852d148d1cee851834e8db315e4688468ba1ea125492245219836072c09d85208d13046401946798a5a28fa2cdc5690ab62b8a2c5c68b0d12033a29bc5630ac23222285c4b1021a003c98b8d1a838f46ac18c833703ee081436781910a6e1f040e381190a1514de0c89392848b091439d427396e60d6c29b424584e6258c3a9824484e7014c36790c104e5133e26787c08aa706e4288c3010771142e18c8337040a0e0c8d580ff02491176122858b157511263af859a84e746ac08f8272878315ec272405380a6142c02983c118fe156463b43c1a33601621bec53f22810c5625885b680a7014c3a7805885cf502c50d4149823e1f42029ca230e7611743e4867b023e27b41be81490a4e13ac02982e708c2467a0a4ca210db2047c00b86ff10321e3c3ec8391265a3ec4413902b062a198c2a9814904e205ec0bb81b70cf20f042e291a50a22191c32984488fb3005c512437d8f9219ec4f6811f002e067c1be85270fa31f74272437d8db21bfc40c878f06fa0d7c61a88270aa630ca3e4c05923362f3a288c5a10c610e263408683019d067e1c4819f177106a601c81a8833f0e240cf8c12871314441c48bad17a91f1e108867a8f8b0d8c4dd458f8b1e1c5a3a7d35d0d61005e33d86cd2376005a33ec67d24891d3618082f1019d1ac64ea8361130519d626487c08a17142c560445d88ba258a2c5c55d156d005e22e80168a17157c63b445d8abe286200bc01712c50e161c2856b0aca31721c2cabd0ac62ada17bc2eb05ee033a194c197028904ae05d80cb0375005e09580170cf60ca41c283b488a301248e34385836e06cc0d6845102de23ac1c183850d7e0af438a4451a34a139435e87d0865304ac00b93db0f8e0ca2224c1b7036602742a68b311a890ca609583b50256005c0db87c90a990b9e27284cd01290aa623293e507c1088e063864c802f005c7b782230256005c373867b054f372413b422398e2005a010c0211b2611242288d14802f19ec36687050ca6005a0cac0f702c10256061817a802f04ac33d845d002e025408b819504461bc41534223823a1b34382809d27c1065633d8195099619d431382e70d61065622e867b002e02542a6811f27be142c0ca8f631029065635c812a812b014c2a686cd0e0a1324274951305524c12029c4e509d6133426583f70ffa012406140179ec619ec029845d002e132404a819502f24b2c38b41958e2e4f6438a4095812a19ea00bc67b00a6045c00b845d0256065411182a7855205e415383b28553162c0b042a790b61622111c54d27be20542858222832b19ec029809582561b34382809d0329014e22e867b00a602520cac2a70771025622e867b012a13a43a784ea812b4f5404a817b02fa54548ef4095802e04ac33d86cd012a0fdc1118328802f19ec22e811f002e014e35e86f100a5005e33d811f055205ec0be819523be476c00b8e9a855319ec08f86cd0e0a0aa419e445d825619ec406874d0d7a117408b811d036e1f147df858702c21d640bc80e51d991f16a8c91b51bb511769f884e908ba2cc47df80b9016e02ec3ec474d8d9a06dc3a68117023a1c5c2c387c502c213740bc8811a36a16da3e2cdcf018e1c1436381b70e2e161c8ed8179238e1d623a6cdcf293e2044389874d0d0a1f12408c5850b0e1f62406c67b02561b3438288111f7e54640db880d246920466e785850b0e1ec43ac480d854e1d62095c12b0ed31da433d4807861a0aaa3b4c6cd2182201a095c80d02551d563ce87688e9f13242a643a18742346a095c12b0cf64f8c58d412b93fa19ec0958a1d13da1d3c189881d06c61c0c4c18a17133e18740f48a1f0eaa131450c480583d2267a3a7c74f1022201240ec8110cf61b347a688069037)) (q (ReplayFast.packedGroup 6 0x46ec334827f0c622b2c13a466984fe1f5489c829f066e3df419e8acb0a921b0c88a8275003218ac1da81b9036254141c482271ef20ecc323d4870c99089e99f9033076507b611381ec84ff19a418c86cf2356012c09280ff070e54ac13f40098012191a571cae317b931be01d83451b7931b6328919e98d7191c3248087018d31a64ac8569130d19a61da83b301de47c463486310c561ba457486691f3131a61068c688cd303bc36787010cd21c14a828f890ca2447c31585c5267e3de43264c69a23e5342633cffd0679317e026889898bb354475d84291d6d316e0138a7498b33bec7824c459abe3b4c2178ed886d7093c86b836b0f1a1cac2688de1085e378a621c5e117450afe15f82c71ac930f661e8d5d084e356a61ec42b08663b5261dcc3b0496093c6b74c3b9abe095c7624c139826357a61acc35068a0d047274c359c7e3b22619cd5f1dae10a476c4bc59d7e109476047518ea22f125d1cba307f130b67c483b2983f1afc361803f1131307607983b6983700bc00f81249833445419e4c139da6109476b4bfb8ab225aa5f6c0b9019206f25f1c65d07ce46ca3c4c36b21ae1e2469590cf1a752f862ef919e97b742ec90a4ae993e60c5c0e140b181623d543084a4595d229125ecc5fd03ab452c7bd81d497af095c8af4bd584ae09541278e9897a335346a784211a952f165e28d5c979f10a474e4bc9854a467a5e2cd590842356a5e0c24f0ea31d4421784291d9d1d463a88ed4977f35a42108d6a977716b41da4bb5976a2eec2108e531a652eee69883431ae9018e1ba878d0e56018c26880d91bea10946f84bb59dca34f46ae875d1af12ece21784251cb92eb6a76833c972f0134027833c96ff121c2d84b7d9ece01bc090833c96571384529c3e516551bc6534852f14a5133626684e309ca0f9408c80c58de203125bdd02320520cf25bac4b701552dce06680bb1f0e488a070cf8920660cdc91e833c81bf038406f4b718d860f522e4c6c30b8e17225b7d1c923ea4d525b6d5110e2d2d9e150919e96af15a42ad896a95d315a42ad8ae881bf3374682857901bd038666a80e101bd070e19b83390096070a303c60706a52d2e2f088ff066d2c367c3932895f71bb40844acb95f60cf243dc87b197d21ae435853310b52b16649855f1589245648a8c990ab2328a558c863159515d62ba842d1f292a464de855d13852a2e9b48a8a951b2a442b58b0c95132a242b5855d15192a26544855f16952ab65588c390abe2ab2557caaf0abe30f25a8c6d50dae310a1d1c3a327292d360ef85d4968b0e9c34a4aa797da15a45534ad5a8662b5259fc2d50e290fc62b483f0956315ac2ae8ab095432a84a028ce8952b159c5a64a919522157454a43f18ab62ac2030c8d9041a01848d68edd07e21e9a59bc3e70f4d2cae3788338964f2c9c2998a290aba2922593ca130aba2862592cb250ad6157c5154b2592d615744b2495d8e5e257258ec3e907e22c72590ca290a66284a58fc9690a66258a560cac106712a665558a98963b1e9c19b4ac78b7a11f255ac54f0a352aaea3b894307d21eaa54fc075205a408ca0042ff823a045c17f4a9baa06460254cd17f023e1feca3b42038c2e080c32f82ac87430e840864a81953215ac5dd45918b22290a4ffc56713fd0aee37a84c90a7e0aea497c1ff11d7196c17c82ac8f93005c6354175828a4734a7b80b7032e05d2399c8eb1536157454f470b893a1cca2bdc2070af50ab615682b31e821c2a0a9c143028a041c0a9479f8dfa4072397c55f1385170e8d0892f0b862aaa0c7ca81158d018674d818f00c21b0c020460392de4cf450443cd88360f34271447988f2180a378c6c51569091637e82448c171aec3e443798db60de22bdc79f12861cba01cc0390c1512764a1857a88f31bc424e4231862e08c2078c0f108f119de03d86769633132c5e0424d89ba093209bc493026d29d618b8c1a906320c453a4b11848e43e2145d56b0515063e46c818e864f4f6c19347ab8f562532586c55f16f92bee026911493e753dca5481428f3f250c3cf452d93e214b44f940938cc2024caa64ad18dea1b0c56887a682ef1dfc0bb4af587ba0f6c51347dd8dde1f72573c6cf00824fea571c3dd17ad2b7e2b58a28919f14cc50145c98b92233a52eca5d0ab2299a56ec15b07051f763e187dc95b7311c18c91ab023219d256bc6f720612b462098610959b25dc2af8a60838f311c0e34ac99c0a25fa438c55910e12b063628bc115692afe4ee8abd8ab6276255dc9dd0abe257a1e0c943023e0f0255cc6890f320cf255bc41312a12ad618d868902621e9a552c35f186d2a8e5f0856117f52a86a028cc49527291c2b48976899b1b142668a8789960312485c4cb0d11166e2cd8a3e8e5f047c39784e9041e242a187c2a3061d2a160a194f7099a1392541c145032e0ed22cfc59f14a12a062ac8ac891932a4c2b49352918f231c4644a7f92de15ac5174a31a5d246040aa8283019d144e2898bc493f7325c644855d197527b649c835f10e927ae5bd8b7e92ff253410281f7128d2546362831d0a35253619b833d02361e9a4a3c7a700ba0ce248cca070ac22802465c9190aca232a49fc93f15be159c568493f8ad215ac6484939a69215a49a8492193b215a44af491f8ad2280248ed22913ad246e19b8339029e30623eac31b0fa9) (ReplayFast.packedGroup 6 0x17d441b41bd806a018437c8317025e3e8489c86cf037a452c1aa849f185e153c44c81c31ee9127e01a806122723e8409781bd06aa1be418b86cf1132070c3034355862e1be4367914b099204640e8864724a506f63ad81bd0c5e06f401a8061025e3e843ad8355062e2b1c31841bd80c204bc7d08035037a0d5609280270a4106f60308fa1062e00d490d811906aa127c05980bd0379127e09780c686ab018489c835504b60ee21aac061062e0d5401a406180c200d43818ac2811b12dc046836b01c3038412a824f1d39023637e84b7011a127c7858eb116223b420e3c75117661f541a2897c82973f3429241378a9e445400f8c2f0832144428f4061958604dc1d980610eb6227c134862716960cf209bc06107661d6c0a5803508260bc420a81c70dea0bd436782690be604dc19b86c52a52479223ec5c908fa0c7418d8ab8829701841d9814b006a1bd413483370d8a0c7455a414b80c20ecc1348061113e00d42e4847d063a0c6c55c801f0dea254436783b3067a13849f48263230a2f72030c061158503866a782471ab901863ad862f076603843ad814b06720cf401a863100c2083c574851b95a2447c07783b4829700d43ad812115b6052c19a8646829718c419b831b006a146c209868911b2052a28dc119006a1bd4264851b09c209d260fc31717c3070c1a84521862e1b3c2a7852097bb1bd43e1861084372e5c10d4bdb92b22eb62af898a8cd319a46224ba3a18a52a409f4045808a37d21c2c3851bf12de65bc8ba3086210cc77c4ba39ada10b46b44b7998b235ba599ca6f07ba290a596c4e129690b3616692429653033405d830895f73c5c2178f0c94cf17cc2834a53809e2e8a031ca5300c610942178f0e94a73c2c6ba84291e11232e2e288ca8d6322b46878425115e000435881671c0d232e6f284cf00651f3670e8e21084a38923a2c42f08523bd2396cd211a4911362268e291c3d1ac670784251c21191e2e2847c8a23032c7e6449f8a22127c2528b2c8a232ccc2508b2880a742ec6334035806a014c5ed833c806b014c01a811b1ffa408c288806e80a700d402986471196250c59594768c8f00d48cd803500a6152408f947722fe2aac9f19515233e191c0d9906f0129191e08f919f28ee2e5c3a283b880a7014c14f873900a60a7c182875b29da18aa2e3ce611cb234da1e0c943023e294a029c7530eb600d402983c10bba467a1e0c63107820fca0dbcd6f1e0a10a4781405380a606dc5f09138836f014c9398053036e1ac4208c20704e906de02980350e5a06dc3e685290eb602ac2088faf0c2e1afc8e491f50e262f02208c053006a49d45dd87ab036e02ac39687cd0a521d6c31785fd08220f843e68bc0836f00d48cd875b096e49cc029c753006a1d6c02981b72aa61f3424393430975072625b81c880a71d6c25b86310c4e1d7ca76875b0c4e18c401a889f12fe171c0188f7d00a602ac7bc85f90c0209bc17a864693e71d1c1f948cba3361522353c0ab16f113365108a130946286a031cd77084235e201ac03500c62df45bd83011f25018e36791bb00c503ee5cb8087078a2342054d5190445018e07d80350d9e018c5cb8a67175a2bec89c8337067a27cc44f86bf043623fc26683b30c4e02a413183010c221a041c486a70bfe09fc61a88ca978316341b593ed1e712eb62708bac94cf018c01a8afb067a138414f4385886610a46fb436b86d6299c2508a2c80c703ec01a806301522bec13a8627066e0c6c19e81212272227c46886bf0d8a3df48cf8655014a09bca438c7506db0f5431a861080c703ec1218035074a0cac37e861d29e22bec89c83371efa0cf414f89f3113e1b14361831b0242151425b88d1076654148728263238e521c15f806307090afe7bc8bdc80c70f545d987510c6a018c1a28bd1057e0db49724afba9da03ee36791bb01f60cf401a8afb0c6255ac5a5cb4b04e92bee01a833d02420cdc18d86c31efa44e414f8bc10a8a138413a950521ca18ac5dd88d115f63de42fc864d050e2fb41da4afb8d861b141ea8635267d03ee36791bb01f50a2e7bc91f5233903ee07d8c6d0c6103ee14580fb006a2beca634963933e27545098dbf12c52dce2ac8a1895f730b42e283050c2a15144108b7308760ed41d980ef223d03ee32a820d01f50a2e01a8afb062e18c4317828b17f92beea828afa978303841d946b18d62288a5dac345176734c45d98bb496432c842b58b1e9777311c0a54bb5a55234ca031c7511782018a2bec34f017e22ea13fc27f0af92ba605980bf06111f563a8824b178235ac5e684211ad11e264c686f18ab2262a1bacbc117a10dae24f84a5146509fe29886f0806b1b3c01a827f066e307c19e427f97b600d2031c3750f1a1cac1b5806309a231ba058cd5b0846356201ac035076501161a2891c806b09fc5748243074a0cac18182f505e231dc89c87d515960cdc7be833d04ea1afc361831d290e445400f8035008a31e405882410c4e1bf414f85490ea62eec1da909b08921d440318bb50f1102c644f83030c3a152c02980ab04c602c463fc7532a3131e67bc93af0c9931de134827e848b09145114c759ef217e43264c7384ea0a4485f47bf87e60a448954223897612243df80c104452f768fa864c8cd319a46ae84311da119a6219842d1ab114d679e8cad19a614d4681427f8d9e))) (q (q (ReplayFast.packedGroup 6 0x50f424d939714fd14de2b58a348a47046429b8799066a07dc01a809b0a8a14fc27084dd02421b3c06386c70df62f641ea84410a4514de04d83370a8a048401a84150a4750f4556835f0e651486a8c84bb019a0a1c111409b8136146e43888788a230204041800b1b8a20d2075c00b01d5141e35f8ab6893f157c2b28c9489231c0c567448d8dd24e7a23ec26515a103ae57d8d7a80c3019481680eb00c1026e8cc809a887b18942a7409b81362b4a20ac3190f4e05441cc4245a8760ce20afc00b00c5041661a8e871771026e108809a82030d041d389d28147193c21e864480cf0a4421e80668137026c0fb820511a2172c0178779040e00d4367810101460c648d586c7020a1de40af41a99d0e05a661a89d282bf00bc0a1858d15ba0324065817f1f6651f420a815f0dd24fb4176868d083a4b0c380896317820dac61e8d971cc64154783415f84fe1534122805f1781028e1028207006a00bc051802f0b96077c0df86cf066a1b1c0af858d03521ba400593ed1cee3a34a7d81a50c0653840b48970835309fc2a681a8820b019405b8adc820300d404d81f7040e0814082831915b61b3c3bc88d10b96040220ac0c9016e0c2a1fed48307050416468802f020a028e58c80a3001606fc0af8dc5026f25b42b18964820b23442e587790d9e0cd446581018d8e1bac313409b806a1b3c19e83371efa040436286bf0d860c6c04d9115159600fc082864f05a6189402c854f185604dc7bc800b1e1a06f66bd84251e2104de3129115007e2ad409b8355290e3a82082c09b006a3df40828549058606a6005858d27da3c62082c09b067a445401f801f006a3df419b831b0d861afc3628101020a02e405b80bb050e04fc9fc91e50a9e187434641878616553a082c105027e4fe42a78187019a0c2c91241878b26033c292818706aa1062082c0c901960a1c18591e5020a09ba04dc337067a026c47f827481371d6c04d4167827e164c406409b866e0cf40808f7d06361a240908035013602e405b80bb050e04fc2c983990146059c9f6808d001637bc770828f1d59059e36186bf101a0f2c2098414813700d419b833d02023df40af8121037e090c5be809b001606f4a7b858d27da39dc6f78d7d1d5a3944746816717f606a20dec703067a00d419b80590c4e1afc36781bd12a2138438280630ca612da1e0c41d28fe0afa1ccc6c3038e1e9a004c2870011096e1d9825b06990c3e40a88c701ba538449f430996ae4b7a155c6db0731099e90c866a844f172c6358f7b0d19071e220912a830b172c326410998ae0614248856f19cd0236a0a89a880cb3d9c037803f0679018632a82b2806b018401a826700a60ee2030c035067a3ff41dc8035228e0cf201ac0612336019489c80350df201846578317025e1b3c046820d220604240438ae118090426032812f062e00d403086cf227202340fd820b0b9619aa079c6530011023603280350df20422032c0612336018401a80f30e3a0234555820d00ca197c93a88d90d6e0cdc4a683c30d7e439455a408d81e6018401a86cf06123e6c8d88f4d096e0fcc1138085010202cc05e80bf0182227c623893b1c1a1ee442d808d0556071c9ea833514cd023601a830900c203cc3678f4d1f36089c42d889f016602f406080bf0f720e94195911907e60232113c061006a0c247cd80f30d9e3d341f9820b22fa00c4017801f0c561f0c209822727d2123c1da81ad0f620eca105c94d03f6082c4a3430981e645f431840f381e60184166d27315563012079c0f30765086e25285a481e71d6c5dd821b1f12018401a86cf01e60ce408a811b04d208540e986312362141c3158bdd223e06cc1da420997661d441a28aa281e7086c166831b066a09a410a80f30ff6011c23e84650612260c2078a131436008410484cd2a762872184c2cd04d203cc19a87fb0636085402384651f121b0c18483fd03be0b6401a86312362149c18783c10f661edc3f088090bae298c7d388be88fb086c7c486c306320cd4134831b042a011c184882123e24b3c291440f942a284c1ef8a1c87830dac21a430f95ea14dc66283d919410c2603086310c564cfc88f81b302f90b36030811f28ee4f8c19c8b9707820c74187809484371b3c89a8061066e1afc362833d02362eec01a86cf04360b3428d862a8437018419b86bf006a2eec8bf8f7d129a0cf408a821b0636521c361861d05e20c2420783cb07c21056346864c8613018419b86bf006a2eec7be833d06020bc418d94870d861b141da81ad218a033c292848d092a193210dc6bf0d8a2ad42098626838b43146294061876600d40e286f9062e44e403083b50362086c084837d246e0834573421b8df20c5c0978fa122721b3c53a88990386009c1a9825b241216f4305847d0afe1ec20e2c75b00c200d490f821b038a07fc1068630838b0ecc20a821b00c200d41da80ef038a0c2416794d1093d1056134821b843651140308035082a127e90f863084370cf419b84150d7e1b145dd8061006a487c1da90c518a6086c1be863124e64b8220ac3b305ea0bc419e8f7d066e0c6ca4380610aa6227c36186bf0d8a00d41da90c50362314c06784152372103c89d864c80c31d4c030447d862e246a1aac60104dd03ce59480f2837b104c23e4061806a1b3c03091391f4204bc18b86f9037a1c0c44c81c306a6) (ReplayFast.packedGroup 6 0x7c015921f063a1b1437a91790d9e04141048c530a4a160c8cf816102f2118422c85c884130c7436286cf2906126c09f817901920264a94839883e70c6c362897f003202047068c530f5904161f986c30d8a1bd41b6870480cf01c40338c4727c625fc08292c3180905d61fe838302de06a2082c6cf218201c403393e302ea189425b8f7d040e0fcc30e828d04be09ac1348c4712fe0c642e591ab07fa00d41c18381146205bc32084930412089c9f482c3020905d6038806706324f8c2a78f7d040e311c4bf80350d9e09ac8dd86270bf217dc86083c702e9019e038803500ce2b220a8c61b125d019e03392c302a107be2dd85e9237a174a0e0c6c516e100160f7800503e5054600f802f0062019c03880350b96054432281850caa0a1c05c80c9013e05849e84151878a01c4a3b8c0481470e342b3855b187230841c58c9e80cf00d40388067038e028c702897f07860542051c071006a2b240388067038e00c41e781c1089624bc05141c180ce00c4398807107960f3c00f81c7092600d4367861d051a1a347b082c9083a032432a86eb013e01940e0914b055a09ba1e5c0670786104403385f90c4d071e04383cb12fd0546329949b15c225fc080c5cb018705440e340678ea6019c31280670c460404038861d018652c40ff806b22fe0fca061c0670c3a0a34311807107a22e5c1f995151662047c0618c8487a3019c30e828d00ca12dc080807128ee089c353428d817202ec34642278d9e51dc2a4806b066e0ce40fb8205022a052490c851112fd0526063863f0c6602fc113406b8d8a1b0c1ea921912fd019e03581ff00ce19c4475406780d607fc033807100c20524146944507e50a3601a817480d701c4033806b006a0524367869d0c4230ac1f980590156164c032833d066e02e405b81150d8a1afca94813f05190f26167830a855b0cd40be406b806a01c4033814902021b3c25b805902ce09ac032833d066e02cc05c806b022a1b1435f86c3063625fc14383870f7e0f520b3c6cf01560fcc7c88b970bb20fd463183c7040e0cdc35f838680cf00d40388e0512fe019c0ff917f0a9d019e0b3801f005e00c4038854f28ee0f24033416782ce01c42a7857b0c4d059e01a802f00e2153c246854d023e51dc24e93050fee149424a819d02cd04060808641182207fc24783d11ec2195415643d18c3a0404038808712fe190460883c503fe51dc01a854f00c205d65ba8058820301c4043897f078a51dc00f848f006a1b3c32083d1066e0f4c08081750a9210f4312861d0d1a3d8405c80c905aa0704161828d020910f637d85930ce212da0c5c18b184d0406367863d00e2021c4bf83d107a60cdc10383c528ee00d421e86f50a9e040434d859380b215d613580aa8203123c34680c90202409428e443d878a14421e8c071010e25fc00f86bf07a225440ba8641078a51dc247803505860a3402c86250c3a27f43468f61262a3a1a146c28d0d3a12da146c035015640b4029826d04ca09ac7438c35051a2ce21e8c5750b1a1afc038808712fe0f14a3b83d1005e123c55a843d0c3a1a3406490248aeb01c4043897f078a51dc2ba85488317062c1c88bb1182d15d635f8071010e25fc1e2947707a200bc018863d0a4a04fc0648635156a10f430e80088a231bac91f445d976a1d4216fc2df120d107e20f845d19a10fc61f88aae871b30945de838b071a2eba22ec3d907ba32aa20fc3db07ba323a1c3c2750ca20a4416941b7883e050a04dc0c9016e061a038c09b00e2014c03280ed0a2216da080c41f027d0316029890480e3026c01a80c506323df48d594b103ee081c10280710c3a14443128269070e3e6435e831905da46ac1fe8f7d03be311c34484e300be0f5c1e1845d0aea04ac7de81b7187a040415d83451a5e10ac72641018b2604044f289e313c24b744f441b7836e181a2bacf990da216c42db856d093206a42ba8a7f0bae164c3ef87e11e9220043878a1113663d0c53d459386820d0c71e842b1a5115d64f289e313c215d44f441b7986a06dc1d38a808a23031418c91ab1efa081404d80710a8a0e1a15dc9e513c62784a7089e880e3031418c91ab1efa08141c386cf237603148d58119188e3df436781f70632026c03882050ef2138c3de86d10d120f5c02f83fd040e077c12f86270576148c5909397186a2782038c0c5063246ac7be820500e20e1e47a812480e31b3c8dd80c52356138404d853f02323df41028c4703ee1de4344820706321b3c2c980710a221c141c3863b0b91164e06291ab02320c642c9904f15b9164e06283192356026c08c85930b6517261ea87c30c4d01c603891aa8b2731fc56e4511a356311c7be81f70d120c64367914b0bfa1bea062c09b006a031400c8027016602f406081bb0a2204942c98545243e165c2d84593818a00d4429884b06be223a075c0590156189c209840501d5126e0cb8ba2818b0c248cc80c485f725d42af8a5e818b126c357849b013600d436781190bea138c06289030b9204ac2c990b323760bea2c9d21f0b25181e78b8d7b08523c422e4c09b093604642fa84e30242031448190ed0d9e17248dd86038b6e16c49b885208beb1b1454345c98232026c367921f06fa03142c9c2bb0a6f46ec31345238a6e25d2062c3e50189126e04d85270a7e1514291833d28c6077c10383d71656)) (q (ReplayFast.packedGroup 6 0x43c898948c820705d40338caf020607dc1029123021f0c5c367834b005e2342081c1bb02ea019c18b86cf2346048408c886b0695019e0ba831715ae019a035d57b0981019e0dd852702ea0c5c01a86cf00ce311c7be91ab03be07dc102806b0206099c0c885cb1086031a081c6fd0e9e19e450789b10b3e0b7c418406b8de6097c4724067837605d418b80350d9e09c40de835503ee081413385cb020601ac03341038d9e00d40ba81bb04e206f418b835503ee081413385cb0d82149c569850902ba0a4c32980eb0206043a149c0350525040e0818842837b1bf43a7852d141e26c42cf883116c219940de429383be2aa41f88a9307160c3a138c175062e1b3c1aa82710eda0a4c3a98066852705d462d8175037607dc10286f30a4e0c5c367866b0f321b0409d851f0b022b4a138c1bb18c2156c2ae8753144d07ce063803307a619143258687050d06ee0ba831715ae05d415f8caf062e00d41b681bb188e3df48d581df040a04648e280c7038e09c490d84070dfe20643b98909155a0a4c54441bb857e05d41aa81f7006a0db410281df195e0c5c7d0811903e6486c07580c70ca602cc05e80bf12562ab40dd830b0a7e3a1a0f9c1f3038e2ab20f9c4070dfe205c7a4881f0e4a20643f081f305922bb20f9c5d7055a47042dc83850d12030c4848a8903e62ac2164ca6d059229ba1d5c3d71f450e669b8810486db0d540ef8175057e32bc1b688a5243a0e16453855f12910db60ba8355040a0afc18b86cf0696046419c42ad8ba61f9440f82ad0dfd0d5689c817486971bcc06386c7069e08b43bc42bf82ea0c5c56b82be85af1bcc92f876d0e9101ae18b833703ee3e8408d81150ca639ac03580c30f810b265b0866519962d0a15fc175062e0cdc0ef8753057648744fd42bb90664e32156c6d50dae293a134c5bb0bd505d601a8269055a4f8c3a98174855b09a418c80531efa07dc623820523561bf436782ad02321f7431342ad806a1d4c4f64269806a1b3c11190c10e0a05d408f870b12860ce4a898160844f15b49a24223806a1e7c2af8a0506be2772001c6530dde19fc0018f790e6908264d3855f12b507ce2278f42838f194c7d441c59a823a3c217873e8383138c1bd908e837b12fc66541b787560afa0d4c0cd048105de7258d2f084a39320b0c0e7009202520afc535083e3c8a0a5c3851a3105260cb834a820b17fc0dd85b681d7173403540c581d603140de40f9949a0ffc53640eb9e1235d42158f0c818b10c42118d7681473a241d68eec80e30fbc59b406b818e05240428c6a80a71b3c8dd805280cf24944bf4065990a01660af809480a7016403283191efa0bb48d5807107fa00d49df820703be4f8c367805321820aec61b826900ce199c1d6873c80cf38bc1a28e7c80a701c403291ab1efa016418c803500ce4efc10393e30d9e0414860805304d201ac8e48dd10b6501ae1f9867b186e0e9c1d48d3f1d0a10947414065806a0164038806b066e077c103800b00ca028c4bf4065806a01c40358339023e019c0628337040e439490f805903ee52c42e583c100160814367811501d5014e032805326062412075c5cb0ca60fcc90f826904d6097c07583d50d7a3e6433d80632a3205840c340eb8056194c1e984430c6a18ec38082d70efe180a062c06b066e081c0bb40a39116225444294e110fd01ae03880590d8648644bf801f01d6041403880590d8648644bf801f063a0c6c35f8067006a45fc0a595050c46439414f841507820fcc03586350886028c07c8f59018a019207cc3f32a0a007c04d81610c1a061c03185b3133e06843b1887b186e330c632866501f1061e2d6940e829701c48bf831d020a050c02c86c3243225fc18d817717c612d40a5417780b2189a0bacaa515a9059e1e4818705aa09ba082c067243e0164367952b0c4d03ae19a81ff01cf0c7404a841502be321202cc10500e2016418c91ab1efa4f8c30e803504d2097c202854b02e9016603880e70672047c08294b1066e3ebc0db861d04be10142a58c3500b2212c4bf4059805601c4033803501ce0414a5883371f5e06dc134826b04be187419c811f080a152c0d481b5035e1b3c102811503ee2f6402c8389258614840b340e7820a01c401a86170c3a0164073897f003202cc060894300ca105c2a583f9015639ac25d40e7803e187430b831d06361b0c35f8035020a01c407381c7078618042fc94770a96559c961818502ee19548f7826b01721484075417786361b0c35f9567030a19541439487017201941aa40e78c3a185c36186bf00ce01c407385a1067a1a8c18e801f00561a0434184150efe05dc0be815f813e02dc0b040e7863a00d430e86170d861afc038811f038a1844132805925860fcc0af81c101ce120ca8c8fbd1bb507162fd80710c3a041418e8143023e1b3c860814b8a96101461a8ad4820b01c43678105188e0c647be91ab12fe081408a84ce820b01c40828339022a0cdc10281f71f5e1bd40339179006a052c042802b0102021c05980bd017e03043d683f9038a17e492841c5a43e016413581c50d821a8c88986530446057a0a5c6cf119504160828071029649444bf414b820a00d4033921f0c2e01c48bc86c30d8a1bd4015801f0826141c23e86a3067a4b0c90f805907e6057c2d395190295041630b86f500ce01c42fc85fb03e6) (ReplayFast.packedGroup 6 0x67c1ff8512837b122429e414ba272052a0ddc6fd001a00147808a10829700d40a5400d853200320b0c6f30ed5053608a83170d9e07ec02e87bd0c1e2b82096c98f06d22822006c14d062e0014367800d238a483c379871518aa4f1a006c75b029a00340fb812d000a18a202cc161012a011c02c412d8de60c5c00286cf173a08340fe86510b7e04b442b94788323046c39d418789a63eaa096c6512ad607ca006c00d029a04b40de83170d9e491487a82310a1e1812096c00d029a1bcc18b8005037a06ec0fb81cd117602fc0e181870322306c09641c3862e213c41c41bb837a00340a686f3062e486c26481d903761c52006c14d062e00340e18230837b053437994ea801b1b3c0a68317032207bc222800d024204640fb81fb037a2342101c085010202cc05f8806837b02f40de41ff90c215ac41a41ef832205343798317000a07dc172835111760324012400d832204840a686f3062e0014006873b03ed00360a6819102320c5c367800d088a2ff426f81ee801b064408c814d0de60c5c00286cf001a1b1c26581f70afa1df20fbd139029900360a6800d032107beab5877d04e9072600286cf21d10036002800c837b050411841bb800a1b3c3029460834b038c97385b683233e840a64187800a246a0c2c5c52acd05fea278167982a52020b0c1931909057e3438685019d05762b185611691053601a814c82a300141ce8a98829b0014a27814b82960da49fa414b800a23b209ac6e3043e532497a410f800a08f49779546802b131c00a40fb841a0cda020c041066e07ec46840e793ba0d745024053824219d2002c0530ebe0012044cc490ab630fa029c0050532014a035c06b08ba274a035c03f075a0712033c5451f3d01863738dc90e2d00fe5e6803d8e8a2efa002c753000a0c647be803d007e0224029403f807a00fc00291ab022a3df410381df0632311c4bf93e30d9e50bc16b8625027e09ac373914b1ede0bb41f9801715aa21ec15d89fb08ba470424c85a30fc21c4c40094ac807b00fc00293e3026900168cc8005180a00fc08f80e6800b00fc002921f22f204d2002c03f00ce057c01e800500a6465c18b94df1f4244e408d811503ee043c06380610c4a329a030c3f3096e0b0c2a483c10aea02240e44005807a0014030874300d60cda030d19702a10016002803d02be019c91080fa800b00f40af803f00ce090c19585cf0c46081ca6f8651082216fc145956b0a52153453c833d295612dc0dd804d18c63e440c894f7096a31cc14482031446018414e82f7029630cc62e8f3d02fe00147308d950eae0d140698ff8807b057c033803d00a60c5c89c8cc101131bb40ae403d807a0c5c172825f227100f601f86cf0e0a19540738115023619448dd815f29ee022419b86bf06360654149803d02f2253c7b78626807b00f48e3826e811300fc01a81df07e6005c3138f6f0dce2dbc12f826b032a253c0bc81870112071422e8c371336278c1d689e10b760532073c339067a0814073415f807e45fc08f9477128615ec0ff83392a2a058201fc185007e3df416991ab03ee08140b3815f00a5061601f91ab1efa07dc102831905a6059c1c086cf0dce226431c870482cf0c6462386cf02321de406386c727121b9c029410b87fe07ba01fc03f00a60b4c3768317069e097c085415f8dda0c5c0e1825f06a5042e01f913900a500fe0858ac3021600fc0338490821744c401f40fb87e6005c2948547096e057a07cca0701371564502403fa3320a1c07d8035062e0cd418d831d01f2049401f87430136306c13386cf0d861afc62f814300ce33047b78b6f002e152414987170b0a4acc22e873281f703e407d9221026903ee143810b0b4203e418e831702860c6c35f8293067a081c9a781351ede2dbc13583f3002e253c16482de81f30a1c18b831b0d7e00d436782d30c4a3dbc2a280f9066a0484382865501f601bc0b38f9681f702dc05d858e81f300d41698f6f0a8a06fc143831b062e1afc14985270c46005c31284b716de042c18e81430b4206f419e81df040a4d3c135836b05be0f5c07d83f7030a198c07c8693037e0694138897281f3200440187e10f6a175c07c843485bf1ac422e895e85a7019ca1e4287850e0c22164c5a70e2d0a1e19c812102321b3c1438f6f0dce13742a286c7018e02f4a0f428780ce148a09ac067198101ae09a806b050d00064578b6b00010afe2ae8a5e85272cfc12042878d761152138c1651ce1099ea558410837b0a1c06480cd0d0e06f2073d3d501cd06f630687128377110c342864480cf4664033417586d61332033c06729be019cab5841102ea0f9c3d58067082205d41f782070b8630620bac067040e3df40ba41918b7e1944ab586cf0f560cdc1e283c70d7e0b4a0bac067040e1044ab58b1d00ce081c208805318c63e440ba833b009a31cc14882870d0e46720bac067040e10446318f910b7e1b3c36286bf172e0e1a0aec25f069d040e2dc919281d720741c140c3818e030c019406b8ce6193c3bb91ef0172519c82840678eb605d418b8ad70dfa05d40dd852700ce040c0ae8fa10232048401a8caf062e486c07580c70ca602cca46806b020a15b424c8e2b115105760dd886b06aa08140fb81bb02ea019c29387791f421a2402f8b26821f02f490c814128a1040e0ba80670376040c1aa81f7040a)))) (q (q (q (ReplayFast.packedGroup 6 0x46ec9a582ef0b5506161b28a90821b1f8412e929502220f5c95591a4820b09d404d827506ca50a204cc2611005016e1da81b900e9003e00786cf2532016a049c317004e02f4956408f8dee307a007c05b001e1bf4985911080b7003c37e85cf0c6101560148019042d003e04c800f0c364c2c17c865b000a1bf42e7883d0b761b5402a84b1064e198c02d809305660434082902d0a4e09bc37f821d190d016e002883d0daa16ec37e8b1b03be3ea4434853907ba3d3c37f4055800a1bf432d957d0ace3ea4434400fa2fa173c37e86270466026402d8005163610242d5808f030a024c0e08a7d03ea21a429c907b103e1c9418483a100aa09cc007827b095e1dfa0fac6fd08121be429f844700be1e6c1a741c1a0b603dc2c54185800a1bf402d809908122c6c11981df03ea08041858a7d0da653a4434853f11d2088c7c5812302764d6a047c0050dfa10242e7957d030a022c2b3886910ba14fc1be84c9088e070432a83a321da5454148933109f615fc0474185800a1bf458d957d07b612842e781df03ea08042eb87e50fc2207c40086930cc6416c53e907b0ace149c434878f0caa1e5c8b34099a2fa001404c818504e906be019879b0276469a04cc1c70539016e0ff826b111a09ac02d81ff0b9e0abc17b86fd055e152c0028b1b04e21024135805b03fe173c31385ab01320b6417581af057a207c392839f001d06be07b8754813308cc37b80050132043467781af036a0a1a157c34900b509ae37e85cf06020bd4157826a8603016c0028275069206162b0886880b707fc180888d0602001437e957d00b6159c434405b873a001437e8b1b04e207fc2e786270b561bdc119834b14fa1b4c02d86630caa06121a5c0050dfa102407b934b045252bc0474301853a4c2c14e82f50dfa173c1578626853b1bf4002829d2af90bde17c850a855f08cc37b83b129ce512497f42ad8dee17143e8834f0d8a0dea0ffd17d03fd0a1e32a8e7307120612135d30b0c4d07fe00286fd163609c40ff861b046616ac143866104d629f415e881f102e1c947a486d30dee1bf492681850cc61c3434a83a70a0509ae330830083ff001437e8b1b04e2173c313826b107a196c17c85bb055a0abc193866303fe29f483d8f4b1032207c2b687e10fe24d5c9ac85eb0a9608741a68c551eee52fc274834b04dd0abe00282ae855b001441e85bb0dfa2c6c138808b03be0ab215ed34726250abe5598365152d0a169b783bc845b0c84116834e849b194c9ce81570ca60f942208462812f025c987400f9cd6001468d800f087e09cc0d7824c84e702648e1828502f109363bf82f704f60aba003c389000d024632984670c8a44ac04882bc82bf00d40af422380be1ea20afc2232336550c0af93c527b907669ae81ee835b50d44ee415f838e088c8cd81ef26ba088c1da81ef271623f413981ad0366057c0ec907b103e1c9412683b2877b41ec40f87250fe220643f086d30b7647047d193b1265a19942f585e908de4014238424d8ca606b416c874d0d2a1c6c126415f8ca61c6c8a6815f07c10eb65c18b84871711940b984e885c70ef417187810f490a1607f8cd6849b10fc1264157850a055a0afc65302be557a1c3c56916c9088e1118abb06b62572139c6fd04e504ce329830309621aac09983b6864f12c43164285850a0c9a1a5c3d7169904ce0d881328297012c87081228117052c04586fd069655f21c2c27116350db607b815f24890dae423896082070df4081921a86ab24e41b4887286970d2c0a5d13902950d2e04586fd0ad64932180c6f30cfe08cc0c2424d8cc619120ffc6f301ee19cc6e081fe840b17143dd41ff8cfa0934389408b811602862f7818e81170c0489c80a122fa0c0404585530d1603dc18d81ff019d022e045820512ed022e0e18a7f06964b84045830122722a241aa81e920f620643f091c105da1bdc119907b10321f8494a825d07ae04445f584e886ab149c0e186fd05ae1af4362955d069d0d2e18091391519068e2dd93ac81170c040d1808a861f262c0d2c55d1309022e1809139011602865468367130a15ac4ac408b86024c2c89c81c30c360c3c0d280a114fe2a340458b2720f60bb440c85bb0fc2174c0f4899f0a322682045ca25136625dc51b8a7714aa0ffc0f483db0116375ca1b8dd8834b0c0489c930b061e0c0c0e186fd024e0fcc2a58405034a48cc7118a2f147e0f6450e41a583861bf41f9854b080a0bfc22481a515ea37ca187c3012272070c18792e0868f2bd4207431b8d0e4912187c53f0f1d0c2e33f905a86030c0401a81ee86030c041ad87328603001454642ff9516159c9b142efa8ae4c944e442ed90c625c2172c0ed09750b7e18082f1235e033a16bc4e506f60d1c27142bb8b9e0aea09ac5bb02690b4e0028b7a8593001454d405f8996017a126c65b05dd08c608b824c81c7072486d40238046459a050d2e701c608c405042bb87be0f6c3e4429d8ac609d2145cb7f0b6d0a1e37e924d0ad655f213ad545138909c629988cf06ca27020c7c49f031d09ae36b86d510462d42133c6c105fe13a20cbc197069908c62d985b70a7e4dc2103c321047508162b58a3683ef23a422384c90a7e03d4421812283e72da42b08b6483df238c1b08367136904ce0dc81328297052c399835b1519076637e92d0838719448c1419f8316) (ReplayFast.packedGroup 6 0xac0138019000a173c30e8f9f083204746e7854502460fe470180b3003201bc05f8027010a39ac05480dd10b504760198027023a0ad412d411d8066189430e8085010e030405f868d0c92194c49541058646525a06ec7cd0e59029605d843f037a0772048d19b0611022ea2693e68067041435c8105000600cc04580912a0a53c405240c78ca602ec21f84af0a79029690f86250c3a00148cd80dd127e231c46482ff089216ec36d866503d253bc0858ac48123330452286530eb21ff438d82f10e9a1e7421f80911f7d022e00280110d92187431295052182022a019c1050066019c00181c7040900ce0018105040208cc01980658bde53c40c740338b9e047405287fd073601bc38186ed045a1de40029505043253c47cf88e504de0194a43874d09d206dc08b80c70066110c118406583b65454032411d8e06047412e84e9014a04ca12ec6b5290a096e052834c81874e54061423384021b342e7853684474bfc1a8420184021b34860861d040b466c291420184661bdc1a786c50c3a088c12d86cd040208148c88aea8403171420984410401096e30e93a6844708cc37b834f06421534156805f274d085e0f4810a84030f941ea41f78e06068ea0e942082c3292c2ac8a4882671bb45f5410584b6068c0828703243e173c00b861d0c4a1b2400283ad110e24646028f4d114607a434891c10fc220047a184a52841041612d85cf0346005c30e8f6f0a4e00140b0827107ba3e8c2ad87df0b7629244e184c30dc204cc082416184b6068c30e800503ee08043eb8a41137e1f5c51c8a3b098a1b840b0950513e2085c4d1420184b6068c7b785490c3a00141358201138a295c52584c50dc215745168161069227dc4d482178626085a100c5cf002e12942ac93bd13860d244d381e923821f8c50288031e8507de12d86251486096c31281a30fae29720d1c25b0c4a068c90f861d0e061a44100888719e207dc1ee874083ef3e8c2b0808d140d068e12d8625000a07dc30e81a2820b04147d141a38d9209c4139825d04f6088c4dc81a3137509ee5018a17011a0f747d142238cca1b6c2dd84c304f627f41ee8223021509ee0d1808d23825414402425d944a28442b390c104b909ce2b390c1146509c62ad8a5a83ef096c376862503ee3e6430e8545142a290451c8a431402068c52341f784b61874312826b0ed229749f681f705a23e541ff84a5149509ae53282618ab2296a12eca331452068c51b425b8006503400180050d9a297c2ae90c12af9093602f87a907da0474275422f8006509c534408d8fbe1f847a488010119088e1968fc4843b16ec7e24105820a1f9a10bc1e9201908260f494e4811720944408c31011653920d1c1a3030b1fc43f7882f100602320aec57305a104ce19787f8820b1f2c26c408d8cca0232081d00f1f4502365a291f8811727ac0f4815d152a2d4a007ceaf1d6210a45e84003801e000c08185cf003200a410a91390116023400141038116000c002808d8dfa10246e791228117146c001c003006a022c046830881ef256c2b489a2811b000c8cd808c8117000c046808b233603da045c003011a022c8cd8105163e157c52485331431022e2e7808b0d9a1bf48dd863081ef2f6c1b3895c81e707a4a04408b811a1b34001821720f620643f080f3063e1c1492f810323365214329825b011503ce10b8003011a003c079919b041103ce83d88190fc203dc8cd895d03d206148e086bd0d821b141a7822f1ea208cc176813301e5085e001808d042e03de34580f70aa60c6c0674217811a000c8cd8acc811b000c01a80030d7202345d5808d075a023400788a3199a41ec40c87e104ba4a5426b82019476156451e408d80061ae4046954903eb1564080c56512d5023604685270202295c2ae8a2d00be14c426491a506f6045c28641018a762dca046c08d020204364e18559138904061b38788811b003c04681f503ee0434080934b0422093424c81ff0ab241ec40b87a116ee2e9c5d484f9077907fe5cf8cb9174104060fa81f7021a000c366820109da13248c881ff0ab204049ae8ba88203003c1de8101174d07fe264919109da000c36681ff26ba2e820ffc00f077a07fa100c1f503ee043483d88170f421b4c00186cd001e4fb47a5935d04022ea45c9866507262e9c8c88100840341ec40b87a11e921b4c366800f0ab22e445d08393050a46440ffcb9f02030404102410da0f6205c3d088190fc21b4c37e81e9021a06148e093ed0d7a1b141a782330726293a0fbca610ab229aa0fad3bd2765000e0fb800303ea0014281836a83ef000c0fa800506d22eb41b541f580060014657941306d207064c3855b131504ee2b2898c820b1be422388e902460c8c09d8353046607da001c1050dfa000c281924c820b0d9437e80030e5e4932001c10510d2000ca1141058382000c08286fd0a7e111c4748117140a07d42ae957c83eb017c28641c180060704a11886883831bf41c280031372003c4ce81c11406206440541c18fc21bf488881e9030a470435e86c5206220f20c2c7e104ba4e4494a4003800621a41b2937680070d94082800311d2045c223853f0a1a017c54840038dfa0e141b289c10dae1b3408286fd0dfe206440b87e11e9206140e08a7d02c2003c001865306da20f425983ab1f4907061b289c313821bf488886d9136e)) (q (ReplayFast.packedGroup 6 0x24015937d01150026007802500560c5c7d08005227204540db86bb0de6022c328805501d6001489c865100aa07f40608fa1022a00240648bd2804b003c0128005006a02bc1aa80af004a02fc2ca40af801e02bc05f80050cae18ba012c00f015e02cc05e81fd0cba0c5c002914d004903061069138817f02bc00786ed062e00147d0802503fa44e205ed139001d02ce7d0800e815f003c015808b800a000c0198065825a29c2019c317000a1bb40578fa1023206dc89c402b806a003e01980b30056003c001808b0cbe000c8c1808a805700ac30a800300ce0192059c00f288a00cc00780030116029e36492990c55000600088ad0842026e0b28e7102ca37347054093a8c23e5a048c5c1035d010602083748117115c53840818df20412019c033288a003a019c003006612b4a82800e806745f4007402b838600aa007c033001e1bf4045957d0aba0202045c033001e000c8ca84a8801f003c8cd8b25001e466c0e383088067070c0194087a336166a041c53f06fa13244098eca806700cc0018065947e156c52c40338006003c0338a70801f003c3b44011942e28849b78a1e801f003c00880332aaa2712019c011001e019413a401180664df40084065a6ba004652e8011001e0d9c4e28011001e0d9ca14400f801e0194534401180222634008942100224ecc008808301165524264865d07d634748c88b8d04ce045c0614083810e004413a86b90022021c0488617001e024c29480830dfe205c3d093ed147a05849468a6481271a3c048800f0a9a09fc02b84b717810246008808b8006298a043c011001e29a2041c6d70daa336a008c6f1002215640328081940a0d944e14065801e509a008c6b90066129400786170ab20044993853b174a1a3c0ff40118c2e003c00894110a76129465c82608023156467e85590c2e019467b84a50cca1a4c40087830ac6156400893a1193a34741f582670cba04442f1939503be0adc61440658ab212942298109276e33da02bc05f0a2a07e4aa040338ab2000c52c400f801e00cc0d98559037901560e688568067188c015c003282e298a007c00f0c2a000c5508f9f001e187430c854100ca00ca007c00f0c3e3e7c001802b07721a940c78541154100ae007802b0006187c550402b9f3e150431283b305e6029a007c00f00561b248638c04801f00cc00781328083091c3a84033801e0472015c62b001f3e7c00785410c46000c550400f8766098c04583b48007000c015888f00aa1bdc019802b001e000c2e78041195e44e47d08191029a3302020c0550dee00cc18b8be10066015c18b80551f421b3c222804080af00cc18b800f0b9e246c02a8033062e003c2e78fa1227240f409090a280ab00cc015800f0b9e1b3c8dd862880a704640294033801e00ac88880030066466c17d4033845e00ae01980bd004e1bb4015831700aa487c956405580aa009c00c8fa1024a00d470240558e061bb4049402b8066003c00c80bf017a00ac01386ed0b9e0244040921f02823e642a283f910ce020c0cb83dd00aa186402b405580aa02cc00c8fd5017e080c186809b116a03ca041c0810dda3e640198dcf0a8a0c22040c0330032020c04885cf001e01540598fd5017e00a406086190476021435480870b9e006401583f90102119449240c18066021c2e78083003200ac1fc80810166030425e8465004e04a49c58e03089a2182041c0910b9e003c0198055016600647ea80bf0052020c30c823b010a1a947d44083806603047cf80b30b9e021c0408083097a448c0bc817b03b613741c5892a812300cc007883a80671bb40198f990a8a1b2400785cf01220774184409180661bb47cc8545001e072c2ad80910379072e01986ed1f32074c2a281cb23364b7a0e9c00f00661bb47cc854518d21b242e7919b03a607768bb819083a706f42ad8986815f0c5c0578fa1004a07ec89c41cb937e0d8c50041bd9316270c1b18a048067541401940af862e0644057833b029e06de1a788bb06a203240a04191862e0642019c033036e5084657896d0ad6071c51641b78066003c0db86ed1f32152418b86ed0d92173c0de91391f42208408d805d2146074ca368352837b173c48d4191a27206447d041b7806632bc0fa409b933a0d8c4cc4033801e00cc0d981b701360d8ca1441b78066003c37881b3931a281c1b189c4832f1f144fe40af839600961a8834f015e00920c7cfa90a9104ce3818065876a1ff40d9806480af1bb43648057069904761d983b50dda2fb47c3907d1bd221b41a8834d0c32081a079cea304ae352a019d48f0065029e37680a70476022e0cb808a814f00b41908222810b03cc08e40658766022c5949074806707dc03287fd011601947cf80330d92171404287fd014e003c1d98b2908ee41d40d98dda823b2f543908d4681e7094412382551aa902a6079897903ce2662050c0f507c50216016801b005e51743e88548806737f4007c0030066223c01980a10c3a001431280290056009c00c92530dda3e642a285cf003200ac1fc8027016602fc0378085005239ac054885b2a0a21044228347043207a400740a18c3a00cc08e8e05000a00cc01380190246189406080b3005600a42e7925300de12f4050801702660fe470180dc826700cc0e3892a8143030405f8087010a1a3432486530141047631280330182) (ReplayFast.packedGroup 6 0x5040d383ff28a9057e05e803501a5054e1ae815282b3079457c8af103d22c22054c0a902c9054e00189e682633dc47fe8130829b53dc9f98152826b0d7401a8a068253000c0af4119894a4eda077c0b3000a2702076c0030251034e00181ef139a100c4f340bd82c2046204bc14d13c902562598fa48073196401c90e5023100e600189b50072186430f89c9138e0ecc16c82f305fa0c0c11f89990152084c4bd92f5026a087c3f487650d5209645e789ba807300e44e6406da6ee26fa01cc00303b2046201bc031003e086200dc0ed02fe006c08a809512fa056461a401b82fe025c00d80ed017a00dc6bd806d031d00de0bf8097003603b405e8ec9006e3bc40778e87130100de076817f006e43140c7403782ce03b404b801b017a0cac0bf8ec91d1600e46f684d10e561e3401b8c3506e100de04b80bd1bda457490980d3006e46c41449041220d00e680593a51d560a240f6803881df035c15c90c522a2393c8588e7481db03bc0764191860e4394152829e82d31a948724159a362050a077c0ef02fe01b40b440ef82fe03bc61d8ff51d0d03be81b80ed803605fc04b800b1d92093c6bd40d3812e190c5db9212803746047be91ab25d203fc0698159053602dc183801b02b5034e8d58f7d009605fcaab809701da3bc47628341058a03bc5818b0f1d0e0e3c7fa90c5263235bc724876101b2034c782845f1bd503be0768ef102fe3b141a091ab18763fd474389d281db46ac1bb832b02fe025c0778193032e064461d824b01d201b40768e81186a3b648b58bcb11e623c43ca84390f1611d42398f4b06dd065e0bf819306323b2485683fd1c9d064e8d583a71d0e3b24862824b031f30d44be40efa356063c125819101de3a1a0c8c31902fe2c0c1fe8c34831f46ac7be804b25d205fc76483a7012a063c0bf8c3516063f5461d418f833646c4883417f812a05fc14f817f012a06440c7950303263b7c0cb8f990dd208e413e823c8327063c04b80bd0326540c192419795de2bc41ab8af283270254182823c82ff05fc04a418f812a06440c7825704aa05fc7544191860a4bca0c7c18f060a08f411f801d2a01063e6b782511aa205fe18292ee812f3dbc04b4129a7a604a20b2c9ab138e078c4c741418ede2852059c00313b626240a0835d006a280a043c607010e02ca0b0c0050129030e06186ca829b272c1ab8a0c828326241ac89c08273138466b4133803a54ba043c43308563c3a008c0110282000c39b8a22802304cc01a89bb0022285c90f870305cd0046008861d002b000c4ea835913050046510813302ca0c441ac8011002a287c4c18a1b0c46151400b8a1d142a28942dd84c302c100560b28a1f06b20e9400a87d90c46260a00ac359002a260c3118a1c802b16ec3728359062215cc9b78665029a05740b08f95105a1f7c3ff84c30946129c3f78fa323821a5413481e903d608841714011810e3dbc510816506b20c442768855143e289442c89830cca0044311882b105e28743f087250b7605747d191c10272058420081e103d6130c00a40879f321af47b78a2102ca0d640438a1f144a260c31184e3143a0f5c0bdc14d0fbe3e8a043ca150266021c63e919b104d021e510816506220d647b784c3144a05842dd80870c46156c59140878266021c63d4165800627520a0c133006a26ea099c133028227f20a6c6650dbe3d243f5814d23f1058633286df0fe6422c416834123f105361a082688283000c40d41338006001409981d7160904ce002813306ba260a099c003000a075c58a412f823e2b02096cc5d1d6a10cc2138d4c825326d4129897a824303a4ab9411d80062d8a04bc00d15fd0256001817e808f08e47cb401b803604743278fa91809006e327937d022e013c023809708d2011c025801b1122064c04a82830f5d04769be8117008e012c9f8948f0eb604660018cde822f073c10c800525ad040e08193248213011c82f8214820b17e48fa40f389a60742075c0eb01e62672064c19918e1030606480c081e70b8416d89ae81df02d497440eb85ba0b6c50640c389e213d2060c0b7061902fe1528306817b2c0458940b39aee109c6bc40af819a41b2056d1c9083a37442da40918582032404840a1800a2a7a04dd47d0a2e1c5a048c0ef0619023e521852b14a1022ea7a8f968113343c04d84291159020620e841b01761dea032c0a1083501565128a7707fe2952029c2e91f2d00ae8e491f50e25003e244868c8013164498e8665034d000e004956b0012000c43f400980aa0024007802b0b7a09e489c402b8006003c002802b00aa002418b80b300a6019490f8aa080ab003c02a8009227204bc0fe809104f1015602a80090df2003c0028003016600d40328f9901121c7400486f9001e0c5c1a985010102001436780bd10420eea044c00f00aa02cc38e800f000a506405e4055801e0096002862a8013002402a8613001e0c5c00480b3207a18042fd802500aa08dc30a85bd00561bdc3678bfd2896242c045808f02c61014002902301820c1c18b8351297e56cc74389fd018a02240dd9489015a00ec5eb913f084a3a52045c5e122710096007800900aa0c5c059903d046e1854367854b195e009202ac009001e015437b80050322000c015950500c9015600780090166023c004800f062e40f411b86cf004b11143444009801e))) (q (q (ReplayFast.packedGroup 6 0x11a012c025026a44e40068615062e1b9c00281fd01260d3a09ac00d026a00969e18013004900ce7b7800c80270b4c0a781510346053c3a3800d0c3e05441f98013093218647b78161006a0014367921f233e00cc5b786990d4a022c0a693550b5201aa0a7c00d0c3e186400281c50356066404581c903ba1f5c0e9814e83bb0034373861f038a3dbc00286cf0392068c26d871d025e02140edc04f01c506ae00686e70c3e071430c8f6f000a15040d541d9810a06f20e2c0130932003430c8f6f02c21b9c01a8005038a000c04581c90d4201ac4a781d780063dbc35081bf00d507160e2800d0c323dbc3738035000a00ac23c84ff0a82102c0978a0106ba27620e2c00d1ede18640e291cb18e1071626a800d0c3e18643738005038a06ae0d581c903a6022c0cd41d3801a187c002871d14a506ae3678317035647ac8d141c5800a003430c801309320584001808b09aa1b9c0e2921f16da11744904041800a01040b341c5800a003430c801309320584001808b006a06fc0e28c410faa072634f8f9683832b8c15d83d917c905de1a28e44827704ec6b4824f1d7d04ee125874a81f303641a28d2d084a391a06ccbc51aa9004e00986cf21e1004e0068f6f0c3203648e5816101f2000c124800501160b4c22e813b0a82187c01a801282770b4c00681611ede03e430c80d92396000c12480050116187c01a845d02761f5c009c9d913c2274c1ee8012827715240a881bf2ada071207cc177006a03e40018177000a04ec0e0835d273504ee0068f6f000a495430c80030116187c373815109b61c7409d80e1009e07220bbc00d0c3e1f5c4f94013801a3dbc30c81610dce0014001808b01b2472c0098f1b09da0ffc5b68e2d13c50366638800c802700347b7861923961a3c00287071e36000c0458ed100263c9c34f8f0b074e3be2009c47f058e179c33687f5200e4064206801304560d74112403f89ca068a01ed21f007a2de47cc86e91ba2457c393403da43e0014380803d01b200fc7518ea7084a3a9481a814f810a04ba01fc005029e00fc001817703a33b0c127816682ef1804977414fa43e169c0018035000a0cac077812f049e0744410814f1eaa050c5e282c9008e002c0bb8eed09ee3bca0e8c00503fa185411e8dd117890366380803d243e00146b68d490b4e35c439c80031042053c7aa814328ca02ca01ed21f000a00f4082800301b235246b981d10c2a18042f98821029e355421d90fb028608a46b88d2d1ace0d1438489e883a3000c01a86cf0056063418c800b1acd03660018005085e036475181d108364bbc4108ebf232a093c18741d1820a3bfc7bc8ef708f601fc00180050bca18543008821029e3afc87d8143058e093c77e8e4522de564a0e7c2a3229d07362a081a282331b6c08c41cb839a53c40e541cd839a27ba0e5c9f90006072c4e841cd8aba27d20e5c35b06c2071e01c81bd800a059a09ac9df0c46059c0de8135007106f64ef81bb86b2188c0b341b7aa0a06ce0d981b7243e26920dbc1b72882268a0dbc5450c3a3e7c4d6899b062206dc3ef8fa307ae46da0dbc6e10b764de44d341b382ce000c1ac899a82cb05943e38a20834b001401c419b810a059e0548997038206cc3eb8788815307040d986c9025e06944c7800312fa45dc0548167132646fc4c883050a8a26342b194f11309059e10881c0825f07040b3830f107604ba0b3cc69027700d40b38003132a256409d81a50aca26342a2871e827725f401a8981130625643818619131226441ff81b7132e066c09d41b78dce1f5c0458b6d005606fc6208e31068a39fa0d9c0bd132906964c59195034906be01a803883371c1c4ac84ed074a15ac63489850a8a12c42d78315025642ca0ccc6190065065e00181d68327000c9e641678006059a0c7c00327a505fe00183be82d7013c62141658d1e00420b0c61f002d036e50e80db0486005206dc0db000600443108b0481b7036c4c1410d89aa068a06dc01106ae4d744fe40af815e546a041c4e3034501b67d187e110021f7c7a4866523f201a4992929f072a1a5201cc0db0071017e37e80d28073015c069800780da1c0c01c89cb0106001c65889c4800f00e44e5805f010612640368545075e17fc2db89bb094226f485989cf138e00e44e5805712f615b41bc89c9108a02ec003405f810612640368039139618544dd84a5094227144de8545075e16dc1f5851500be30bc85d80aa8107273c4e086dd00da00e44e5810d138e020c30a92a7276e2722086c05712f600e44e589cf021a2724a2b8378821b0434374816480af058402b861d1391015e0b0806d0e06273c36d89bb0072272c02b89c5094a4a9c9db405782c226ec03680391396273c2a28057138e18744e4816b0d7a1bac27189c107ae17420b5c16102cb2384036405780da05842a289bb0072272c4e788450106015c25089bc82c302f44e6403980724dd401c89bd1376273c2b189c526fa271c0b080bd1392273436d85bb0a321c0c3ef89c10fd60ffc03386250bda26d410f897a82c302f430c89cc8107020c0b08615139105864e086dd28ae4eda041c8450dd613241be844707d2176430a816b139226dc15586db276e0e442b680831369036e05e89cd01b6043205ec6fd0179036e3eb806c817b04a405e40d581aa350c06d8d6a81ab035c06a8e848283) (ReplayFast.packedGroup 6 0x138c8cd919510e9017635e8bff2336138c45e405b80260ffc332800f0d1e3e643688f9f0d92173c10b82d11ed215e48be8b3c809b003c347801323623e7c364804d1ed22fcc8be8209167501368d88623016500fe2cc8082801f3e6435e808306563e7c1828f9900260d6401f800f00121af48d8919b09c60132028c3450d5a13f2026c68f00220cac0938167220206ec0408265009a0ffc52691bf03d206da026ce1b068a380201fc00f00123e6435e83051ede46c427181a32336049c0409443005f0154713400f8d1e004400980091f321af41828f6f23623e7c007803f0cca013420d8dd1083a00f4017801f019619a40a383450b8e495c2739442809b0044028805b009a0d04062405b874a3d0402e825f04c6016c02a8d4d1ad635846918767297e035202dc26304be016c8af842b084a035c77387671d650176a68862a80b7097c131915f01ae016c2188ee30ece3aba02dceeb0ece3ada028c01100aa017402d80511cbd017600880511a65016e218842b1caa01461a180c4809b304c058843108563b3a007c01100123e6435e83051ede46c47cf8105051a02ac0078489059e0b5425e83b1018a466c27183430682049c1948dfe807f00fc0268f351e5610946cd404d809a3c842158d88809b108c2188d90807f106c6e8841d007a00bc0658669028e0d1472d8e67085a399201ec41b083a00c40d440139f321af40098083035e0c147cf803d007e1894028803f0c3e18941eb81af00120c147cf804d035e3e7c182835913c501465a0835915ed0136585804d166900fe182803f0562004c7d481a2807f00f41eb8013035e00247cc86d1060a3dbc8d88f9f0486188c02d803f0ab233ca01fc03f252a15645ac403f91061f7c3f387e11e921edc400803f03d207ac5ae8b5516822d7c5a3852f205e12042528437072e1a5c0288434807f1fa43c387e70fb61f7c7a4888306660adc188801111f62fd46078c0d094a40bc2b98577280e10e401f405b980233fc5ad804d862207a4a84403da2fa00f201fc52f043500f6a228305014d004e0d7832b1f321af48cd8013007a0d24a2282d6807b00f47cc86bd00260dcc271804d233606bc19583052362048c01694f3007e188ca1b82d7076a04c402d8a6d036607a4096801080b7004c7cc86bd007e466c0d7832b0c460b5ca5e84e2807f3e6435e801309c600f418286c905621c1201ecf990d7a004c8cd81af0656187c9bf82d68067189402d4013a3360c1401983052336004a019c5690ab62b92009cad90abe32f2004c03300123e6435f811106720c1401e81a68013004c7cc86bf02220ce48d8805d001200fc3128033165e0d645c0403fa362002402e80131f321afc08883390d7a0c147b784e5007d018603b8121077100fe5c08cb7007e188c1ac8b2e807f32d43158cb322fa08245a74009822200247cc86bf008d00260888f990d7a00fc19880610c4a00440888f990d7a13948cd862300ba1afc19c86d1060a3dbc4b38009021648c2030c05d00263e6435f811106721af4272803906b2261a02ec05d00c2130c086919b09aa004c7cc86bf02220ce436883051ede46c4188811306b2059c312862312de00240a085bb21190186086919b23620174089896880bb3e6435f8111008f0ce401c404186b2264a012d2f30765004e7cf8041004a558402080331f3e004a020c033007b466c0d1403382220fea012cf9902221af42728f9f1f321afc088833916ca15a4012401380262a72012cf990d7e0ce47cf8a8f233607ca009cf990d7e044419c8f9f070e3e7c08989d8801b000c00680250fae1b9c367803d0082012c19a8061002622641c085db16ce045a009c061188e024c01e8041066a012c00686e70d9e009490f87d701e600148118035008e2db4009870721ca045402e85df03aa1ef44108017246e059c09d81c1006630dc1708b3280c300f4020800d0dce1b3c012921f0fae03cc7b78005129e018487281150bbe0654084817880c3024c01e8041009600940068005204600d4023921f0dce2db43eb8f6f00261b3c60d8899024a176c854862b002e01842f8806b0b4e4d52049c041006a004c00286cf017e1c12020c025001a001401e9023006a011c90f87d70026024c91b809b015e3e5c0829445002e0fcc020409b800a00f481180470335024e01a8005007a408c0238013060e076201ec33d001a009401a87d7002600140ef8f8d025e0594049830701d605ac01e4093801a009401a87d7246e30dc002812f06ba2b52030c5f921f64d52019c0d901f205da015c2cf1f2d00960028167004a00340158615002e00140098003006a024c252804705a600cc304830717920382019c003006a0014009809303460094006802b0c2a005c2528003006a011c169801300661ca40759237096d00ce00680330a8200940158615002e1294001804705a6004c373800501360182023c0470019024e4c9808b93ca0d74506402b80260014015862a80e301c4125824f1a5901c669482571c7101860e88d6c80570b340018035001a0014045803300261b3c01582d3037a415c0028085060e236493a833d00e22cb2015c00d006a0014001808b0066004c37380fb060e024c2a4802b00c20cec2e1902309c212dc04281d71305018600686e70d9e07f410785db0d8e01843bc4093801a07340194047800a)) (q (ReplayFast.packedGroup 6 0x90c008807528fa12943948eee808f355c12b8ebc807f03f40838007008d00ce3ad805e8037001c0d740018036000401a81968037000408e800786ce019a000c05b0b3201e4383800100fe01dc00340018486057c000801b1efa46ac02590e50bbe00cc8c0400180b6487c1218003219601d4964912124aa01cc8119029256e541c05b801f014200fc000895e8037017402d8069006a01e438380030656016c90f80ef04863e6435e86e90036138c54294370016274c4f180c3010e0ffc078807b25e6028a00dc05b1f321afc1958035243e03bc1218003003601f203dcd77049e3b1a03cc00300f2017a00dc52b00360ce202fc24300be01ea03cc00d13d1016e02d855900f101fe121815e80fb000c4ec407b80ce00e203cc00313bd019e033807706b2000c2b194f113ad01de121818f06b2000c02d89df00120d64034c0030a8a2af2033c00306b2279a030c5710af22fc202dc05d06b206bc02d405d8006277202dc00301cd01660ce8c7080ab1514004405180064ffa027c00d00710106001836706b62c1a01fc33b129a4552019c2a1022d009e00680d3001a03b43738003001a059c01c8359109609da00cc2bf146a194c7d4940c802b11840bc817d01fe04e2009c0031092004c1af80031092000c00a8027006a0062013c013004b0d6c0d24019802600641b0835b1165006645b801300060d9c46e40158026000c00a88f311be0d8400288b8802b004c001835b11e5004e00a80190026157c4874015804e0054012800311a9009600a8027004a234c002835d11610096013801500060d5c46a4015804a00540028013003215940c98038804b004c012856910ca00cc03388488067009400a8079002601f401991890ad2219430e88830a8a1dc47a4929f1ede224a019c6251111005600a80130abe231200ac0030026157c1ae88f88027006400a88a10066005400c88a106ae004a019c89b000a225c001835d1139009e32a90e5004b009c00ac025002a00640128913006623bc0028153119900ce00c802506ae244a012c02529e24bf4496855d12810096a82801921ca194c019802523560cf419c831d00b100ce012811f21ca0014a78803302e2013c020803f0d4a0c1a027c0051182159c461404190a20b6c41f403f80fe01e403e8de70c76377a019d0e500f601e403e80331b8618ec33b4033a9e2009408d800d013a46d404f80330b6602dc05d85430b2d00ce04e8810804b00fc90f86c9004a00cca628041218201e403e89311246235c48b83dd052d01062b3855d126d00ce87286c9006619440208911127a013c2ae8944809f01ec03f807900fa239c4aa91890ee225143e991870aae15b4638895680831b2403d807f00f201f449990c10ee21f4c020890d124e24a41ab855711ee18dc49a40418aba243c1ab806711f100ce86088d70aba236a012c07900fa214441f884d06fe1e443ba8933231221f49be8888803300640198024807f0a5487240338012151443290e50ace194c42f4025804a009e455855f129500968cd801990ee1564437401580062402009c0031139003e00c8504801300d401c80131f321af4271800f002a28848d8808f001e00540128a210c46004c1958009004e466c0938032804f003c00a80250c46004c7b791b1004d00ce5998e22804f288406f858d16663ca2012cf9f002a003c4c9835913c900560098f990d7a46c401f801509c60b0a00ac03f004a009c0f3861f0c4a004c19580091f321af48cd84e3184600cc09382131c2a347c2188014807f009401381e70c3e1894009832b00123e6435e80832336138c611812704263862012c62502ce187c7cf835913c1004e012861f00263e7c31289e106b2263a012c0250026003c01f862314dd00fe0078040804b003c7cf89e48027003c0098f9f13ca308c8d88305286e3e7c31280610026173c19586c9042605640128169010a260c878812c80270d6400980278c4a059a009c311002616ec1eb8009004e1e142ea4027801e0d644c981e922fa26ba007c013001e0f5c013804f02f646c401f8623149a014401f8623004e15e452c4051807e01448d88623149901460098027264a20b43f787cf009e19943478f990da2004406883ff00a24a82027c027001e0f5c009804f00aa040c113806880ab3e7c4f091b10012004c0078305286e013c06d80270c4617742f092551f52466c195812701660ffc6918e1704aa02a2027c04f0b9e009c0098f9f00b60152027c027001e0f5c00991b11f3e013a02dc0db2756277a02ad1b100263e7c50b8bf1023215c45f7404f8cca013c6dd8fa2809f036c5f993ab17fd00fe01f81f1001d00fe347871e804f3dbc0138a6b23623dbc182868f001e50dc01380110026129452a83ff0a5e3cbca3e948b27da3cca017c45b096d009e01391b1060a003ca1b803f00123dbc7cf802f29ee0154026ce5f06863c42013d19b001e0cac7cc86bd1ede46c401385e1009e510c1b982d70246060401694f2804f3e6435d86bd0d1e1b24195800f03e23da48cd91b1060a3dbc7cf944306e60dec16b8181076a466c1958123004e00b47fe804d1e82090416a91dc809b06c48cd826f018e1d3201fcf6f1f3e27a2007cf990d7a3dbc7cf800f009a00fc603919b09c62a9a026c68f0022004c0078f991f3e01349d5805b00ba3e6435e8f9f0106) (q (ReplayFast.packedGroup 6 0x2c0018011029600dc13740178066009c03c8035000203d420d8055076a00443128b0d00760062003c007011e005c73c4045811e011472e40699c5a24746f84045808a3b52010c4651a2e00846b18d4f051e268201dc58d0075013e04e89528077027401d40018022000401ed2b90765000601980090e02188c03c803500aa009c01c80010d66072c189803d0e26198c00c803f8ab229945258089098a298c2dd803e807b00cc0048701054e0002003cd631aba34d40408d3c8003006401980090e02189403c800700aa009c2c6809d00021b1403a8073007900ee01d8d871b2e024c6c7403b8076013c0258f1e807b12dc0ba8d9700773c940478f30800300cc02a8027013a1634001814d0c4a090c03c800702c60e942748073096e05d46cb8e631e4a023c01d8f310306041401e841d1d2e3cec76d846d02de05cc1638e7b1bf6062400040078066001c87240159a660d0c6bb40078066523c01985dd00f2009ca1b80090e0213849ea83d7006a015415882430736000c95d8a830f4600e403483b305ea098c00a85890142028c0038a6314de29b45268a7300e24ea2003c1e9135e26b400389b28147266c0f489e0814316744f489e113ca53944f1401582fa00542284069806600242ee870109b645f4034409d813a514c535409d8af2027204fca4f180215cc607408b813e022c6bb805d1e21022e045808f1af5027e7868d7500be3c2204ec5711495026e5018a07141a057450440979f3200ca04acf311e72017c6cb4005800a068a041c5590031009e3818032802f3a4c7878ed51dd20ea4041400d8b620a2c2cb40058066466c002803900aa188c0018625001a187400b80270b36025402385d70fd224843c3934c812b000c5218a41148e46fc4ec4027a336001401c80550c4645f42cd81e901ed005e04a919b002200140138625076a004400280952336009c00485ad037242dc30e8623002d025602a8032805f00bc872409388420592048c42702c9023e21281648117108c0b2408987fe0592043c52f02c9014632980508003000441440858006025a041c0010eb9020600090d2804b0d5c012407d80063142038c4a502c901b60468fa280d705940c5819f071a4abc25540578cde00ca01fc6e1211900de0388292805700340194027817a12e200fc0132405006e2958164802f003400880570a8a3efc0d3931d0b2248cc19894e4801b1b9c7b785450a860594a598c710b52009c006801b003e01e40018085002e1a843ac806a803f3dbc638854321f6007c01891cb00360034036807d0c2a180410a819a803731c42c285871ede0064001801105be006a006cc710b0a161c890800d005656d2006cf6f205a151400c800d006e049c3ac801a806f3dbc2a2801906124fc400d40279ede009c2a294c507e5009e7b78c710b52009c01583b70101009e7b785452966377463885a90b0a161c00680cf004e00dc00a90e4806f194c04a40279ede1514a598ddd18e2161c2c280cf0b52150c03680190106009c03e861d006e09b41d9801a806f0034093816500321b9c04283d72152056c01c8003002e00fc044804901ca0fe401b826e810b003409386e701ba000c3509563002e1172041c623004d02067b7801b003101fe4f08357141101f630e8b6e80f702ac0b2401b8ab6006a03cc61d002101b632a806c8037151400d8a00807f25a4262895f12d225bc4b883110dca087200bc03f002d01de01f81da80eb00fc0c64073807e4302038c03f1f5501b601f870480d300fc9c780e280a3033405240418ab6006600c80411409006600c80510ac6295a028d19b00d1006600c94f11455010603380510071009600081c680330064001806d13ba00940008041006a2bf2036c001000600640bf8005162d01a60338069007201445024069800601a403381ac80d3006400480690a8a28ec2b4896a80d3040452b4067800a00040974063885a059202fc42b02c90176218816480b710cc0b2404f885e0592025c42902c9011e1ee8164807f1b24019c0bd0031008e60586651811006e0068003287d005e0c3829280270a6400b81290032002400981cc802f009c00d86230c4a00240098527002e05d49de8a6514c6292c51683ff07b6125c28c401b82520062009c6e7129e0022008c00102cd002e32e846a800f004c036400180be00d400083610016001c00c400b80be006c121800329b2552a003c0030036017c08782432a06001c8c086cf006602e406682d5046a002c01f831d0c02004403a8047172e0a440114047827a018a01fc339066e012c30a824329460852003c007009d006e003803900fe016c122805b00fe00fc00d824300663fd40c8804680b701fc01f801b048600cc96480470122151402d403f80fe017400d800106ba258448f800106ba006c03386151416090c0138a110066000c0458011007e281c9d58703140500fe03386150066004402e801b007e00041ae921f0a8a02b4986871080cf00041ae8243003601744b080330c561ba4184856511c2281a02ec2430002006c019835d0916214c1698047060e082c00f805b155645fc08f81cf02f9016e1218033060e0004245835d140248dc4ff4047807e000403883450686011a01fc05f006a01fc02f803f0486009c019800106ba000c0459483027e050c97480c1243e002c50380b70066) (ReplayFast.packedGroup 6 0xc0008067003200e42ac807e8003004402c803f00020124004803b0056019c003804100090006008800300ee000402b800d001600fc024807d009e014c02880890b76199404c8692800301dc006800b009201f40338001007201fc012800f13d215cc4ed400180160124006800100fa16c42b6800f804a27a47ca89e2801b019c02c80848017019c02c8499000216dc03240018006007c033807d00b2012401f800f0012001c0058005001a032c066808f028a021401c8001004209040238c3513d2278c0368042801f00fc024805900fa019c01380170026000c00e801f001e1af427284e31ffa0f5c00a801b013600c47b680c2803f02040064015801a005400786bf0176020c1c1401589ca1af4007808080270124013803f00b201f4033802d0026126403180150006006c014801e802b00b4009805b0092005c19f801d0e22099400a4013805a012400b8027001a033401f805900fa019c0178f6d00260cfc00e871104ca090400a805d0036030c00f8343095e43b472a4013801a00bc24480591eda012400b802700fa019c001801d0046030c78a8a4f002619945fc402380b2019c0428003001a00bc00c848900b23db40248017004e00fc03e8033006a2fcc536857900463cda01ac0030032009c0248035074e011402b85791f2900d60018019004e0684024807d0d2e20043f08035001e1af427183d71f46278a01ac8090fb61ffc7a48061264a00da019c00313d100b60248017001a0164016802f1eda120c00c8f330aa23cb2016c07d0092005c001800d003a0134033803f00b212640408029800616bc04289e113d215544f1401d804e0522003c01b003a011c003401f810e00e400f8029006a0d5c5ff806d180100a660183570079006e02b8a4f002600747d1808d0095002e00d80058016001200ec05717e60d5c5ca401380ae00a45fb400d80ee00340d1805f00fa17fc72b400d80be01f40198003002601f4a23805f0092107400e80e9001a006200ed4470032003495d8fff09d50036018802d001a024a009c05f00b2004c02a93db005e0074126817480ab01f4019c0330bfe165a009c05f00fa004c02a405f80b201cc7de404b97f20d5c5cd4031809600c402d80911aed012e6bc8f0f00be3c5a018cd7b00963c42014c357173100760188029003a055a032c085007201c403f402d812a00b46c780911b3100b602d804b1e6500362b78579003d000601f949100620074015809700ca01a403a806b001a0004045802d0b6e06d4037402d803a025c03a802b001a00fca48803100ca01ac0348001011600b402c807305c900b605d806e801b00c404b806500d601a435f802b007e52440168029003a02741c18155001a06d43bf806f00f201ea04ec281064901ae8a1806a80f312140248489090e1c6406580bb006200a400e949100f204fc037851d0116055c000406b985e16ba000c00100d5026e000819e810b000404240938002062a047c0010255020e00080b480670ebc01940818002492a03fc001032501f67b7803280f33e7c0194077a36200ca03ac6ed006501a6375803280cb1ba401940598c4a00ca02bc0011405015600081be80a70004504405180022842027c0011415012630e8032808b00045e340438002274a01fc623006500f60008c4e807715140194037949e300404f80870b4900d600080870072313c625801f1786313416886df0cca0c442dd84ef211900be01980110c4a000401980670072004400180850c3a00bc1ab89e3006e009c4ed808900763dbc00b8a85006a27a201dc0010066019c01c802f06ae00dc2a28083032500de0018abe805f0004a0980330002019c008861d141602140018027140602240178f6f002e2a1450880359e5e39742798f94805f000401980670022187450580271406022400189d30dc600e40e180210b760c442a28701013628445b786a11cba0d142f68ed50fda203c01b40218002000c03f401f80ce000403e8038802f009ca1b83cc8027000401980270a8a0e641d7400f91c200ca005c0011402002c1ab8b8b17122e1c044929f0b760b2a005c00114022fa45f38be5011216ec0c292a08013487c0194007800200cc500800300ce487c5ef40058002019c0018b8e8003004400280090002001c00592bd00924db407283b080130024005d17d00210026019800700120154008935d005d0026008800300e600cc00480350072000430e800709b60154013800b1f0e2fb400f832900264d74380862300ee43b412080a10032013c051400b806600240008027000e1874a1b84e100aa41640ba8137001624540448ade801738946fa816d1d25001e01e80330002015400380110c4a002ca3e84e90d8a3d1c1c1803300aa00043128b0d183a00cc02a8625096e0004586804300a1002e01980110c46006403c80090e0200d402a802700161acc01c81cb0626485c01f400b8066006403c8001006a015401380650075001e00880330016005c02a83b1000e014c01940078066002401a800b00861c0400b86b3000204cc03c8027001e000c311814b0762521c9d294f709ba00dc02b80f50836015403a817500d2001c9f280450041001e019874d00b2001a03ac2a90065002e019801700ae002403c803500021374007870100aa3e1c5f685890026032458687230f26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32087 : (runProg 6 (evenMask 217) (s32087,get4 s32087 0) p32087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h94 h95 h100 h109 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32087 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z902,(R (R Z4828 u12 12) u76 76),Z902,Z902⟩,⟨Z1779,Z5489,Z1779,Z1779⟩,⟨(R u116 Z2649 116),Z7046,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4030 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,Z4908,Z1060,Z1060⟩,⟨(R u7 Z1997 7),(R Z5696 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2863 117),Z7419,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4363,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1225,Z5088,Z1225,Z1225⟩,⟨Z2219,Z5840,Z2219,Z2219⟩,⟨(R u116 Z3105 116),Z7713,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4755 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5373,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2433,Z6857,Z2433,Z2433⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R (R (R Z4846 u12 12) u76 76) u100 100),Z935,Z935⟩,⟨Z1819,(R Z5534 u109 109),Z1819,Z1819⟩,⟨(R u116 Z2705 116),Z7147,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z297,Z4071,Z297,Z297⟩,⟨Z1109,Z4959,Z1109,Z1109⟩,⟨Z2042,Z5732,Z2042,Z2042⟩,⟨Z2914,Z7508,Z2914,Z2914⟩⟩,⟨⟨Z486,(R Z4508 u100 100),Z486,Z486⟩,⟨(R u121 Z1276 121),(R Z5128 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z6740,Z2239,Z2239⟩,⟨Z3326,Z7802,Z3326,Z3326⟩⟩,⟨⟨Z758,(R (R Z4773 u12 12) u76 76),Z758,Z758⟩,⟨Z1578,(R Z5394 u109 109),Z1578,Z1578⟩,⟨(R u46 Z2469 46),Z6886,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3984 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R (R Z4863 u12 12) u76 76),Z969,Z969⟩,⟨(R u117 Z1903 117),Z5616,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2761 117),Z7224,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4147,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z5000 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5766 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z7581,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4623 u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1346 28),Z5217,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2271,Z6785,Z2271,Z2271⟩,Z3425⟩,⟨⟨(R Z809 u76 76),(R (R Z4790 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1672 1),(R Z5435 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6919,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩⟩,⟨⟨⟨Z160,(R (R Z4008 u12 12) u76 76),Z160,Z160⟩,⟨Z1002,(R (R (R Z4882 u12 12) u76 76) u109 109),Z1002,Z1002⟩,⟨Z1969,(R (R Z5664 u100 100) u109 109),Z1969,Z1969⟩,⟨(R u126 Z2818 126),Z7283,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4267 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1200,(R Z5029 u109 109),Z1200,Z1200⟩,⟨Z2177,Z5809,Z2177,Z2177⟩,⟨(R u57 Z3032 57),(R Z7657 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4738 u12 12) u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 Z1403 28),Z5314,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6822,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3505⟩,⟨⟨Z873,(R (R Z4807 u12 12) u76 76),Z873,Z873⟩,⟨Z1734,(R Z5465 u109 109),Z1734,Z1734⟩,⟨(R u116 Z2602 116),Z6974,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z906,(R (R Z4832 u12 12) u76 76),Z906,Z906⟩,⟨Z1789,Z5496,Z1789,Z1789⟩,⟨Z2656,Z7061,Z2656,Z2656⟩⟩,⟨⟨Z247,(R (R Z4039 u12 12) u76 76),Z247,Z247⟩,⟨Z1076,Z4926,Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z5711,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2868,(R Z7454 u95 95),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z428 65),(R Z4423 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1231,Z5096,Z1231,Z1231⟩,⟨Z2224,Z5868,Z2224,Z2224⟩,⟨Z3231,(R Z7769 u95 95),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4759 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,Z5377,Z1554,Z1554⟩,⟨Z2444,Z6862,Z2444,Z2444⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,(R (R Z4850 u12 12) u76 76),Z942,Z942⟩,⟨Z1825,(R Z5564 u109 109),Z1825,Z1825⟩,⟨(R u116 Z2714 116),Z7158,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4112,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1121,Z4969,Z1121,Z1121⟩,⟨Z2052,Z5737,Z2052,Z2052⟩,⟨(R u116 Z2923 116),Z7518,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4523 u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1282,Z5141,Z1282,Z1282⟩,⟨Z2243,Z6751,Z2243,Z2243⟩,⟨Z3353,Z7812,Z3353,Z3353⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4777 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u28 Z1612 28),Z5400,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2487,Z6890,Z2487,Z2487⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3991 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,(R (R (R Z4868 u12 12) u76 76) u109 109),Z973,Z973⟩,⟨Z1925,(R Z5630 u109 109),Z1925,Z1925⟩,⟨(R (R u117 Z2769 117) u125 125),Z7244,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4170,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z5005,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z5771,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7601 u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,(R Z4632 u109 109),Z599,Z599⟩,⟨Z1381,Z5258,Z1381,Z1381⟩,⟨(R (R Z2290 u76 76) u100 100),Z6795,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3443⟩,⟨⟨(R u1 Z817 1),(R (R Z4794 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5441,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6925,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4014 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u116 Z1009 116),(R (R Z4887 u12 12) u76 76),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R Z1975 u110 110),(R Z5670 u100 100),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2848 u53 53),Z7294,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z365 71),Z4292,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1207,(R Z5034 u109 109),Z1207,Z1207⟩,⟨(R Z2187 u110 110),(R Z5817 u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3046 121),Z7668,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4742 u12 12) u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u28 Z1412 28),Z5320,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6831,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3519⟩,⟨⟨Z882,(R (R Z4812 u12 12) u76 76),Z882,Z882⟩,⟨Z1746,Z5470,Z1746,Z1746⟩,⟨(R Z2634 u52 52),Z6987,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z911,(R (R Z4837 u12 12) u76 76),Z911,Z911⟩,⟨Z1803,Z5508,Z1803,Z1803⟩,⟨Z2665,Z7075,Z2665,Z2665⟩⟩,⟨⟨Z288,(R (R Z4046 u12 12) u76 76),Z288,Z288⟩,⟨Z1088,Z4941,Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z5716,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,Z7463,Z2888,Z2888⟩⟩,⟨⟨Z440,Z4447,Z440,Z440⟩,⟨(R u57 Z1239 57),Z5102,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,Z6716,Z2230,Z2230⟩,⟨Z3254,(R Z7778 u95 95),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4763 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1566,(R Z5382 u109 109),Z1566,Z1566⟩,⟨(R Z2450 u109 109),Z6868,(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3927 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,(R (R Z4854 u12 12) u76 76),Z950,Z950⟩,⟨Z1833,(R Z5588 u100 100),Z1833,Z1833⟩,⟨(R u116 (R Z2718 u100 100) 116),Z7195,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4123,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),(R Z4983 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2070,Z5754,Z2070,Z2070⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7541,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z515 u12 12),Z4531,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1302 28),Z5151,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2248,Z6756,Z2248,Z2248⟩,⟨Z3375,Z7824,Z3375,Z3375⟩⟩,⟨⟨Z794,(R (R Z4782 u12 12) u76 76),Z794,Z794⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z5422,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6895,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3999 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z981 28),(R (R Z4873 u12 12) u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1937,Z5637,Z1937,Z1937⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7262 u95 95),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z334,Z4187,Z334,Z334⟩,⟨(R u71 Z1167 71),Z5011,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z5777,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,Z7607,Z3018,Z3018⟩⟩,⟨⟨Z625,Z4668,Z625,Z625⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5269 u109 109),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u46 Z2297 46),Z6802,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3472⟩,⟨⟨(R u65 Z845 65),(R (R Z4799 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5447 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6938,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3732⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4020 u12 12) u76 76) u109 109),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1023,(R (R Z4892 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z5678 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2852 117),Z7302,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4317,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1213,Z5058,Z1213,Z1213⟩,⟨Z2194,(R Z5822 u109 109),Z2194,Z2194⟩,⟨(R u121 Z3056 121),(R Z7701 u95 95),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z683,(R (R Z4746 u12 12) u76 76),Z683,Z683⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5350,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2404,Z6836,Z2404,Z2404⟩,Z3527⟩,⟨⟨Z887,(R (R Z4816 u12 12) u76 76),Z887,Z887⟩,⟨Z1758,Z5474,Z1758,Z1758⟩,⟨(R u116 Z2640 116),Z7011,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z915,(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),Z915,Z915⟩,⟨(R Z1814 u100 100),Z5515,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2697 116),Z7091,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z293,Z4056,Z293,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),Z4953,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2030,(R Z5727 u109 109),Z2030,Z2030⟩,⟨(R u116 Z2905 116),Z7490,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z476,(R Z4474 u100 100),Z476,Z476⟩,⟨(R u121 Z1268 121),Z5121,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,Z6727,Z2235,Z2235⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z7791 u95 95),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4768 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1574,Z5387,Z1574,Z1574⟩,⟨Z2454,Z6878,Z2454,Z2454⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3979 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,(R (R Z4859 u12 12) u76 76),Z964,Z964⟩,⟨Z1871,(R Z5600 u109 109),Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z7216,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4139,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z4992 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2078 u100 100),(R Z5761 u109 109),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2953 121),Z7549,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z531,(R Z4560 u109 109),Z531,Z531⟩,⟨(R (R Z1337 u92 92) u94 94),Z5209,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2256,Z6764,Z2256,Z2256⟩,⟨Z3386,Z7843,Z3386,Z3386⟩⟩,⟨⟨Z804,(R (R Z4786 u12 12) u76 76),Z804,Z804⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5431 u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2507,Z6900,Z2507,Z2507⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4003 u12 12) u76 76) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z993 u52 52),(R (R (R Z4877 u12 12) u76 76) u109 109),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1960,(R Z5653 u100 100),Z1960,Z1960⟩,⟨(R u126 Z2812 126),Z7268,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4216,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z5016,Z1182,Z1182⟩,⟨(R Z2160 u58 58),(R Z5795 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3022 57),Z7623,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z646,(R (R Z4733 u12 12) u76 76),Z646,Z646⟩,⟨(R u28 Z1396 28),(R Z5287 u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6810,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3498⟩,⟨⟨(R u65 Z853 65),(R (R Z4803 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,(R Z5456 u109 109),Z1723,Z1723⟩,⟨(R u116 Z2589 116),Z6952,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4024 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z4901 u12 12) u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1992 7),(R (R Z5686 u100 100) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2856,Z7378,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z389 1),(R Z4339 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1221,Z5073,Z1221,Z1221⟩,⟨Z2210,(R Z5831 u109 109),Z2210,Z2210⟩,⟨(R u121 Z3060 121),Z7707,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4751 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1461,(R Z5361 u100 100),Z1461,Z1461⟩,⟨Z2413,(R Z6851 u95 95),Z2413,Z2413⟩,Z3545⟩,⟨⟨Z894,(R (R Z4824 u12 12) u76 76),Z894,Z894⟩,⟨(R Z1762 u100 100),Z5480,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2645 116),Z7027,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,(R (R Z4829 u12 12) u76 76),Z903,Z903⟩,⟨Z1782,Z5491,Z1782,Z1782⟩,⟨Z2651,Z7055,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4031 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1064 117),Z4910,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2007 71),(R Z5705 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2864 117),Z7436,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4372,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1226,Z5089,Z1226,Z1226⟩,⟨Z2220,Z5850,Z2220,Z2220⟩,⟨(R (R Z3120 u92 92) u128 128),Z7714,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5374 u109 109),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2434,Z6858,Z2434,Z2434⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R (R (R Z4847 u12 12) u76 76) u100 100),Z938,Z938⟩,⟨Z1820,(R Z5543 u109 109),Z1820,Z1820⟩,⟨(R u116 Z2707 116),Z7148,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z298,(R Z4074 u100 100),Z298,Z298⟩,⟨Z1114,Z4960,Z1114,Z1114⟩,⟨Z2044,Z5733,Z2044,Z2044⟩,⟨(R u116 Z2916 116),Z7514,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z487 u76 76),Z4515,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1277 121),(R (R Z5130 u100 100) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,Z6741,Z2240,Z2240⟩,⟨Z3328,Z7808,Z3328,Z3328⟩⟩,⟨⟨Z773,(R (R Z4774 u12 12) u76 76),Z773,Z773⟩,⟨Z1579,(R Z5395 u109 109),Z1579,Z1579⟩,⟨Z2472,Z6887,Z2472,Z2472⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3986 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z970,(R (R Z4865 u12 12) u76 76),Z970,Z970⟩,⟨(R u117 Z1909 117),Z5620,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2764 117),(R Z7239 u95 95),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4151,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z5002,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z5767 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z7583,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4624 u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1347 28),Z5229,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2274,Z6786,Z2274,Z2274⟩,Z3427⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4791 u12 12) u76 76) u109 109),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1689 65),Z5436,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6920,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4010 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u116 Z1003 116),(R (R Z4883 u12 12) u76 76),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R Z1971 u110 110),(R Z5665 u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2825,Z7284,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R Z4268 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,(R Z5030 u109 109),Z1203,Z1203⟩,⟨(R Z2183 u110 110),Z5810,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3033 57),Z7660,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,(R (R (R Z4739 u12 12) u76 76) u100 100),Z652,Z652⟩,⟨(R u28 Z1405 28),(R Z5315 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6824,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3506⟩,⟨⟨Z875,(R (R Z4808 u12 12) u76 76),Z875,Z875⟩,⟨Z1735,Z5466,Z1735,Z1735⟩,⟨Z2611,Z6977,Z2611,Z2611⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3832,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z907,(R (R Z4833 u12 12) u76 76),Z907,Z907⟩,⟨Z1790,Z5498,Z1790,Z1790⟩,⟨Z2657,Z7063,Z2657,Z2657⟩⟩,⟨⟨Z267,(R (R Z4040 u12 12) u76 76),Z267,Z267⟩,⟨Z1077,Z4927,Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z5712,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2869,(R Z7457 u95 95),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z430 65),(R Z4424 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,Z5097,Z1232,Z1232⟩,⟨Z2225,Z6030,Z2225,Z2225⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7771 u95 95),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4760 u12 12) u76 76) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1557,Z5379,Z1557,Z1557⟩,⟨Z2446,Z6864,Z2446,Z2446⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R (R (R Z4851 u12 12) u76 76) u109 109),Z943,Z943⟩,⟨Z1827,Z5576,Z1827,Z1827⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7173,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4115,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1123 u94 94),(R Z4971 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2053,Z5741,Z2053,Z2053⟩,⟨(R Z2928 u128 128),(R Z7535 u95 95),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4524 u109 109),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1288,Z5142,Z1288,Z1288⟩,⟨Z2244,Z6752,Z2244,Z2244⟩,⟨Z3355,Z7814,Z3355,Z3355⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4778 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1614,Z5401,Z1614,Z1614⟩,⟨Z2489,(R Z6892 u95 95),Z2489,Z2489⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3992 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z975 28),(R (R Z4869 u12 12) u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1928,Z5632,Z1928,Z1928⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7257 u95 95),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4178,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z5007,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5772,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7602 u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z609,(R Z4643 u109 109),Z609,Z609⟩,⟨Z1387,(R Z5260 u109 109),Z1387,Z1387⟩,⟨(R (R Z2292 u76 76) u100 100),Z6798,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3446⟩,⟨⟨(R u1 Z823 1),(R (R Z4796 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5442,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6926,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3713⟩⟩,⟨⟨⟨Z179,(R (R Z4016 u12 12) u76 76),Z179,Z179⟩,⟨(R u116 Z1012 116),(R (R Z4888 u12 12) u76 76),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z1976 u110 110),(R Z5671 u100 100),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2849 u53 53),(R Z7298 u95 95),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u71 Z366 71),Z4303,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1209,Z5040,Z1209,Z1209⟩,⟨(R Z2188 u110 110),(R Z5818 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3047 121),Z7669,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z657,(R (R (R Z4743 u12 12) u76 76) u109 109),Z657,Z657⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5321,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6832,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3521⟩,⟨⟨Z884,(R (R Z4813 u12 12) u76 76),Z884,Z884⟩,⟨Z1755,Z5471,Z1755,Z1755⟩,⟨(R Z2635 u52 52),Z6988,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z912,(R (R (R Z4838 u12 12) u76 76) u100 100),Z912,Z912⟩,⟨Z1805,(R Z5509 u100 100),Z1805,Z1805⟩,⟨(R u116 Z2693 116),Z7077,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z289,(R (R Z4047 u12 12) u76 76),Z289,Z289⟩,⟨(R (R Z1098 u30 30) u54 54),Z4942,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5717 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7469,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z459,Z4463,Z459,Z459⟩,⟨(R u57 Z1242 57),Z5114,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,Z6723,Z2232,Z2232⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7779 u95 95),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4765 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1569,Z5383,Z1569,Z1569⟩,⟨(R Z2451 u109 109),Z6869,(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3974 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z952,(R (R Z4856 u12 12) u76 76),Z952,Z952⟩,⟨Z1836,(R (R Z5590 u100 100) u109 109),Z1836,Z1836⟩,⟨(R u117 Z2746 117),Z7202,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4127,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u94 94),Z4984,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2071,Z5755,Z2071,Z2071⟩,⟨(R u121 Z2949 121),Z7542,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4543,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5175,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2250,Z6757,Z2250,Z2250⟩,⟨Z3382,Z7827,Z3382,Z3382⟩⟩,⟨⟨Z798,(R (R Z4783 u12 12) u76 76),Z798,Z798⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5425,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6896,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4000 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R (R Z4874 u12 12) u76 76),Z982,Z982⟩,⟨Z1951,Z5642,Z1951,Z1951⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7264 u95 95),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4191,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5013 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u109 109),Z5786,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3019 57),Z7608,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z626,Z4672,Z626,Z626⟩,⟨(R Z1391 u92 92),Z5270,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u46 Z2299 46),Z6803,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3473⟩,⟨⟨(R u65 Z847 65),(R (R Z4800 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z5452 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6939,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4021 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1044,(R (R Z4893 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R (R Z5680 u100 100) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2853 117),Z7329,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4319,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1217,Z5060,Z1217,Z1217⟩,⟨Z2196,(R Z5823 u109 109),Z2196,Z2196⟩,⟨(R u121 Z3057 121),(R Z7702 u95 95),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z689,(R (R Z4748 u12 12) u76 76),Z689,Z689⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5353 u100 100),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2407,Z6838,Z2407,Z2407⟩,Z3528⟩,⟨⟨Z890,(R (R Z4817 u12 12) u76 76),Z890,Z890⟩,⟨(R Z1759 u100 100),Z5475,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2642 116),Z7012,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,(R (R (R Z4842 u12 12) u76 76) u100 100),Z916,Z916⟩,⟨(R Z1815 u100 100),Z5516,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2699 116),Z7100,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z294,Z4059,Z294,Z294⟩,⟨Z1103,Z4955,Z1103,Z1103⟩,⟨Z2035,(R Z5729 u109 109),Z2035,Z2035⟩,⟨Z2907,(R Z7492 u95 95),Z2907,Z2907⟩⟩,⟨⟨Z483,(R Z4490 u100 100),Z483,Z483⟩,⟨(R u121 Z1270 121),Z5125,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,Z6732,Z2236,Z2236⟩,⟨Z3317,Z7798,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4769 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1575,Z5389,Z1575,Z1575⟩,⟨Z2459,Z6880,Z2459,Z2459⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3980 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z966,(R (R (R Z4860 u12 12) u76 76) u109 109),Z966,Z966⟩,⟨(R Z1894 u53 53),Z5608,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2755 117),(R Z7218 u95 95),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4142 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R Z4994 u100 100) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2079 u100 100),(R Z5762 u109 109),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2955 121),Z7557,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z535,Z4564,Z535,Z535⟩,⟨(R Z1339 u94 94),Z5213,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2259,Z6767,Z2259,Z2259⟩,⟨Z3388,Z7847,Z3388,Z3388⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4787 u12 12) u76 76) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1659,Z5432,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6901,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z997,(R (R (R Z4878 u12 12) u76 76) u109 109),Z997,Z997⟩,⟨Z1962,(R (R Z5655 u100 100) u109 109),Z1962,Z1962⟩,⟨(R u126 Z2813 126),Z7271,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4223 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,Z5018,Z1193,Z1193⟩,⟨Z2164,Z5797,Z2164,Z2164⟩,⟨(R u57 Z3029 57),Z7624,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4734 u12 12) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1398 28),Z5293,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6811,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3500⟩,⟨⟨(R u65 Z854 65),(R (R Z4804 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z5457,Z1724,Z1724⟩,⟨(R u116 Z2590 116),Z6955,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4026 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z4902 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1993 7),(R Z5687 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2859,Z7389,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z398 1),Z4349,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,Z5075,Z1222,Z1222⟩,⟨Z2212,(R Z5836 u109 109),Z2212,Z2212⟩,⟨Z3069,Z7708,Z3069,Z3069⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4752 u12 12) u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5363,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2425,(R Z6852 u95 95),Z2425,Z2425⟩,Z3546⟩,⟨⟨Z895,(R (R Z4825 u12 12) u76 76),Z895,Z895⟩,⟨(R Z1764 u100 100),(R Z5481 u109 109),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2646 116),Z7028,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z904,(R (R (R Z4830 u12 12) u76 76) u109 109),Z904,Z904⟩,⟨Z1787,Z5492,Z1787,Z1787⟩,⟨Z2652,(R Z7059 u95 95),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4032 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1067 117),Z4911,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2010 71),(R Z5709 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2865 117),Z7437,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4392 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1229,(R Z5090 u100 100),Z1229,Z1229⟩,⟨Z2222,Z5851,Z2222,Z2222⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7723,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4757 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5375,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2435,Z6859,Z2435,Z2435⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R (R (R Z4848 u12 12) u76 76) u100 100),Z940,Z940⟩,⟨Z1822,Z5550,Z1822,Z1822⟩,⟨(R u116 Z2710 116),Z7153,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4100,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1115,Z4964,Z1115,Z1115⟩,⟨Z2047,Z5735,Z2047,Z2047⟩,⟨(R u116 Z2917 116),Z7515,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z488 u76 76),Z4516,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5132 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z6743,Z2241,Z2241⟩,⟨Z3335,Z7809,Z3335,Z3335⟩⟩,⟨⟨Z774,(R (R Z4775 u12 12) u76 76),Z774,Z774⟩,⟨Z1606,(R Z5396 u109 109),Z1606,Z1606⟩,⟨(R Z2479 u64 64),Z6888,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3988 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R (R Z4866 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1919 u109 109),Z5624,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7240,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4159 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z5003,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z5768,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z7584,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4627 u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1349 28),(R Z5235 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2280,Z6788,Z2280,Z2280⟩,Z3428⟩,⟨⟨Z811,(R (R Z4792 u12 12) u76 76),Z811,Z811⟩,⟨(R u65 Z1692 65),Z5437,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6923 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3690⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4011 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u116 Z1006 116),(R (R Z4884 u12 12) u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z1972 u110 110),(R Z5667 u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2830,Z7286,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z363 71),Z4271,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1205,(R Z5031 u109 109),Z1205,Z1205⟩,⟨(R Z2185 u110 110),Z5815,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3034 57),Z7662,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z653,(R (R Z4740 u12 12) u76 76),Z653,Z653⟩,⟨(R u28 Z1407 28),Z5317,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6828,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3515⟩,⟨⟨Z877,(R (R Z4810 u12 12) u76 76),Z877,Z877⟩,⟨Z1743,Z5467,Z1743,Z1743⟩,⟨Z2613,Z6978,Z2613,Z2613⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z908,(R (R Z4835 u12 12) u76 76),Z908,Z908⟩,⟨Z1791,Z5500,Z1791,Z1791⟩,⟨Z2658,(R Z7073 u95 95),Z2658,Z2658⟩⟩,⟨⟨Z268,(R (R Z4042 u12 12) u76 76),Z268,Z268⟩,⟨Z1079,(R Z4929 u109 109),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z5714,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2876,(R Z7458 u95 95),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z431 65),Z4427,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1233,Z5100,Z1233,Z1233⟩,⟨Z2226,Z6713,Z2226,Z2226⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7772 u95 95),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4761 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1560,Z5380,Z1560,Z1560⟩,⟨(R Z2448 u109 109),Z6865,(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,(R (R Z4852 u12 12) u76 76),Z945,Z945⟩,⟨Z1829,Z5580,Z1829,Z1829⟩,⟨(R u116 (R Z2716 u100 100) 116),Z7185,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4116,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u94 94),Z4980,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2055,Z5750,Z2055,Z2055⟩,⟨(R u57 Z2945 57),(R Z7536 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,Z4527,Z493,Z493⟩,⟨(R u28 Z1290 28),Z5145,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2245,Z6753,Z2245,Z2245⟩,⟨Z3357,Z7819,Z3357,Z3357⟩⟩,⟨⟨Z787,(R (R Z4779 u12 12) u76 76),Z787,Z787⟩,⟨(R u28 Z1623 28),(R Z5419 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2498,Z6893,Z2498,Z2498⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3995 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,(R (R Z4870 u12 12) u76 76),Z976,Z976⟩,⟨Z1931,Z5633,Z1931,Z1931⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7258 u95 95),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4183,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z5009,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5773,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7604 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z620,(R Z4644 u109 109),Z620,Z620⟩,⟨(R (R Z1388 u92 92) u95 95),Z5261,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6799,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3469⟩,⟨⟨(R u65 Z840 65),(R (R Z4797 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5444 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6927,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3716⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u116 Z1015 116),(R (R Z4889 u12 12) u76 76),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1977,(R (R Z5672 u100 100) u109 109),Z1977,Z1977⟩,⟨Z2850,Z7299,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z367 71),Z4306,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1210,Z5046,Z1210,Z1210⟩,⟨Z2189,(R Z5820 u109 109),Z2189,Z2189⟩,⟨(R u121 Z3048 121),(R Z7698 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,(R (R Z4744 u12 12) u76 76),Z663,Z663⟩,⟨(R u28 Z1416 28),Z5325,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2401,Z6834,Z2401,Z2401⟩,Z3524⟩,⟨⟨Z885,(R (R (R Z4814 u12 12) u76 76) u100 100),Z885,Z885⟩,⟨Z1756,Z5472,Z1756,Z1756⟩,⟨(R Z2637 u52 52),(R Z7005 u95 95),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z913,(R (R (R Z4839 u12 12) u76 76) u100 100),Z913,Z913⟩,⟨Z1808,Z5511,Z1808,Z1808⟩,⟨(R u116 Z2694 116),Z7087,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z290,(R (R Z4048 u12 12) u76 76),Z290,Z290⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4944 u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z5725 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7470,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z472,(R Z4469 u100 100),Z472,Z472⟩,⟨(R u57 Z1248 57),(R Z5115 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z6725,Z2233,Z2233⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z7781 u95 95),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4766 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1571,Z5384,Z1571,Z1571⟩,⟨Z2452,Z6874,Z2452,Z2452⟩,Z3609⟩⟩,⟨⟨⟨Z35,(R (R Z3976 u12 12) u76 76),Z35,Z35⟩,⟨Z956,(R (R Z4857 u12 12) u76 76),Z956,Z956⟩,⟨(R Z1839 u52 52),(R Z5597 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u117 Z2748 117),(R Z7206 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4128,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,Z4989,Z1129,Z1129⟩,⟨Z2076,Z5758,Z2076,Z2076⟩,⟨(R u121 Z2951 121),Z7547,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4551,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1322,Z5178,Z1322,Z1322⟩,⟨Z2253,Z6759,Z2253,Z2253⟩,⟨Z3384,Z7829,Z3384,Z3384⟩⟩,⟨⟨Z799,(R (R Z4784 u12 12) u76 76),Z799,Z799⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5426,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R Z2505 u128 128),Z6897,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4001 u12 12) u76 76) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z4875 u12 12) u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1953,Z5646,Z1953,Z1953⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7265,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4195,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z5014,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z5793 u109 109),Z2136,Z2136⟩,⟨(R u57 Z3020 57),Z7613,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z628,Z4683,Z628,Z628⟩,⟨(R (R Z1392 u92 92) u95 95),Z5280,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2310,Z6807,Z2310,Z2310⟩,Z3489⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R Z5453 u100 100),Z1706,Z1706⟩,⟨(R (R Z2584 u52 52) u58 58),Z6941,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4022 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1046 u53 53),(R (R Z4896 u12 12) u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1987 7),(R (R Z5682 u100 100) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2854 117),(R Z7366 u95 95),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z386,(R Z4323 u100 100),Z386,Z386⟩,⟨Z1219,(R Z5061 u100 100),Z1219,Z1219⟩,⟨Z2198,(R Z5827 u109 109),Z2198,Z2198⟩,⟨(R u121 Z3058 121),Z7705,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4749 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5355 u100 100) u109 109),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2408,(R Z6848 u95 95),Z2408,Z2408⟩,Z3531⟩,⟨⟨Z891,(R (R (R Z4818 u12 12) u76 76) u109 109),Z891,Z891⟩,⟨(R Z1760 u100 100),Z5476,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2643 116),Z7017,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R (R Z4843 u12 12) u76 76) u100 100),Z917,Z917⟩,⟨(R Z1816 u100 100),Z5519,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2701 116),Z7145,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨Z295,Z4063,Z295,Z295⟩,⟨Z1105,Z4956,Z1105,Z1105⟩,⟨Z2038,(R Z5730 u109 109),Z2038,Z2038⟩,⟨(R u116 Z2910 116),Z7496,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z484,(R Z4494 u100 100),Z484,Z484⟩,⟨(R u121 Z1271 121),Z5126,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,Z6733,Z2237,Z2237⟩,⟨Z3318,Z7799,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4771 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1576,(R Z5390 u109 109),Z1576,Z1576⟩,⟨Z2461,Z6884,Z2461,Z2461⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3982 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z967,(R (R Z4861 u12 12) u76 76),Z967,Z967⟩,⟨(R Z1897 u53 53),(R Z5609 u109 109),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2757 117),Z7220,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4143 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z4995 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2081 u100 100),(R Z5763 u109 109),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2956 121),(R Z7579 u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z538,Z4599,Z538,Z538⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5214 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2264 u12 12),Z6774,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3390⟩,⟨⟨(R Z806 u76 76),(R (R Z4788 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1663 1),Z5433,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6909,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4006 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,(R (R (R Z4880 u12 12) u76 76) u109 109),Z999,Z999⟩,⟨Z1963,(R Z5656 u100 100),Z1963,Z1963⟩,⟨(R u126 Z2815 126),Z7273,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4255,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1195,Z5019,Z1195,Z1195⟩,⟨Z2166,Z5799,Z2166,Z2166⟩,⟨(R u57 Z3030 57),Z7639,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4735 u12 12) u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1399 28),Z5304,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6813,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3501⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,Z5458,Z1726,Z1726⟩,⟨(R u116 Z2598 116),Z6968,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4027 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z4903 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1995 7),(R Z5688 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2860,(R Z7414 u95 95),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z415 65),Z4358,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R Z5080 u109 109),Z1223,Z1223⟩,⟨Z2215,(R Z5837 u109 109),Z2215,Z2215⟩,⟨Z3071,Z7709,Z3071,Z3071⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4753 u12 12) u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5365 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2426,(R Z6853 u95 95),Z2426,Z2426⟩,Z3547⟩,⟨⟨Z899,(R (R (R Z4826 u12 12) u76 76) u100 100),Z899,Z899⟩,⟨Z1765,(R Z5486 u109 109),Z1765,Z1765⟩,⟨(R u116 Z2647 116),Z7037,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z905,(R (R Z4831 u12 12) u76 76),Z905,Z905⟩,⟨Z1788,Z5493,Z1788,Z1788⟩,⟨Z2655,Z7060,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4038 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,Z4919,Z1070,Z1070⟩,⟨(R u71 Z2012 71),Z5710,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2866 117),Z7440,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4396,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1230,(R Z5094 u109 109),Z1230,Z1230⟩,⟨Z2223,Z5852,Z2223,Z2223⟩,⟨Z3211,Z7724,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4758 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5376,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2437,Z6860,Z2437,Z2437⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R (R Z4849 u12 12) u76 76),Z941,Z941⟩,⟨Z1823,Z5558,Z1823,Z1823⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7154,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4104,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1118,Z4965,Z1118,Z1118⟩,⟨Z2050,Z5736,Z2050,Z2050⟩,⟨Z2920,Z7517,Z2920,Z2920⟩⟩,⟨⟨(R Z489 u76 76),Z4519,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1280 121),Z5138,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6745,Z2242,Z2242⟩,⟨Z3351,Z7811,Z3351,Z3351⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4776 u12 12) u76 76) u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u28 Z1611 28),Z5398,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2485,Z6889,Z2485,Z2485⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3990 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z972 28),(R (R Z4867 u12 12) u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1924,(R Z5625 u109 109),Z1924,Z1924⟩,⟨(R (R u117 Z2767 117) u125 125),Z7241,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4168,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z5004 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),Z5769,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7598 u95 95),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z545,(R Z4628 u109 109),Z545,Z545⟩,⟨Z1358,(R Z5253 u100 100),Z1358,Z1358⟩,⟨(R Z2289 u100 100),Z6793,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3430⟩,⟨⟨(R u1 Z814 1),(R (R Z4793 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5438,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6924,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩⟩,⟨⟨⟨Z164,(R (R Z4012 u12 12) u76 76),Z164,Z164⟩,⟨Z1008,(R (R Z4886 u12 12) u76 76),Z1008,Z1008⟩,⟨(R Z1974 u110 110),(R Z5669 u100 100),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2833,Z7289,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z364 71),Z4287,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1206,(R Z5033 u109 109),Z1206,Z1206⟩,⟨Z2186,Z5816,Z2186,Z2186⟩,⟨(R u121 Z3045 121),Z7663,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z654,(R (R Z4741 u12 12) u76 76),Z654,Z654⟩,⟨(R u28 Z1409 28),(R Z5319 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6830 u95 95),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3517⟩,⟨⟨Z879,(R (R Z4811 u12 12) u76 76),Z879,Z879⟩,⟨Z1744,Z5468,Z1744,Z1744⟩,⟨Z2632,Z6986,Z2632,Z2632⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,(R (R Z4836 u12 12) u76 76),Z910,Z910⟩,⟨Z1802,Z5502,Z1802,Z1802⟩,⟨Z2659,Z7074,Z2659,Z2659⟩⟩,⟨⟨Z287,(R (R Z4044 u12 12) u76 76),Z287,Z287⟩,⟨Z1082,Z4937,Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z5715,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2878,Z7461,Z2878,Z2878⟩⟩,⟨⟨Z436,(R Z4439 u109 109),Z436,Z436⟩,⟨Z1234,Z5101,Z1234,Z1234⟩,⟨Z2228,Z6715,Z2228,Z2228⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7777 u95 95),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4762 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1563,Z5381,Z1563,Z1563⟩,⟨(R Z2449 u109 109),Z6866,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z948,(R (R Z4853 u12 12) u76 76),Z948,Z948⟩,⟨Z1831,Z5586,Z1831,Z1831⟩,⟨(R u116 (R Z2717 u100 100) 116),(R Z7193 u95 95),(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4120,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u94 94),Z4981,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2058,(R Z5753 u109 109),Z2058,Z2058⟩,⟨(R u57 Z2946 57),Z7539,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4528,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1291 28),Z5148,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2247,(R Z6755 u95 95),Z2247,Z2247⟩,⟨Z3359,Z7823,Z3359,Z3359⟩⟩,⟨⟨Z788,(R (R Z4781 u12 12) u76 76),Z788,Z788⟩,⟨(R (R Z1630 u30 30) u64 64),Z5421,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6894,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3998 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z978 28),(R (R Z4871 u12 12) u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u46 Z1935 46),Z5635,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7261 u95 95),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4186,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),Z5010,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z5776,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7605,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z621,(R Z4648 u109 109),Z621,Z621⟩,⟨(R (R Z1389 u92 92) u95 95),Z5268,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6801,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3471⟩,⟨⟨(R u65 Z843 65),(R (R Z4798 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R (R Z5446 u100 100) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z6937 u95 95),Z2560,Z2560⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4019 u12 12) u76 76) u109 109),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1017 u92 92),(R (R Z4891 u12 12) u76 76),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1981 7),(R Z5673 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2851 u53 53),Z7300,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z368 71),Z4307,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,Z5057,Z1212,Z1212⟩,⟨Z2190,(R Z5821 u109 109),Z2190,Z2190⟩,⟨(R u121 Z3055 121),(R Z7700 u95 95),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z679,(R (R Z4745 u12 12) u76 76),Z679,Z679⟩,⟨(R u28 (R Z1417 u12 12) 28),(R Z5344 u109 109),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨Z2402,Z6835,Z2402,Z2402⟩,Z3525⟩,⟨⟨Z886,(R (R Z4815 u12 12) u76 76),Z886,Z886⟩,⟨Z1757,(R Z5473 u109 109),Z1757,Z1757⟩,⟨(R Z2638 u52 52),(R Z7006 u95 95),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z914,(R (R (R Z4840 u12 12) u76 76) u100 100),Z914,Z914⟩,⟨(R Z1813 u100 100),Z5512,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2696 116),Z7088,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z291,Z4051,Z291,Z291⟩,⟨(R (R Z1101 u30 30) u54 54),Z4945,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2024,(R Z5726 u109 109),Z2024,Z2024⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7480,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z473,(R Z4471 u100 100),Z473,Z473⟩,⟨(R u121 Z1265 121),(R Z5119 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2234,Z6726,Z2234,Z2234⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z7787 u95 95),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4767 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1572,Z5385,Z1572,Z1572⟩,⟨(R Z2453 u109 109),Z6875,(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3978 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R (R Z4858 u12 12) u76 76),Z958,Z958⟩,⟨(R Z1844 u52 52),Z5598,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u117 Z2749 117),Z7207,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4131,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z4991 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2077 u100 100),Z5760,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2952 121),Z7548,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z519,(R Z4559 u109 109),Z519,Z519⟩,⟨(R (R Z1336 u92 92) u94 94),Z5193,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2254,Z6760,Z2254,Z2254⟩,⟨Z3385,Z7831,Z3385,Z3385⟩⟩,⟨⟨Z800,(R (R Z4785 u12 12) u76 76),Z800,Z800⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5429,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6898,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z987 28),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1954,Z5652,Z1954,Z1954⟩,⟨(R u126 Z2809 126),Z7267,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4211,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1177 u95 95),Z5015,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u46 Z2154 46),(R Z5794 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3021 57),Z7614,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z631,Z4691,Z631,Z631⟩,⟨(R u28 Z1395 28),(R Z5285 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2321 u61 61),(R Z6809 u95 95),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3495⟩,⟨⟨(R u65 Z851 65),(R (R Z4802 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5454,Z1712,Z1712⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6951,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4023 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1047 u53 53),(R (R Z4897 u12 12) u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1990 7),(R (R Z5685 u100 100) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2855 117),(R Z7367 u95 95),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z387,Z4327,Z387,Z387⟩,⟨Z1220,Z5068,Z1220,Z1220⟩,⟨Z2207,(R Z5830 u109 109),Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z7706,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4750 u12 12) u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1447,(R Z5356 u100 100),Z1447,Z1447⟩,⟨Z2409,(R Z6849 u95 95),Z2409,Z2409⟩,Z3534⟩,⟨⟨Z892,(R (R Z4819 u12 12) u76 76),Z892,Z892⟩,⟨(R Z1761 u100 100),Z5478,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2644 116),Z7018,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R (R (R Z4844 u12 12) u76 76) u100 100),Z926,Z926⟩,⟨Z1817,(R Z5531 u100 100),Z1817,Z1817⟩,⟨(R u116 Z2703 116),Z7146,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z296,Z4068,Z296,Z296⟩,⟨Z1106,(R Z4958 u109 109),Z1106,Z1106⟩,⟨Z2041,(R Z5731 u109 109),Z2041,Z2041⟩,⟨(R u116 Z2911 116),Z7498,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z485,(R Z4502 u100 100),Z485,Z485⟩,⟨(R u121 Z1274 121),(R Z5127 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2238,Z6734,Z2238,Z2238⟩,⟨Z3322,Z7800,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1577,(R Z5392 u109 109),Z1577,Z1577⟩,⟨Z2463,Z6885,Z2463,Z2463⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3983 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z968,(R (R Z4862 u12 12) u76 76),Z968,Z968⟩,⟨(R u117 Z1900 117),Z5615,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2758 117),Z7223,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4144 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z4997 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u100 100),(R Z5765 u109 109),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2957 121),Z7580,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4619,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨Z2269,Z6782,Z2269,Z2269⟩,Z3422⟩,⟨⟨(R Z807 u76 76),(R (R Z4789 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1666 1),Z5434,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6914,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4007 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 Z1000 116),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1966,(R Z5661 u100 100),Z1966,Z1966⟩,⟨(R u126 Z2816 126),Z7274,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4263,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,Z5020,Z1197,Z1197⟩,⟨Z2171,Z5800,Z2171,Z2171⟩,⟨(R u57 Z3031 57),(R Z7656 u95 95),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4736 u12 12) u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 Z1401 28),Z5306,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6814,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3503⟩,⟨⟨Z864,(R (R Z4806 u12 12) u76 76),Z864,Z864⟩,⟨Z1729,Z5464,Z1729,Z1729⟩,⟨(R u116 Z2599 116),Z6971,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4028 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1058 117),Z4906,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1996 7),(R Z5691 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2862 117),Z7416,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4362,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,Z5086,Z1224,Z1224⟩,⟨Z2217,Z5838,Z2217,Z2217⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7711,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z705,(R (R Z4754 u12 12) u76 76),Z705,Z705⟩,⟨(R (R Z1472 u30 30) u61 61),Z5366,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2432,Z6856,Z2432,Z2432⟩,Z3548⟩,⟨⟨Z901,(R (R Z4827 u12 12) u76 76),Z901,Z901⟩,⟨Z1773,Z5488,Z1773,Z1773⟩,⟨(R u116 Z2648 116),Z7040,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32087 ok32087)
