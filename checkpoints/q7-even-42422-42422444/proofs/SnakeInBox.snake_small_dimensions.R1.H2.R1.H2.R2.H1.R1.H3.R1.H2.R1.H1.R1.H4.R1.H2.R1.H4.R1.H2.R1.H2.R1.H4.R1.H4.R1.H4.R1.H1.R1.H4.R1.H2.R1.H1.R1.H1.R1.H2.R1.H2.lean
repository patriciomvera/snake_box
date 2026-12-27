import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s40188 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 90117) (lf 90117)) (node (lf 990895282651873428) (lf 1116994973712465964) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685107373) (lf 765686707202113544) (lf 12685107373) (lf 12685107373)) (node (lf 1810645) (lf 1044943972181147718) (lf 1810645) (lf 1810645))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 125905692565637) (lf 136353133625420) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943860034904068) (lf 747674507715854348) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 108203214782563847118798918)) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1351106279510458404) (lf 1103509461182251016) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206375243971) (lf 82467130441750) (lf 129206375243971) (lf 129206375243971)) (lf 13503516619794991923246)) (node (node (lf 13745439023113) (lf 1053968763756265483) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 1103489673596534846) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 5906038816) (lf 6107603027) (lf 6107603027)) (lf 16510730462))) (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 14966579355) (lf 105565196451892) (lf 14966579355) (lf 14966579355)) (node (lf 1432179319744348190) (lf 7674737322161552801800) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 14967070927)) (node (node (lf 112711552835717) (lf 3408215) (lf 112711552835717) (lf 112711552835717)) (node (lf 8486322024707295297670) (lf 1053958868151468104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 7674737324360576057356) (lf 56630687899719) (lf 56630687899719)) (lf 135805726941351)) (node (node (lf 46732801155093) (lf 105564660097068) (lf 46732801155093) (lf 46732801155093)) (node (lf 130303739076749) (lf 134700240994326) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495237412451287052) (lf 891795194289520662) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7047094321)) (node (node (lf 48932092911641) (lf 1116987275788779544) (lf 48932092911641) (lf 48932092911641)) (node (lf 1098981675319574692) (lf 1103509466014089296) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1531272257522401300) (lf 882796790993584166) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3309881) (lf 9463472261) (lf 9463472261)) (node (lf 2886000675) (lf 981890284097585206) (lf 2886000675) (lf 2886000675)) (node (lf 12819292319) (lf 7305577262904345001996) (lf 12819292319) (lf 12819292319)) (lf 15369789603)) (node (node (lf 1187975) (lf 3318163) (lf 1187975) (lf 1187975)) (node (lf 127555161325704) (lf 1117019165116121164) (lf 127555161325704) (lf 127555161325704)) (node (lf 40136939708425) (lf 7305604288900155785236) (lf 40136939708425) (lf 40136939708425)) (lf 15638257893)) (node (node (lf 117108525703317) (lf 136351924568075) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 1103490771363348516) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132620) (lf 8560226081394077073430) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1859795)) (node (node (lf 50031738740763) (lf 1117004867975086104) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322663) (lf 7305577260705321746440) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511405016791359471638) (lf 8560199070791429079082) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3522835))) (node (node (node (lf 1368199) (lf 3260741) (lf 1368199) (lf 1368199)) (node (lf 55528894341157) (lf 1053944574500208698) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 675616915825278988) (lf 15235326147) (lf 15235326147)) (lf 128108474179749)) (node (node (lf 3288473609) (lf 3441003) (lf 3288473609) (lf 3288473609)) (node (lf 129204227498147) (lf 1117021365750022244) (lf 129204227498147) (lf 129204227498147)) (node (lf 57730333745161) (lf 7305766418486741418004) (lf 57730333745161) (lf 57730333745161)) (lf 131407411765419)) (node (node (lf 47832447000599) (lf 954875276826345483) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702701) (lf 134701583630378) (lf 11879702701) (lf 11879702701)) (node (lf 14966989007) (lf 792718202718519322) (lf 14966989007) (lf 14966989007)) (lf 2023607)) (node (node (lf 981886983952621714) (lf 1116994972638724124) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1414164371814629418) (lf 6272586614173472079880) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350219) (lf 127550328864824) (lf 122610379350219) (lf 122610379350219)) (lf 3244315)))) (node (node (node (node (lf 155655) (lf 3260711) (lf 155655) (lf 155655)) (node (lf 2214846491) (lf 954857684640268332) (lf 2214846491) (lf 2214846491)) (node (lf 12953559197) (lf 7305703361494888349704) (lf 12953559197) (lf 12953559197)) (lf 14832803997)) (node (node (lf 42333143932933) (lf 3539277) (lf 42333143932933) (lf 42333143932933)) (node (lf 10846928735012479320070) (lf 136353670496340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 8560054939110678544396) (lf 125908377247941) (lf 125908377247941)) (lf 128108608643271)) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 97318390292645) (lf 134699570102284) (lf 97318390292645) (lf 97318390292645)) (node (lf 981897982156300482) (lf 6272631657866327261206) (lf 981897982156300482) (lf 981897982156300482)) (lf 16040943791)) (node (node (lf 31338296188951) (lf 6346382606463792283672) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550824099) (lf 1103496271069052996) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 127550328864800) (lf 14698586323) (lf 14698586323)) (lf 135255903944894))) (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 999903581552459926) (lf 1053947878001426484) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691405471) (lf 8560226073697495678984) (lf 106115691405471) (lf 106115691405471)) (lf 1818844)) (node (node (lf 918828891648401540) (lf 3227993) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879637129) (lf 128649974693960) (lf 11879637129) (lf 11879637129)) (node (lf 98531217785703672605851654) (lf 8781559983183671934988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9076870068535266394278)) (node (node (lf 46732801122309) (lf 136350984929287) (lf 46732801122309) (lf 46732801122309)) (node (lf 8707709976289488486540) (lf 134700509429786) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 1044917583901818902) (lf 114912724082829) (lf 114912724082829)) (lf 974899)) (node (node (lf 84122774184073) (lf 864791194214252568) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098981675319459988) (lf 1103509466953613406) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1098999269653364932) (lf 91265371144230) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3473723) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 1117009268034928694) (lf 11476967587) (lf 11476967587)) (node (lf 12953567420) (lf 8191020978444014092300) (lf 12953567420) (lf 12953567420)) (lf 15772442819)) (node (node (lf 1433735) (lf 3391845) (lf 1433735) (lf 1433735)) (node (lf 32438613270563) (lf 1117012568583127124) (lf 32438613270563) (lf 32438613270563)) (node (lf 57730333745223) (lf 855765297221861396) (lf 57730333745223) (lf 57730333745223)) (lf 1925227)) (node (node (lf 99516339626117) (lf 125357211287563) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819243183) (lf 1103478676869480486) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 891797393312579610) (lf 5436465227) (lf 5436465227)) (lf 2040053)) (node (node (lf 85232590957989897410068490) (lf 136349643096088) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989974220161190) (lf 5682272789415183171592) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106505241) (lf 1071953475720118320) (lf 48934106505241) (lf 48934106505241)) (lf 3277077))) (node (node (node (lf 9739988966106397196292) (lf 3227975) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056227) (lf 136351924797498) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 693631312187310092) (lf 14161633475) (lf 14161633475)) (lf 9003056068993060733092)) (node (node (lf 5436219409) (lf 3162479) (lf 5436219409) (lf 5436219409)) (node (lf 129205167055019) (lf 134699301470216) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 8560181044298291658772) (lf 1663051) (lf 1663051)) (lf 1071986469458493610)) (node (node (lf 84023517546408279848181766) (lf 136353132675083) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879686289) (lf 1103490772168654896) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 855768597501820954) (lf 16040714443) (lf 16040714443)) (lf 16712106216)) (node (node (lf 15944730714125) (lf 1026906483658915868) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834533905444192282) (lf 7305604282303086018568) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245066907) (lf 891820484265033796) (lf 122610245066907) (lf 122610245066907)) (lf 3375389)))) (node (node (node (node (lf 286739) (lf 3195179) (lf 286739) (lf 286739)) (node (lf 2080595991) (lf 1117009267363840044) (lf 2080595991) (lf 2080595991)) (node (lf 7084401006900703232156) (lf 891787497708126216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 12913148743045081579550)) (node (node (lf 81000833945388945089052676) (lf 3342673) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120685952352403462) (lf 136354073149530) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276964839618) (lf 8560081960708442816524) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 131407277777063)) (node (node (lf 12013756563) (lf 105563317010439) (lf 12013756563) (lf 12013756563)) (node (lf 95119232770189) (lf 1103509461450686476) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053962173398212802) (lf 8560027923010472411158) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 909417)) (node (node (lf 48932092846103) (lf 702645109585575960) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339638579237) (lf 1103496271203270726) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569875) (lf 8560054952304818077732) (lf 14698569875) (lf 14698569875)) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3473717) (lf 1409359877) (lf 1409359877)) (node (lf 10625473221738958618640) (lf 1117009267900710964) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12953575599) (lf 666609712812425228) (lf 12953575599) (lf 12953575599)) (lf 1859683)) (node (node (lf 385041) (lf 3359067) (lf 385041) (lf 385041)) (node (lf 15637815461) (lf 136354743484488) (lf 15637815461) (lf 15637815461)) (node (lf 113263053914246) (lf 675621311724306452) (lf 113263053914246) (lf 113263053914246)) (lf 9076870067985174806694)) (node (node (lf 86321931657363) (lf 136351521865735) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 134701583253536) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323589) (lf 8560145016600784257046) (lf 130306155323589) (lf 130306155323589)) (lf 1666396739890462770)) (node (node (lf 10268885128) (lf 105563317518360) (lf 10268885128) (lf 10268885128)) (node (lf 31339772698647) (lf 630578716770140168) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653250196) (lf 7453340380972290916390) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3244351) (lf 13221666949) (lf 13221666949)) (node (lf 12013854883) (lf 1117019163639726134) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 675616912067182604) (lf 1597507) (lf 1597507)) (lf 57731139018789)) (node (node (lf 1695919) (lf 3539301) (lf 1695919) (lf 1695919)) (node (lf 90067113590792198824411146) (lf 136354072313942) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 747678905762365460) (lf 57729796874309) (lf 57729796874309)) (lf 1630363545429098538)) (node (node (lf 6641530511650192507012) (lf 16644571271) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 1103496269055787046) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 738675007189975066) (lf 5302214727) (lf 5302214727)) (lf 2023543)) (node (node (lf 120407060603027) (lf 1117018062114816024) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 6493929528659879837704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549287205720621080) (lf 936856480001851448) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3227927))) (node (node (node (lf 9740205143287027277830) (lf 3375433) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125906229436579) (lf 1117021362931449914) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 693631314334793740) (lf 46734412161093) (lf 46734412161093)) (lf 61029942616135)) (node (node (lf 11879456905) (lf 3457393) (lf 11879456905) (lf 11879456905)) (node (lf 1053944579064430763) (lf 1103478674856214536) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 99739700883462732043010058) (lf 6125012669280108625942) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906726093)) (node (node (lf 100615985504407) (lf 126450683002891) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466419) (lf 1103512762401538096) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 8781541976481743814682) (lf 1712209) (lf 1712209)) (lf 1941725)) (node (node (lf 86322065875085) (lf 136349911531548) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 74770549047304) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 8781560013969997512772) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 1204357) (lf 1204357)) (node (lf 6375596055) (lf 1117019162968637484) (lf 6375596055) (lf 6375596055)) (node (lf 11732412989545260630046) (lf 7305793433487435923464) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14967070927)) (node (node (lf 112710479126669) (lf 3473749) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282355879) (lf 981896874993221704) (lf 12282355879) (lf 12282355879)) (node (lf 8412670172895966150788) (lf 1071933684510556172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407143526599)) (node (node (lf 46731190509587) (lf 136349643497496) (lf 46731190509587) (lf 46731190509587)) (node (lf 130304007577765) (lf 1103489670777962516) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 6494019608349008805910) (lf 42336231399437) (lf 42336231399437)) (lf 909361)) (node (node (lf 31337759285257) (lf 8412417942723020161048) (lf 31337759285257) (lf 31337759285257)) (node (lf 1387137825643986964) (lf 1103496271471706186) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522516036) (lf 90165859516452) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 1297054836503805968) (lf 1117019163505508404) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819325111) (lf 6493920523659648335884) (lf 12819325111) (lf 12819325111)) (lf 6913024067)) (node (node (lf 385055) (lf 3490139) (lf 385055) (lf 385055)) (node (lf 127555161342116) (lf 1117009269511323724) (lf 127555161342116) (lf 127555161342116)) (node (lf 1035941177349128326) (lf 8191029990041315360788) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7047274569)) (node (node (lf 117108525670547) (lf 1035927976698888203) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 134705744511008) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 7453376400973216923670) (lf 130305886822541) (lf 130305886822541)) (lf 2007219)) (node (node (lf 50029859676187) (lf 954846689523990552) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015642841255) (lf 5682263782215928414216) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641470535) (lf 792726998811541546) (lf 52232641470535) (lf 52232641470535)) (lf 3244303))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 8338730055520019054755) (lf 954865381221662778) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6644392003) (lf 6493929530858903093260) (lf 6644392003) (lf 6644392003)) (lf 1603338648727093284)) (node (node (lf 2214731789) (lf 3457383) (lf 2214731789) (lf 2214731789)) (node (lf 96218878664867) (lf 1117018066544001114) (lf 96218878664867) (lf 96218878664867)) (node (lf 57729259970569) (lf 8560054943508725055508) (lf 57729259970569) (lf 57729259970569)) (lf 131407546245291)) (node (node (lf 7822230220957683957892) (lf 116553870278663) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 134701583368234) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 7305676349792728727578) (lf 7449731143) (lf 7449731143)) (lf 2040055)) (node (node (lf 837756402579759250) (lf 810733699665920028) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 171527639580696) (lf 8559964864919107715080) (lf 171527639580696) (lf 171527639580696)) (node (lf 1558297154224275482) (lf 108857557303352) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408153))) (node (node (node (lf 106507) (lf 3195211) (lf 106507) (lf 106507)) (node (lf 12148056197) (lf 119859653066824) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 891789696731185164) (lf 55531042086981) (lf 55531042086981)) (lf 56631493189671)) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 26941055131685) (lf 1103490769484300296) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813212455107) (lf 7305604289999667413014) (lf 113813212455107) (lf 113813212455107)) (lf 15906480301)) (node (node (lf 819742003801809030) (lf 136354072313863) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3959873587) (lf 134704133701688) (lf 3959873587) (lf 3959873587)) (node (lf 14027432081) (lf 91263223513120) (lf 14027432081) (lf 14027432081)) (lf 16577847519)) (node (node (lf 103914386137229) (lf 1117019161894895644) (lf 103914386137229) (lf 103914386137229)) (node (lf 846779546229620890) (lf 6493992579054663139336) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810651) (lf 8560289157077627813956) (lf 1810651) (lf 1810651)) (lf 3277089))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 155653) (lf 155653)) (node (lf 990895282651873420) (lf 954868685662224428) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685107357) (lf 7305676339897124077576) (lf 12685107357) (lf 12685107357)) (node (lf 1810637) (lf 1044949469739286608) (lf 1810637) (lf 1810637))) (node (node (lf 42333143965709) (lf 3440973) (lf 42333143965709) (lf 42333143965709)) (node (lf 125906229436549) (lf 116561118150740) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289283) (lf 7231889365801174908940) (lf 117111747289283) (lf 117111747289283)) (lf 108203214782563847118798886)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 1351106279510458380) (lf 1103512759717183496) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129207314784459) (lf 891795194289324054) (lf 129207314784459) (lf 129207314784459)) (lf 16040943847)) (node (node (lf 31337759301653) (lf 136354877988966) (lf 31337759301653) (lf 31337759301653)) (node (lf 12550856883) (lf 1103509464806129726) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 891817184522125344) (lf 6107619411) (lf 6107619411)) (lf 16510730430))) (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 12819095703) (lf 954868686199095348) (lf 12819095703) (lf 12819095703)) (node (lf 11732412989545260630046) (lf 891787498916200456) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14967070879)) (node (node (lf 112711552966797) (lf 3424599) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879637157) (lf 136353669611592) (lf 11879637157) (lf 11879637157)) (node (lf 56630687883331) (lf 8560181039900245147660) (lf 56630687883331) (lf 56630687883331)) (lf 131407143297191)) (node (node (lf 29139004465157) (lf 94562832187403) (lf 29139004465157) (lf 29139004465157)) (node (lf 6936768500368374268044) (lf 134700241190934) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1495239061920055308) (lf 909809593067438102) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 663601)) (node (node (lf 48932092846089) (lf 864790094702608408) (lf 48932092846089) (lf 48932092846089)) (node (lf 1098981675319574676) (lf 1103512764549021776) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510330785941) (lf 891803990382542886) (lf 121510330785941) (lf 121510330785941)) (lf 3260681))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (node (lf 3422871587) (lf 136352328237110) (lf 3422871587) (lf 3422871587)) (node (lf 7084410014100092207262) (lf 7453151215494289850380) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15772475619)) (node (node (lf 1302673) (lf 3342687) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 1117021364139409484) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 693635712381304852) (lf 48933703852103) (lf 48933703852103)) (lf 16712016103)) (node (node (lf 99516071190661) (lf 116561118552148) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449600047) (lf 1103496268921569316) (lf 7449600047) (lf 7449600047)) (node (lf 8707854107422429315212) (lf 1044917583902081046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1859763)) (node (node (lf 50031738707987) (lf 8634031073187070640152) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802505322647) (lf 7674512142180183867400) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215052822) (lf 1044928579018358826) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178773))) (node (node (node (lf 1630343) (lf 3342661) (lf 1630343) (lf 1630343)) (node (lf 10773132750418740527108) (lf 136351924682810) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624729795) (lf 8559964867118130970636) (lf 13624729795) (lf 13624729795)) (lf 130307497435301)) (node (node (lf 5435957257) (lf 3457387) (lf 5435957257) (lf 5435957257)) (node (lf 129205167038635) (lf 1117021365884239974) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877828) (lf 8560172037099036901396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 129207851638955)) (node (node (lf 84022336846697872777953286) (lf 981896874993221643) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783085) (lf 1103509463463952426) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730831) (lf 891797393312776218) (lf 16040730831) (lf 16040730831)) (lf 16577781943)) (node (node (lf 1286173) (lf 105563585839132) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 6493947543058389352456) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350171) (lf 1071984262045827128) (lf 122610379350171) (lf 122610379350171)) (lf 3277083)))) (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 2214846487) (lf 1035922479140896812) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 7453277314084833198088) (lf 12685058221) (lf 12685058221)) (lf 14832738461)) (node (node (lf 42334217674757) (lf 3178833) (lf 42334217674757) (lf 42334217674757)) (node (lf 10847144907794593103878) (lf 119859653066838) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 7453277316283856453644) (lf 117111747289221) (lf 117111747289221)) (lf 128108608643239)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 103915728511147) (lf 1103490769752735756) (lf 103915728511147) (lf 103915728511147)) (node (lf 1053955576194228418) (lf 6493992586751244533782) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 16040911055)) (node (node (lf 48930482233367) (lf 6641530511643681980440) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550824083) (lf 134703328460868) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 747687701855387684) (lf 14295916739) (lf 14295916739)) (lf 3162371))) (node (node (node (lf 873787397950718084) (lf 3375413) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 18144022470681) (lf 136352328220724) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575611) (lf 1044909887320686600) (lf 12953575611) (lf 12953575611)) (lf 14899970256)) (node (node (lf 918828892453732493) (lf 3277145) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15637815463) (lf 16643702856) (lf 15637815463) (lf 15637815463)) (node (lf 98531217821732469624815622) (lf 1044912086343942156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8781695141208057757862)) (node (node (lf 83417800140907063963435012) (lf 136350985674796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709974640019669132) (lf 1103489671180615706) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849541) (lf 7305766419586253045782) (lf 121509793849541) (lf 121509793849541)) (lf 811091)) (node (node (lf 84122707067016) (lf 1116992773347000344) (lf 84122707067016) (lf 84122707067016)) (node (lf 1499191) (lf 1103512766159634536) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 999890383050047526) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3506491) (lf 11074117765) (lf 11074117765)) (node (lf 12013838499) (lf 136351656362038) (lf 12013838499) (lf 12013838499)) (node (lf 106115624304816) (lf 8559955859918876213260) (lf 106115624304816) (lf 106115624304816)) (lf 15772442787)) (node (node (lf 1695879) (lf 3424613) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 1117018066141347924) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964745) (lf 882786895388737556) (lf 48933166964745) (lf 48933166964745)) (lf 61030076604459)) (node (node (lf 117108525670533) (lf 126456722931723) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040468655) (lf 134701314932774) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 84668301180954) (lf 5436465223) (lf 5436465223)) (lf 2007269)) (node (node (lf 102815008792731) (lf 8486484142194890063896) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107989974220161174) (lf 675614713043927048) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48933972287513) (lf 909831583300042808) (lf 48933972287513) (lf 48933972287513)) (lf 3326229))) (node (node (node (lf 79791760533807327459983364) (lf 3260743) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369281699) (lf 1117012566838296634) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 7010456379322219577356) (lf 15235375299) (lf 15235375299)) (lf 9003074083391570215076)) (node (node (lf 9731940489) (lf 3285391) (lf 9731940489) (lf 9731940489)) (node (lf 129205167022243) (lf 1103472077786349576) (lf 129205167022243) (lf 129205167022243)) (node (lf 50033081294923) (lf 7674755343157132083220) (lf 50033081294923) (lf 50033081294923)) (lf 1062978719843958954)) (node (node (lf 84023517546408279781031942) (lf 1035944469373550603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751766673) (lf 1103496269726875696) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972615) (lf 8560172040397571784730) (lf 14966972615) (lf 14966972615)) (lf 2007277)) (node (node (lf 18143888187405) (lf 136349911416860) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559979) (lf 7453178234893030866952) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 8560181070686570725444) (lf 122610245001371) (lf 122610245001371)) (lf 3440925)))) (node (node (node (node (lf 548883) (lf 3309867) (lf 548883) (lf 548883)) (node (lf 4228112411) (lf 136350985273388) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 936823494652919816) (lf 1564735) (lf 1564735)) (lf 1576312102422429726)) (node (node (lf 81000834017446539126980612) (lf 3375445) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745419427) (lf 136354744238180) (lf 11745419427) (lf 11745419427)) (node (lf 954875284410613892) (lf 855760899175546892) (lf 954875284410613892) (lf 954875284410613892)) (lf 135805324288199)) (node (node (lf 14161240211) (lf 105563317010443) (lf 14161240211) (lf 14161240211)) (node (lf 103915460059277) (lf 1103466581033435156) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 747680005273993238) (lf 1679437) (lf 1679437)) (lf 7449944145)) (node (node (lf 18143619751945) (lf 7822122132363240767512) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339638464533) (lf 134703462678598) (lf 31339638464533) (lf 31339638464533)) (node (lf 981901281160872082) (lf 7305703376888051138596) (lf 981901281160872082) (lf 981901281160872082)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 3506485) (lf 2483101701) (lf 2483101701)) (node (lf 1297054836638056472) (lf 136351522144308) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 12953575583) (lf 6051198665889813790732) (lf 12953575583) (lf 12953575583)) (lf 6913040483)) (node (node (lf 647185) (lf 3391835) (lf 647185) (lf 647185)) (node (lf 15637717129) (lf 1053968763756265544) (lf 15637717129) (lf 15637717129)) (node (lf 1035941177349128326) (lf 7305586274501646270484) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1908841)) (node (node (lf 99516071190675) (lf 136351521865739) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 16442130464) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 7674728322658879438870) (lf 114912724033677) (lf 114912724033677)) (lf 2023669)) (node (node (lf 10268868744) (lf 1035933477612863512) (lf 10268868744) (lf 10268868744)) (node (lf 34638307581975) (lf 7231754255613330292744) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 855775194571587622) (lf 52232775721031) (lf 52232775721031)) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3277119) (lf 13221798021) (lf 13221798021)) (node (lf 15235080355) (lf 1117021362663014454) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 6051207673089068548108) (lf 4765294659) (lf 4765294659)) (lf 1603338648727339076)) (node (node (lf 927837191354318982) (lf 3359079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90068884478223274941366282) (lf 136354743484502) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 6494019607249497178132) (lf 44535120437257) (lf 44535120437257)) (lf 1630363545428901930)) (node (node (lf 7822122132367603810436) (lf 16644571147) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 134701315194918) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 6272640667264605274138) (lf 6375989323) (lf 6375989323)) (lf 7986798679)) (node (node (lf 120409073885339) (lf 1117019161626460184) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772813337) (lf 675614714654539784) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 107758045659192) (lf 1794139) (lf 1794139)) (lf 3277079))) (node (node (node (lf 10268778629) (lf 3408201) (lf 10268778629) (lf 10268778629)) (node (lf 12148121765) (lf 112163071557704) (lf 12148121765) (lf 12148121765)) (node (lf 55530505183301) (lf 8559982881516640485388) (lf 55530505183301) (lf 55530505183301)) (lf 61029942616103)) (node (node (lf 14026940553) (lf 3482023) (lf 14026940553) (lf 14026940553)) (node (lf 1053944578930204834) (lf 134699301666824) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99740291179273090748661770) (lf 6272586621870053474326) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906726061)) (node (node (lf 6715326495144419672198) (lf 1026940568519524363) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421747) (lf 134703328297016) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 8560199061995336056858) (lf 5436448841) (lf 5436448841)) (lf 1941693)) (node (node (lf 103914386186389) (lf 8486484144393913319452) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221098) (lf 891787497707929608) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253801626) (lf 936856480538820676) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1335429) (lf 1335429)) (node (lf 6375858207) (lf 1117021361991925804) (lf 6375858207) (lf 6375858207)) (node (lf 1432179320012849198) (lf 7674728314962298044424) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 1827035)) (node (node (lf 112711552868493) (lf 3490133) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503581351) (lf 136353132675144) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276964839556) (lf 7305766414088694906892) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131407143526567)) (node (node (lf 46732801122323) (lf 1035913683047514123) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915728511117) (lf 1103490770289606676) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 7453250300183650320406) (lf 44535388872717) (lf 44535388872717)) (lf 7449747505)) (node (node (lf 48929945329673) (lf 8633778871607937433624) (lf 48929945329673) (lf 48929945329673)) (node (lf 1387139475112755220) (lf 134703731114058) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522515988) (lf 765703199876530214) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 1335331) (lf 1117021362528796724) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 666609714423037964) (lf 12819325103) (lf 12819325103)) (lf 15504023779)) (node (node (lf 647199) (lf 3539291) (lf 647199) (lf 647199)) (node (lf 1044931881714614408) (lf 136353132757068) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120453701) (lf 693635710233821204) (lf 44535120453701) (lf 44535120453701)) (lf 7047258185)) (node (node (lf 117110136283283) (lf 136351656099851) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 1103478676735262756) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898132676) (lf 891795195497594902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023651)) (node (node (lf 32437539397651) (lf 1026904284635660312) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642841239) (lf 666607513789169672) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 8560081977201117233194) (lf 52232641372183) (lf 52232641372183)) (lf 3260687))) (node (node (node (lf 581639) (lf 3178821) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 981886979388538938) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 675616913677795340) (lf 13356277955) (lf 13356277955)) (lf 128108474425541)) (node (node (lf 3288473613) (lf 3342697) (lf 3288473613) (lf 3288473613)) (node (lf 102816082665643) (lf 1117019166055645274) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333810761) (lf 8781415872393642328084) (lf 57730333810761) (lf 57730333810761)) (lf 130307900137643)) (node (node (lf 7822230220957885309060) (lf 126450682888203) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719405) (lf 1103489672254357546) (lf 3288719405) (lf 3288719405)) (node (lf 7449862223) (lf 765696604954247194) (lf 7449862223) (lf 7449862223)) (lf 16712130791)) (node (node (lf 981871590655615122) (lf 1116991674103791644) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 8781325793804024987656) (lf 1531963) (lf 1531963)) (node (lf 1558297154224209946) (lf 1044943972181000248) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490073))) (node (node (node (lf 221195) (lf 3244363) (lf 221195) (lf 221195)) (node (lf 15369412773) (lf 125357211287624) (lf 15369412773) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 76971719786508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 65428391780423)) (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (node (lf 26941055131661) (lf 1103492968507588616) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 693636811892932630) (lf 120410416455883) (lf 120410416455883)) (lf 1067481769849749676)) (node (node (lf 819742003734659206) (lf 136354072313867) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282405043) (lf 16442392632) (lf 12282405043) (lf 12282405043)) (node (lf 114912791199888) (lf 1071947978161569824) (lf 114912791199888) (lf 114912791199888)) (lf 16577847487)) (node (node (lf 121506572181645) (lf 1117021360918183964) (lf 121506572181645) (lf 121506572181645)) (node (lf 855786745484361882) (lf 6494001586253917896712) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853205) (lf 8781695121958818873412) (lf 14832853205) (lf 14832853205)) (lf 3293473))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 286725) (lf 286725)) (node (lf 990895282651824268) (lf 981890283426496556) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559221) (lf 765686709349597192) (lf 12953559221) (lf 12953559221)) (lf 1810589)) (node (node (lf 42334217707533) (lf 3457357) (lf 42334217707533) (lf 42334217707533)) (node (lf 8412526040113556504708) (lf 981901279884951636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 7453250294686092181516) (lf 125907840311491) (lf 125907840311491)) (lf 108203214782563847118569510)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 1351104630041640972) (lf 1103463281961631756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206509461699) (lf 82469277925398) (lf 129206509461699) (lf 129206509461699)) (lf 131407411994831)) (node (node (lf 48929945346069) (lf 136354877718539) (lf 48929945346069) (lf 48929945346069)) (node (lf 12282388643) (lf 1103490773510832196) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 1044942872669356064) (lf 6107586627) (lf 6107586627)) (lf 16510599358))) (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 14966579351) (lf 981890283963367476) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405495) (lf 8560181037701221892104) (lf 106115691405495) (lf 106115691405495)) (lf 14967087313)) (node (node (lf 774704907479523460) (lf 3473751) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11208532105) (lf 119852807929928) (lf 11208532105) (lf 11208532105)) (node (lf 56630687948871) (lf 7674755338759085572108) (lf 56630687948871) (lf 56630687948871)) (lf 135805189808295)) (node (node (lf 46731190509573) (lf 981879282806915083) (lf 46731190509573) (lf 46731190509573)) (node (lf 8707709976289488486564) (lf 1103489670912180246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 936831191234314262) (lf 114912724082885) (lf 114912724082885)) (lf 1657385142991847472)) (node (node (lf 84628054252200188107210772) (lf 810731500642664472) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1098977826827436180) (lf 134705744511064) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 117112149942421) (lf 909818389160460326) (lf 117112149942421) (lf 117112149942421)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 6644097059) (lf 136351656247350) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421873) (lf 7674512144379207122956) (lf 106115691421873) (lf 106115691421873)) (lf 15504007363)) (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 25841543503907) (lf 1053958868151484500) (lf 25841543503907) (lf 25841543503907)) (node (lf 57729796874311) (lf 8191048004439824875540) (lf 57729796874311) (lf 57729796874311)) (lf 16712016101)) (node (node (lf 117108257235077) (lf 12886007894) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702699) (lf 134701180977188) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898083468) (lf 855768595756744730) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1728691)) (node (node (lf 85231410240267290920763402) (lf 1117009266021662744) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 666607517547266056) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 96762929283120) (lf 48934106603593) (lf 48934106603593)) (lf 3195157))) (node (node (node (lf 1122313) (lf 3162439) (lf 1122313) (lf 1122313)) (node (lf 10773348923200854310916) (lf 1117004870256787514) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161600707) (lf 693631310576697356) (lf 14161600707) (lf 14161600707)) (lf 9003074085041039229124)) (node (node (lf 3288604689) (lf 3506539) (lf 3288604689) (lf 3288604689)) (node (lf 102816082649251) (lf 1103458883646619656) (lf 102816082649251) (lf 102816082649251)) (node (lf 99135754527527676485877768) (lf 7453376399873705295892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1071986469458690250)) (node (node (lf 84023517438318590189256710) (lf 1026932871938015243) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460911) (lf 134701986021424) (lf 12953460911) (lf 12953460911)) (node (lf 13893198023) (lf 84668301377562) (lf 13893198023) (lf 13893198023)) (lf 16712122612)) (node (node (lf 18143888236565) (lf 136352328024092) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814563866) (lf 693629113164054536) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 121510733373595) (lf 8560172060188781084734) (lf 121510733373595) (lf 121510733373595)) (lf 3293467)))) (node (node (node (node (lf 286731) (lf 3326247) (lf 286731) (lf 286731)) (node (lf 4228128799) (lf 136350985158700) (lf 4228128799) (lf 4228128799)) (node (lf 12685058205) (lf 855758700152291336) (lf 12685058205) (lf 12685058205)) (lf 1826911)) (node (node (lf 42334217805837) (lf 3211601) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144912192639614982) (lf 16644571222) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840311429) (lf 7674638245168773726220) (lf 125907840311429) (lf 125907840311429)) (lf 135805726957799)) (node (node (lf 12013723795) (lf 126452897726475) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292621) (lf 1103496267310956556) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053962173398221003) (lf 738672806019235862) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16040911023)) (node (node (lf 31337759301641) (lf 6862891440528599253016) (lf 31337759301641) (lf 31337759301641)) (node (lf 6863008549520194945170) (lf 1103509465208782916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 7305676355290286866468) (lf 14295916691) (lf 14295916691)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 18143888220177) (lf 136351522029620) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691372719) (lf 5534689831825006821388) (lf 106115691372719) (lf 106115691372719)) (lf 1818832)) (node (node (lf 918828892453707908) (lf 3293529) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15637733513) (lf 1026940568519524424) (lf 15637733513) (lf 15637733513)) (node (lf 98531217821735768226848774) (lf 5682272796012252938260) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9076843046387410583718)) (node (node (lf 83418980732527781374738436) (lf 136350984929291) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488437388) (lf 1103509462390210586) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 7453340372176197894166) (lf 112713566560397) (lf 112713566560397)) (lf 811059)) (node (node (lf 10268885140) (lf 1116994972370288664) (lf 10268885140) (lf 10268885140)) (node (lf 34638441930791) (lf 5460866824533992112136) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098995421161226388) (lf 1044926379994841126) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3522875) (lf 13221601413) (lf 13221601413)) (node (lf 15235063971) (lf 1117012566569861174) (lf 15235063971) (lf 15235063971)) (node (lf 12953567408) (lf 8781316788803793485836) (lf 12953567408) (lf 12953567408)) (lf 8634112179769926238370)) (node (node (lf 1433759) (lf 3457381) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 1117019165652992084) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259986953) (lf 891794094777696276) (lf 57729259986953) (lf 57729259986953)) (lf 58830516477995)) (node (node (lf 117110136348821) (lf 128655746457706) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 1103489671985922086) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 1044919782924877850) (lf 6376005711) (lf 6376005711)) (lf 2007253)) (node (node (lf 120407194837147) (lf 1117012564556595224) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107986125593821334) (lf 6124994647185017716744) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691760790363645214744) (lf 104459510726712) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162391))) (node (node (node (lf 9740205138888510980100) (lf 3293511) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 99517413499043) (lf 1117018064396517434) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 7231817308207136849932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9003074085041038983332)) (node (node (lf 11879456909) (lf 3309935) (lf 11879456909) (lf 11879456909)) (node (lf 837765199746654370) (lf 1103473177297993736) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 50032947060803) (lf 1044916484390453268) (lf 50032947060803) (lf 50032947060803)) (lf 1071985919098699946)) (node (node (lf 87421443301523) (lf 1053958868151468043) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953460881) (lf 134701986283568) (lf 12953460881) (lf 12953460881)) (node (lf 16040714439) (lf 891797394520850458) (lf 16040714439) (lf 16040714439)) (lf 2007261)) (node (node (lf 1279039888305635348) (lf 1117004868243521564) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911276715) (lf 693629115311538184) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 7674755369545411149892) (lf 120410684874907) (lf 120410684874907)) (lf 3473693)))) (node (node (node (node (lf 548899) (lf 3326251) (lf 548899) (lf 548899)) (node (lf 6375596059) (lf 1117012565898772524) (lf 6375596059) (lf 6375596059)) (node (lf 34638576148527) (lf 74772696727560) (lf 34638576148527) (lf 34638576148527)) (lf 1576312102153994270)) (node (node (lf 95117487743109) (lf 3391829) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282290339) (lf 136354878455910) (lf 12282290339) (lf 12282290339)) (node (lf 1026932878448541828) (lf 891789696731381772) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 135805324288167)) (node (node (lf 7748434236364146507923) (lf 83571943997464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130303739125901) (lf 1103475377126588436) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 7453232285785140805654) (lf 44535388921925) (lf 44535388921925)) (lf 7449944113)) (node (node (lf 31338296188949) (lf 702645110525100056) (lf 31338296188949) (lf 31338296188949)) (node (lf 1387139475112869924) (lf 1103509465343000646) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1744981) (lf 792723700276658212) (lf 1744981) (lf 1744981)) (lf 3260675))) (node (node (node (lf 4630585349) (lf 3522869) (lf 4630585349) (lf 4630585349)) (node (lf 1297054836638056464) (lf 1117012566435643444) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 105015911309487) (lf 6124985642184786214924) (lf 105015911309487) (lf 105015911309487)) (lf 7181475939)) (node (node (lf 385035) (lf 3440987) (lf 385035) (lf 385035)) (node (lf 15637815433) (lf 136354877718600) (lf 15637815433) (lf 15637815433)) (node (lf 126457193447558) (lf 7674521155976508391444) (lf 126457193447558) (lf 126457193447558)) (lf 7047274597)) (node (node (lf 117108257235091) (lf 105565331185718) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 134703328296992) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323533) (lf 882787996242837526) (lf 130306155323533) (lf 130306155323533)) (lf 2007267)) (node (node (lf 1269787) (lf 136352327991320) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 7305541231908302716936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775720983) (lf 8560172046994641551398) (lf 52232775720983) (lf 52232775720983)) (lf 3162383))) (node (node (node (lf 73735) (lf 3309887) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 105565599105082) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 6124994649384040972300) (lf 5033730115) (lf 5033730115)) (lf 1603338648727339044)) (node (node (lf 1187857) (lf 3408231) (lf 1187857) (lf 1187857)) (node (lf 90068884532267570048622602) (lf 136354877718614) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57730333745221) (lf 7305676346494193844244) (lf 57730333745221) (lf 57730333745221)) (lf 1630361895557480490)) (node (node (lf 7822230220957885309074) (lf 112155286896647) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452263) (lf 1103509463195516966) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 747682204297248794) (lf 7449731147) (lf 7449731147)) (lf 7986798647)) (node (node (lf 120409073901723) (lf 1117021360649748504) (lf 120409073901723) (lf 120409073901723)) (node (lf 1405154423445291032) (lf 7674521149379438624776) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 52232909840411) (lf 1044942872669356088) (lf 52232909840411) (lf 52232909840411)) (lf 3293463))) (node (node (node (lf 10268844169) (lf 3457353) (lf 10268844169) (lf 10268844169)) (node (lf 11611185285) (lf 116561118134344) (lf 11611185285) (lf 11611185285)) (node (lf 42336097181701) (lf 855760899175350284) (lf 42336097181701) (lf 42336097181701)) (lf 57731273252903)) (node (node (lf 14027202705) (lf 3359091) (lf 14027202705) (lf 14027202705)) (node (lf 1053944579064422562) (lf 1103486371437723656) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99740291233317385855918090) (lf 693636809745448982) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 15906676941)) (node (node (lf 711652314142883974) (lf 1035947767908483083) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 134703462531128) (lf 3959857203) (lf 3959857203)) (node (lf 12396576851988690042896) (lf 8560226083593100328986) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1810621)) (node (node (lf 121506572230805) (lf 1117012564825030684) (lf 121506572230805) (lf 121506572230805)) (node (lf 855787295844221082) (lf 74772696530952) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 990912328639266970) (lf 8560226106682844512324) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211553)))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 1597573) (lf 1597573)) (node (lf 10671579287) (lf 1116992775226048564) (lf 10671579287) (lf 10671579287)) (node (lf 1432179320012849182) (lf 882780299661443080) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 1827023)) (node (node (lf 95118293049477) (lf 3539285) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503646887) (lf 981901273039798344) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 8560172032700990390284) (lf 1630279) (lf 1630279)) (lf 127008828350631)) (node (node (lf 29139004497941) (lf 136349911056391) (lf 29139004497941) (lf 29139004497941)) (node (lf 130304007577741) (lf 134700107235348) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920104516) (lf 7305703369191469744150) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 860241)) (node (node (lf 31338296188937) (lf 1116978479695626264) (lf 31338296188937) (lf 31338296188937)) (node (lf 103915996995733) (lf 1103509465611436106) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544182333624451366932) (lf 792724797640802342) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3227961) (lf 4630683653) (lf 4630683653)) (node (lf 2617548835) (lf 1116994974383554614) (lf 2617548835) (lf 2617548835)) (node (lf 12819325087) (lf 7010429357724455305228) (lf 12819325087) (lf 12819325087)) (lf 15772459235)) (node (node (lf 647215) (lf 3211615) (lf 647215) (lf 647215)) (node (lf 127554490237064) (lf 1117012568046256204) (lf 127554490237064) (lf 127554490237064)) (node (lf 48933166964805) (lf 7010456383720266088468) (lf 48933166964805) (lf 48933166964805)) (lf 1621353597059760200)) (node (node (lf 86321931657349) (lf 1026922976333217803) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468971) (lf 134701180715044) (lf 7449468971) (lf 7449468971)) (node (lf 8117504253868195217548) (lf 8560181045397803286550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023635)) (node (node (lf 50029725442067) (lf 1053925882802536472) (lf 50029725442067) (lf 50029725442067)) (node (lf 100617327796375) (lf 666607515399782408) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 909820588183715882) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293455))) (node (node (node (lf 1122439) (lf 3195205) (lf 1122439) (lf 1122439)) (node (lf 29140078338083) (lf 1026922976333332538) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 7010438364923710062604) (lf 13624713411) (lf 13624713411)) (lf 128108474425509)) (node (node (lf 5435957261) (lf 3359083) (lf 5435957261) (lf 5435957261)) (node (lf 129204361732267) (lf 1117021365078933594) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852041) (lf 936830091722686484) (lf 48933703852041) (lf 48933703852041)) (lf 131407411962059)) (node (node (lf 1237015) (lf 128649974579211) (lf 1237015) (lf 1237015)) (node (lf 3288702993) (lf 1103490771766001706) (lf 3288702993) (lf 3288702993)) (node (lf 14027448523) (lf 7305703371390492999706) (lf 14027448523) (lf 14027448523)) (lf 16712130743)) (node (node (lf 981886983952629915) (lf 1116992773615435804) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638576050203) (lf 693629111553441800) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 1071965570347876408) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162395))) (node (node (node (lf 352267) (lf 3342667) (lf 352267) (lf 352267)) (node (lf 15369281669) (lf 126456722931784) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 738667310608580620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61029808136231)) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (node (lf 24741897609229) (lf 1103496267042521096) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509478091) (lf 8559982887014198624278) (lf 129206509478091) (lf 129206509478091)) (lf 1957999)) (node (node (lf 1253401) (lf 1053967664244621323) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 134705744511032) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 909820588183601184) (lf 1728595) (lf 1728595)) (lf 16577716415)) (node (node (lf 846763051944411276) (lf 1116991675177533484) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559227) (lf 747672308692598792) (lf 12953559227) (lf 12953559227)) (node (lf 14832853197) (lf 936857580050448454) (lf 14832853197) (lf 14832853197)) (lf 3195173))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 548869) (lf 548869)) (node (lf 1302559) (lf 136352328155180) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 8560054936911655288840) (lf 12953559213) (lf 12953559213)) (lf 14832804045)) (node (node (lf 24740957888517) (lf 3490125) (lf 24740957888517) (lf 24740957888517)) (node (lf 1368103) (lf 1035944475413495892) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 765688908372852748) (lf 125908377182403) (lf 125908377182403)) (lf 131407277777123)) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 1351106279510409228) (lf 1103475376589717516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129207314768067) (lf 6125057705276382412822) (lf 129207314768067) (lf 129207314768067)) (lf 16040943823)) (node (node (lf 18143619768329) (lf 136355146186763) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388627) (lf 1103492972534120516) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 108857557303328) (lf 6107586579) (lf 6107586579)) (lf 15973728446))) (node (node (node (lf 1597587) (lf 3260721) (lf 1597587) (lf 1597587)) (node (lf 14966841503) (lf 1035933479491911732) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405487) (lf 936823495189987336) (lf 106115691405487) (lf 106115691405487)) (lf 14899970256)) (node (node (lf 918820095555379332) (lf 3178841) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15637733541) (lf 125351037157448) (lf 15637733541) (lf 15637733541)) (node (lf 98530627489893313900199942) (lf 8560199054298754662412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9076870068535266394310)) (node (node (lf 46732801187861) (lf 1026915279751708683) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707655931444491223180) (lf 1103509462121775126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323595) (lf 82469278122006) (lf 130306155323595) (lf 130306155323595)) (lf 974931)) (node (node (lf 84628054252196339615170568) (lf 1116991673835356184) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9002857884217955877012) (lf 134706147213400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 936839987327336486) (lf 121510330671253) (lf 121510330671253)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3440955) (lf 13221568645) (lf 13221568645)) (node (lf 11208532131) (lf 1117004869988352054) (lf 11208532131) (lf 11208532131)) (node (lf 106115624304816) (lf 666609716570521612) (lf 106115624304816) (lf 106115624304816)) (lf 15504007331)) (node (node (lf 1695889) (lf 3375461) (lf 1695889) (lf 1695889)) (node (lf 32438747504683) (lf 136353669627988) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453641) (lf 81367618813972) (lf 44535120453641) (lf 44535120453641)) (lf 136355080093924)) (node (node (lf 117110136316053) (lf 119859653435482) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 1103509463061299236) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 882790193923620890) (lf 1695823) (lf 1695823)) (lf 1108019663920054450)) (node (node (lf 85232590831888008332066826) (lf 1053925882802651160) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855784546461073558) (lf 8559955857719852957704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106603545) (lf 7453367408067613327408) (lf 48934106603545) (lf 48934106603545)) (lf 3227925))) (node (node (node (lf 40133852209157) (lf 3211591) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611185315) (lf 1117009268303364154) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 6272586616372495335436) (lf 15235342531) (lf 15235342531)) (lf 9003074085041039229092)) (node (node (lf 5436088337) (lf 3539307) (lf 5436088337) (lf 5436088337)) (node (lf 129204361715875) (lf 1103464381204840456) (lf 129204361715875) (lf 129204361715875)) (node (lf 99135754527527676485861384) (lf 891794095985967124) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1071986469458690218)) (node (node (lf 84023517546404981246148614) (lf 1035940071326973963) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953460909) (lf 1103489672657010736) (lf 12953460909) (lf 12953460909)) (node (lf 14966972619) (lf 7305766421785276301338) (lf 14966972619) (lf 14966972619)) (lf 136905708437736)) (node (node (lf 18143888236557) (lf 954848888547246108) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 7010456377123196321800) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066955) (lf 7674737355146901635140) (lf 122610245066955) (lf 122610245066955)) (lf 3326235)))) (node (node (node (node (lf 548875) (lf 3162411) (lf 548875) (lf 548875)) (node (lf 6375612447) (lf 1117004869317263404) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 882780298319167496) (lf 12684992669) (lf 12684992669)) (lf 52232909938767)) (node (node (lf 80999653353768227677749252) (lf 3244369) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144912193109417990) (lf 1053962172457893978) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377182341) (lf 792710506137124876) (lf 125908377182341) (lf 125908377182341)) (lf 131407277777095)) (node (node (lf 14161207443) (lf 819738704125280280) (lf 14161207443) (lf 14161207443)) (node (lf 103915460059301) (lf 134699570364428) (lf 103915460059301) (lf 103915460059301)) (node (lf 1053962173263995074) (lf 7010501420816051503126) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1076488969238724782)) (node (node (lf 48929945346057) (lf 864776900562878488) (lf 48929945346057) (lf 48929945346057)) (node (lf 1482805) (lf 1103512763743715396) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 765702102512386084) (lf 14698569923) (lf 14698569923)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3424565) (lf 872488965) (lf 872488965)) (node (lf 10625473221738958618640) (lf 1117004869854134324) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12953575607) (lf 5682263784414951669772) (lf 12953575607) (lf 12953575607)) (lf 1802448)) (node (node (lf 253969) (lf 3342681) (lf 253969) (lf 253969)) (node (lf 11879620745) (lf 136354072313928) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768159698950) (lf 675621310113693716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076870068535266164902)) (node (node (lf 83418980840614172431630340) (lf 1035926877187244043) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1433647) (lf 134701314785312) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 855766398478565398) (lf 130305886871693) (lf 130305886871693)) (lf 679987)) (node (node (lf 84122707067016) (lf 105563317403672) (lf 84122707067016) (lf 84122707067016)) (node (lf 34638441930775) (lf 5682227753418909384712) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002017000365523092) (lf 1071947978161717286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260685))) (node (node (node (lf 11074183301) (lf 3162431) (lf 11074183301) (lf 11074183301)) (node (lf 11476983971) (lf 1117018064128081974) (lf 11476983971) (lf 11476983971)) (node (lf 12953551024) (lf 5682272791614206427148) (lf 12953551024) (lf 12953551024)) (lf 1876069)) (node (node (lf 1695903) (lf 3506533) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 1117021364676280404) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933703852101) (lf 81369766297620) (lf 48933703852101) (lf 48933703852101)) (lf 1630363545429098570)) (node (node (lf 117110136283269) (lf 16644571143) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226795) (lf 1103490771497566246) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 7305649328194964455450) (lf 7449747535) (lf 7449747535)) (lf 2007221)) (node (node (lf 102814874558611) (lf 8486529178191163850776) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220062870) (lf 6272568599774962565128) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1549287205854838808) (lf 891820483057057848) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3211543))) (node (node (node (lf 9740205143286557491204) (lf 3342663) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125905692565667) (lf 1117019163908161594) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 7305604284502109274124) (lf 1613893) (lf 1613893)) (lf 1892455)) (node (node (lf 14026940557) (lf 3408241) (lf 14026940557) (lf 14026940557)) (node (lf 1053937981860438178) (lf 1103475376321282056) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 58829979623499) (lf 8781695095570539806740) (lf 58829979623499) (lf 58829979623499)) (lf 15906726117)) (node (node (lf 100615582834835) (lf 136353669611531) (lf 100615582834835) (lf 100615582834835)) (node (lf 864788446912544912) (lf 1103509463866605616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040845519) (lf 8560181047596826542106) (lf 16040845519) (lf 16040845519)) (lf 2007229)) (node (node (lf 1279038238836817932) (lf 1117009266290098204) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 8559982879317617229832) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 8560199085085080240196) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228112407) (lf 1117018063456993324) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148511) (lf 1071931485487300616) (lf 34638576148511) (lf 34638576148511)) (lf 12913148743045081579550)) (node (node (lf 95118293082253) (lf 3424597) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503515811) (lf 136355146891370) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276495052932) (lf 76971719983116) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 128108608413863)) (node (node (lf 1220629) (lf 136349642588167) (lf 1220629) (lf 1220629)) (node (lf 97318390243469) (lf 134700106973204) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 747680007421476886) (lf 44535388921869) (lf 44535388921869)) (lf 909393)) (node (node (lf 48930482233365) (lf 8043483061248158040088) (lf 48930482233365) (lf 48930482233365)) (node (lf 1387139475112869908) (lf 1103512763877933126) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48933972254741) (lf 8560081973902582349860) (lf 48933972254741) (lf 48933972254741)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 1297054836638023696) (lf 1117018063993864244) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105015911309471) (lf 6272559594774731063308) (lf 105015911309471) (lf 105015911309471)) (lf 7181492323)) (node (node (lf 385031) (lf 3473755) (lf 385031) (lf 385031)) (node (lf 96768164659336) (lf 136355146186824) (lf 96768164659336) (lf 96768164659336)) (node (lf 126457663250566) (lf 675621313871790100) (lf 126457663250566) (lf 126457663250566)) (lf 57731273498697)) (node (node (lf 99516339626131) (lf 1035927978913873974) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 134703462531104) (lf 7449485359) (lf 7449485359)) (node (lf 121509793800333) (lf 8560172038198548529174) (lf 121509793800333) (lf 121509793800333)) (lf 2007251)) (node (node (lf 32437673631771) (lf 918817891968155672) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104703966975552176150) (lf 5534689829625983565832) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 1044926379995103270) (lf 48934106488855) (lf 48934106488855)) (lf 3211535))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 15235113123) (lf 136352328269882) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 6272568601973985820684) (lf 5033746499) (lf 5033746499)) (lf 1603336999258325028)) (node (node (lf 1140957193) (lf 3424615) (lf 1140957193) (lf 1140957193)) (node (lf 90068884532267569981440010) (lf 136355146186838) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166948361) (lf 7674611227969055965204) (lf 48933166948361) (lf 48933166948361)) (lf 131407546245323)) (node (node (lf 7822230218758660702340) (lf 112155286896651) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 1103512761730449446) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 7305658335394219212826) (lf 6375989319) (lf 6375989319)) (lf 7986667575)) (node (node (lf 120409073868947) (lf 1116987276057215004) (lf 120409073868947) (lf 120409073868947)) (node (lf 1405154423445291032) (lf 675614716802023432) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1558297154224275530) (lf 936857579513495608) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326231))) (node (node (node (lf 684626317392527492) (lf 3162443) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15369347237) (lf 12885606472) (lf 15369347237) (lf 15369347237)) (node (lf 55531042054213) (lf 882782497342226444) (lf 55531042054213) (lf 55531042054213)) (lf 61029808365607)) (node (node (lf 936845489248239752) (lf 3391859) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1417261) (lf 1103489669972656136) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 7010456384819777716246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15906676909)) (node (node (lf 819738705199775878) (lf 1053962166686400523) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3557187619) (lf 134703730999352) (lf 3557187619) (lf 3557187619)) (node (lf 14027448525) (lf 1044919782925336602) (lf 14027448525) (lf 14027448525)) (lf 134156258083004)) (node (node (lf 103914386186381) (lf 1117018062383251484) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844155546) (lf 6272631650169745866760) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999919527894007962) (lf 1044942872669519940) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244321)))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 1204359) (lf 1204359)) (node (lf 12819095707) (lf 1116994974249336884) (lf 12819095707) (lf 12819095707)) (node (lf 1432179320012783646) (lf 8560172030501967134728) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 1826975)) (node (node (lf 112710479093893) (lf 3359063) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005875298467) (lf 1026937269984591944) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630151028807) (lf 7453376395475658784780) (lf 56630151028807) (lf 56630151028807)) (lf 135805726941383)) (node (node (lf 46731190542357) (lf 136349911056395) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915460010125) (lf 1103509461987557396) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495239061920104460) (lf 792716003695263766) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 860209)) (node (node (lf 48930482233353) (lf 774702703623634968) (lf 48930482233353) (lf 48930482233353)) (node (lf 99517816152213) (lf 134704133767248) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 855775192826708006) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3277113) (lf 4630814725) (lf 4630814725)) (node (lf 2885984291) (lf 954868686333313078) (lf 2885984291) (lf 2885984291)) (node (lf 12819292335) (lf 7231790286609372577804) (lf 12819292335) (lf 12819292335)) (lf 15369789635)) (node (node (lf 81605370723245044590002182) (lf 3277151) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127555161342088) (lf 1117018065604477004) (lf 127555161342088) (lf 127555161342088)) (node (lf 57729259987013) (lf 7231817312605183361044) (lf 57729259987013) (lf 57729259987013)) (lf 136904835916005)) (node (node (lf 99516339658901) (lf 1035930175722176523) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 1103489671851704356) (lf 4228243495) (lf 4228243495)) (node (lf 8707800064226900869260) (lf 936831191771381782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023603)) (node (node (lf 50031738724379) (lf 136349642981400) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 7231790284410349322248) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 8560172049193664806954) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326223))) (node (node (node (lf 1237127) (lf 3227973) (lf 1237127) (lf 1237127)) (node (lf 29140078338053) (lf 1035930175722291258) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161584323) (lf 7305586270103599759372) (lf 14161584323) (lf 14161584323)) (lf 130307766132901)) (node (node (lf 2214731785) (lf 3391851) (lf 2214731785) (lf 2214731785)) (node (lf 102815948431523) (lf 1117019166726733924) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729796874249) (lf 81369766494228) (lf 57729796874249) (lf 57729796874249)) (lf 131407411962027)) (node (node (lf 30238650343447) (lf 16643588103) (lf 30238650343447) (lf 30238650343447)) (node (lf 1369121227842879504) (lf 1103496269324222506) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027448519) (lf 7453277323980437848090) (lf 14027448519) (lf 14027448519)) (lf 2023655)) (node (node (lf 981886983818403986) (lf 837755297430192156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 32439015923739) (lf 6051225685288554807304) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765570287405265141786) (lf 114355115524152) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195163))) (node (node (node (lf 614411) (lf 3375437) (lf 614411) (lf 614411)) (node (lf 125906229502117) (lf 16644571208) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 8560027917512914272268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 65427854647335)) (node (node (lf 1812127763) (lf 3539315) (lf 1812127763) (lf 1812127763)) (node (lf 26941055082509) (lf 134699301928968) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410282221763) (lf 765694402843901974) (lf 120410282221763) (lf 120410282221763)) (lf 7449960551)) (node (node (lf 18143619768341) (lf 136354743484427) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 134706147213368) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 108856349229088) (lf 5839167571) (lf 5839167571)) (lf 16040845503)) (node (node (lf 990878240020267148) (lf 1116992774689177644) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685107381) (lf 6494019600652427411464) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 8560226107782356140102) (lf 14832853149) (lf 14832853149)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p40188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c8619a882381ca0d7a408c82310213c3e37c853a9e0f084c02c83b31e1d12e603184b89d773b5c428485591822152405c33f00b2084c7838f208fcb1f94405480787623aea211c423100e24044284d159eca34541d78da49ecb0ecc1d68d2290fb215c43e47dd920a1f727b1c5630a813d8603c80db05fe00e40474eff9dfe0b5a7afc0471c491eee2b586b08517016414540bf8f7602fa7aec05907663b4a7adc0f51eb3157c0694f5781ea3d562b080d29007200c0494f5386ca034a783cf0710a11f2647587c89ea303bc1024f4f80fa3bd27a6c8650f393d2e3ef88669e931a0447b88d49e8f3c2c11b4f4588ae3caa769ced3017d3aa619c8ea89e8703d476a4f4190ce21e648388789dab0d1406947b580aa02fc3da89050f3a01b40028eac90d302fc76a81648f7302fc3da87b9120a24043ce886900d6001c2534f3b817e1ed43dc890512021e744348f3b094d3cfe030834701a53cf626985749e77001c0364f3987663aea79bc3b31de93cd601780929e4f03842a88f269e63152402a84571e613cce02a8f31898e12a23dfc7bf017d3cbe05f87b5120a1e740364f2d80aa061c0b24f2b8d9613da794c7a1111d3c9e266879380aa1e4a792c2f906bd3c360c38f0c9e471ed405f4ead9d5a0a2a47bc90911ee1cc278cc0551e313c861ee84189e3f1e8441240719d4601c278ec0df1e3701540384f19806601a278bc18701be0ccc75dc0551dbe230440582890022001475d4edf80aa1e943ea8ede9da73b4c147485391d6214a75ec0bf1d7a08da762c017017e3b143c748139182204a42fc90110bd21be42b886e8fcb23043f24803900602fa3dbc7b7017d3c5677c822e9e27015406b808f00d63c463d087ac9e1f03fc0b142d180fa0b42422c90910893c3602a80df041608bc0b18f0b9dae1fda3d8c81311821ec2776c0ed062e3bb2459c90911651ef63de80be912b242444a4f0986ea0e5a72ac37507c5203e4078e5506bd3c1e48088071d513c161ba83948f8b1f14483879e9e07158c069479781d61e5a779c3751de53c061698eff817e3b144084efd920a203a77dc901100d3be63fb87a192021e82778c0591de13bde0c3822e9deb015c05f8ed502d53bce1ca825307c5210e48588429de300c403447ab920e1eaa777c6551d631cc475888c69ddb012c0524eeb920e2042769ced3100d3b8e02c8ee29d9f02fc04888038f6a24143d44797808202923c6c80310161e343cb879d10da3b3a774c7b9017d1e4e05f87b50f721e343c9879d10d23b3e767806c9dcf24044344ee5901623044364ee384820a2a770c4570b7612ba3e8c05701c2063405f87b50f721e343c9879d0fa23b7e034800302c53b76047835f0f56208e48388229db715740694ed99daa02fa768ced1017d3b5e48087d09d4b03947524ed58fa23b4e48087b89da31eec725816290531e5c4144ecf800e12a23e6c9050f993b3602b803301be061c765c0691d4702fc751879c8fc723ac3f14eb79d6e200a764c21102c53b1e48288028fbf241c3ef4865920a2192762c9070f6d3b0e3f982309d830164144822f100624143f94ebf817e3af675187f28fa71f4c47588089d77058c0348eb98f9a3ade482879c9d6b1fd4759c9070f893ac648588f49d5f1e5c40548df9212237a756c80b017e1e5c3de4eab869e0bc2754c24105113a9e08581e09d4b0d7c05f88211d4724143da48f1809202923ccc79911e13a8613d8e5a9d1f15ac31342539d1e210a128c25104a61d1a74fc4091ce13a7603a81b09d3702642a24e99837e07b2416c90910593a563a78e949d2f1d4c25085bc9d2b0dec1d14e938eba1d92748c24b005520de48588369d1f242c4154c0d8b02166a600c16107691d963a4876491f323e439848979206225a458c8b112161fa25f2c7590f051f6e6068c0107ba2f923cdc79b0fb53a362ec83e31d1722e4462884a9d13224c743c90b11613a162ec8e838e6222d448188f89d0316f473fc893113f242c44f4e7d87ea0fdc1c482ee9cf70e5c73cc7eb105f240c4174e778b06176273ac025004e1932738c60b1ce139ce12b835105dd39c604c82029c371cd470d4e6f88121dda736c34f05d939ae1a682ee9cd3181c37a84890a75399e2e28e658afe1662731c019004e124a730c3f507f2092472fc34f05dd0c3e124830f05d9397621583f49c63118c7184e5b8e9e10141d04e598206054272bce57184e13146114e579c9e30a42648c209cab24144104e5388020fe2427c905109d394620387769c9f136c2618c248963018c2584e4d90d6392e47587d2896712cc349c6890d261d1a724c3ff06fa0e82723c0cb0055092e125824d0e8d391603185650961390e2b385109c8315bc0694e3f8212164a71ec6030a811d6e3ad87669c77040c0a94e398c06151271bca070802295a3b4c7490ed138d63a487590ec909b6099826d005538ce3ac875f0d8d38c62b285089c5f18943bb4e2d8e9e09ec3364e2388ba388a715c55f1c53018c22d84b29c4f01742af84b29c4b017407980769c4714942ae85089c43157c2584283850609c40154e1f8c16103c3bb4e1d8e6e386e2048e198c161dda70bc35105e1385612782ec9c2713bc36948c992122322708c6030eed383e27785dc9c1b1a8c7034e0b8226076a704c58b0b1a00aa703c24f069a0a82702c5830bad) (ReplayFast.packedGroup 6 0xf94215893ea06b0b8c1f95033910a22da818c3fd080a24fc4978dcb86ea0f9a6d8c07f00fa40ba696c367088d34563be83f4927334b468a8dcb1b610fa61f485df8eb226121f4c07b00fe01f43c087830c1a186c209842f085625d44b88939127e160c1bc83e91d16177a817c6350da940b62c085dca05722143f6502980b221b47738eaf1dd20034145502780fe155446250259d3e034a811c7730eea14ea810c5fd0be9407e02680a69c731434288845d1c71323607180d701c2323280ec457099a406e25490199e9a01b280bc0570b762404726816aa02b07ac0475013866a1062808c03501c21364036500f8c861b92806c3350f7a215420c500b8c0a0812804c035098212a4803cf4d00d540162fc860303b6006405350038082029a800c34b1fff158c3874d2d9a2a34b26e5c3b30762372a7fec21d021607627fdc6f90a853fe62f48e0a9fef0ebc0b14ff5811e3eac1184ff3836605ca7f8c45b1f353d9e3778f669fdf07640ee81130bdd3fb6068857a9fd71e740364f6d8c963db234cc6990d3e1d1a7f4c6090eed3f9e1a4836e9fcb1d843c0446788ce11943a34fe3881a0e8277fc07d06760f7477f4f8d9f1a0f827f0cf1309253f7e2af84b89eb70c747ad4fdd91c622d42eb4fdb8b02175a7ecc06301a53f5e11e8f191d6e0a227eac37b07413f4e2b584b89fa315344624fcf80be088c0694fcd80d63f2e78880909f9308940b94fc78de21baa7e2c7070f013b0e3e68ec29f8718f43324fc1875a3aa27dfc3ad10153ef606b802f00d13eee19e8ee89f73174c0e44fb7844e110a214c42901a53ed61a482271ead39061138e409f67054c0ad810707413ec622984a69f5f040c0bd4f758446017c7ba4fad846202447d5c7ab0fe93ea601781e71ef53e9e1d88ec89f4b0eac1474fa387860eec3a34e4186ae39027d0c56b096d3e7e3e387ac9f3b0ec476487d3051d3e6e2b584b09e8b3d147544f238f421f1c76b8f2300d51ec607281eb006e1ec27ccc37507c13e5e28d80908f630bec3d8401782ca392c00b4f95805212527c9c7490eed04ae779812a9e1716d41188f0b02c93e462dd816a9f1f23147614f8d909a1cc27c5c13704d200aa7c4c59702593df67be84429f0f1bac31e864b05093e161208ec71dfa0a2416b83ab07b6110a7c1c66f09713e0630387769eff1e840364f7d86ae1e027adc53501513d16404883f07a93cf61ab83278ada034a191c3270ee60c8a79ac7cd1d913cce3d080689e5b03bc29980a89e57116c24b4f278de60ca23d8c08f0f620b4a407c07d05f208fc4074f23825a17140b24f179d7201a2789c46108be1d1a770c0691d723b2276ec3331d5b036c01c82ff1d593b4e31f802a879f061c76443c7878e1cfc1e74ecd9dca12a2760c0e51d81203e198880e9d5b01e476e480380f2200a72bc0591d59393e02c8ed28967018c259490b80fe3c9a3c6c05b0f1924261058ecc84db050c136490781c63cf2482c07f1e55240e03f8f448c2f156c30b49018aa63b8247fc0791e2523f63598e5691f7018c7ad48f984163cb2479c20b1e2d23b62a58f3291d701e479a48e989ba393a036c05500d901a602a806880df0154037406b80aa01aa0e2c07b03890a2602c8288812701e404942d380fa0b4a0e3c07b038d072603d81c88957016c25544a980b612a2047c079011d13ce03f84f2894f016c25344af80b612ba256c05b09590a3602c828c85230164148428f80b20a3a0b5c05702d5059602b816482cf015c0b3416980ae05a20b1c05702c513c603f84f089eb01fc27a409180f2024216bc07d05ad13de03f84f685ab01f416a48e3920623e246bc90311ad228e48188a29077240c41d48cb9206232a440c90911011e46480879091532404454483d920220f23ffc9010ffd1f1e48087c6918b2414791478b920a1e2a43bc90511d12166482887682032164080484d90b2213241ac8591069207e42c881e8fe321643f848b9918a22e244dc8c51135221e46288868fdf23143f748dd91e6238a46cc8f311b12216479888490eb23cc43a48cd91e623323cac90b0f29236e48588dc91a7242c469485790ae236a461c857118522be42b88ae9123215c448486390ae218a460c8c111d9210646088409003230440048bf91d622fa455c8eb115520fe475883e8ff323ac3fc478f920e1e3a42ec90710b91ff648387fc8e6323fc39848f591fa1cc23e0c8fb0e611e5647a873082031f0408040178f2a005a3c8c791002d1e3e3c780168f171e2c00b4f7b81be3dc602a8f709ef30f74109833b08313aa602c8ea89d9303fc02b8ec89edf08247b7475b8e921d6a710c0631c41199e3a58666874b1d3c1d243a78e9e0e9a706c0611c190a8603082a08b571d342d5417380be05ca0bcc05f02f105ee02f817a80ef017403b417780be05da0bac05f02e919963a586648cdb1d2c33646698e9619a2335c74b0cd516c63a685b08b5b1d342d645a98e9a16a22d7c74d0b5d0e8e3a783a287531d3c1d443a18e9e0e823b3c7490ecd12d603184b4896f018c25b4e498e9e39227bbc4631c89381e0308e069eeb0d5c781480f901e0b4a7b9c19f04613dc678a80689edf01ec07e81e503893db6324802a9ed714cc2bd4f698de21dda40dc8f310353bc60708ef09ecf18f437541ff8dea1dda0fec1ff0eea07f27b2c6f90649)) (q (ReplayFast.packedGroup 6 0x32c602f805d1961463e37b8e50a013114c8045057a0ae41ca8c5cbcb03222fc2658ccaf1962462c8c6cbbd03122eda8c5c05f00ba0654663c17f17a532c602f8caf00ba2f2c5dd818317e132be657819d030e064c6584cafa316331c0c68caea31706040cc8d00a3130a443e9816aa30f1d743b35077881e41da8c2c5ff03a6080270cc40d1c31460e215918187fa112a8bfc1211e1220cc44d90e8a2fb4384784517b8dee09fc8bcd055074145de31d86aca2eb1e8c43584c7094e001c03551738dc21b8c3535013841a404a8b8c3331cad201e0c688068f1b1e34145516f85ea0bbc1c1916d88020fd28b5c453097a129a8b4c23d22cf0d0414551658aea3dfc4475163808203ac03b5161803a008c0148e090b59457e2b684b8a2bb14b48adc45d0a11456607e81e9038d455e3b08782a2ab17a40f05153880638628a8c5d50391453e10880ff02d545362358746a29717ac718514986720a428a3c347061a093c1775145842e05aa8a1c48f009e19aa8a0c5790c5544fe207913d8406402c08281e0a27715a436e846b0a1544e646e88b6a26f236c4154e8586f206fc742513587fa1dda899c75f0f0144c62c58494a1cb11dc394c6350ca51c9e393872921c944be302862aa25b1d842178784a2571dcc22551298ee61dc41018201009202a2833c63d1ece419c37251278a06150a892c51d2247221c467505b8cce1994029905a893718d424d86cea2430e0409d83a6a23f1bfc31b86cea23b103c37c80a30651446e02680aca233366c6d286cb1b5d445e31a865520af415c4685115859605846795113823e43a2888c6430e061bb2887c4130f0544364658846a217045c2cd4fa984123ea2884c359060d441e39e8764a20b23d4881c89b0b31440644d88f4a1ff182c2a050fd8caa43ee4668830a1f30dcc08e8396a1ef0dcc1cb50f589d613b476250f38c6a1952878c4ef0d9d43be31a82cb0da143b627785d6a1d732b461681e7195d30063ab8c00a1d315fc2e3859a9cff1d5c0b085c7023e16fc73f859aa1cf18d416584ef0da943962cd90e3872e438641a889ca1bf160c70750dd8c1a1e12343c6870e8d436e16583e70da2436646e8848a19f2334329501d805e35162a8901c999343641ea4c758eea1122635cc6b219e33240f48c7498d731ac6a250d990821e9286bc2af089d410e3a79042a1ab21341f150d3846e3cce79987f6a1a310242244cbd8eea113a635ccbd03d631aa867c1e503ce30f263dc1e918f5433675c8162a197013405450c984aa095c3a350c7a0be103c0534f418aa2115c2578f4109ed43160fb831301591e2e02c823d0f15430e2aa84570cfa12ba860c0ff10d142fe03f8553118942f619f821b1dd142ee11e8262a173050c1d450b781da0c3405450b5843e0fc40ec50b38ada12da858c55f0af542be1a28309215b09241764045808a01da855c6350cad42a628b8515187d401e80384a6a14f311c0c78c2ca14b15b43c050a38a96131c80c84aca14300bc28b8090a13f17542784d3589ba134c69a509d809e055a84dc6a30541426636584f2838b084407f81c4a12f0d2422150959e22023a7c4c03d1f11424e1a780d2a1231bc437347c589ae165c3e2806aa11f03ec07f8c2e8f8b1f14096508d82220782434c05710d1422e029802aa11319143b1874690230dac20386f901360ca2168c33106be204416850878cd61bd437b80aca10b0cc411f82f905a5420e2ac86710951420610e810b02f541962b290649db3082c76c8168a0ff0dec20683a2a0fb0fc4736502b811a148c81581eea0f70c7483cc0ed015141de30580a3040941d683a844ea0c7180483150759f6a18ba68bcda9075e345a839c6330ca93bbe3198eeea0e304fc1d1506f8c021dda836c6010b51056e08281d882ab056c00c8154a0d71d0433250698b1216a2833c351061d419623184b8a0c718bc314844f1f6a1122830c6c50ecd126e32988cb11c11246248801d0935417e07780a8a0bb0134296905b88ba124a82cc73b0ccd415e41a8394a0ab1d0c3355053916e221429050518bf616242d5504f912a2324329872b0b3141362c485aea09709ec1d25045880a09ec1d45043880a1dda820c37b074940fe20283a2a07b1224335503184a63c22769c2e31ca5261631e86e4930317f428185ee92eb17fc4b5497189fe17ba4b5c1d30be1259e320802a92b7052c2d7494b8c823b4a2efc5890bdd0fa62ef83e91295177e2ef88b711ba221403f80790dfa24fc4c0896b12ce147c2b9895a92d7177c45d884d0c061bc403d807d12d61ddc818894a92d71d244c2493f80fe01f4369492f88021dda48dc14d074d24360a085aa8bbf40f44b889750c36177c2f985ef0e6e1cf43a087850f020d5c821821f06ae243403f807900fa1c1c069891b0db23214077862a9237087c375877707d640fc7f745dfa08225ac30d807b00f241142ef87850f021b5c4c287490eee252c49f84050812212c497891b0fde412609381eea08f207c1825045a08e15a482250478bbe1e02822c70f06ae177c3c250438e1e158c31350418bbe186c2c485f10bde1d343c28781043e0d5c2b4870f0dba1b5c3a3877707de04440ec903f8812252a4b8c07b00fe17742c18970a07b01ec03f85f90c0225d4816896aa077210c3f4503985c61b9a81bc34f061d24fe03d807d0826) (q (ReplayFast.packedGroup 6 0xf40975213833a484a8f7c0e523dd45d60719174a17b016485e4f7381be3dca907c54d0c29428e07190a2a02f086480b47b186621ec28d2c5712349478e379920ea3bf03f48ef51d38072474a8e1c05923c5468e26691a2a38347048e150678ee6419a8a8c21522a1449e2fe9126a17700cc85d4f9781ba3e5a92dc0f5216139fe2bf8e7ea00b18148025015806e40527fbc2171fed24162aa89049207154448146178436185a480c05b120123fe01788fe92cb17fc4b2521b8a92486a92cc22123fd41c62069070a41b03b490651e1806e47828cbc60b232d495e35a9072a1370d5484d50c781de431a7adc0ef1eb523ae06b88ea9cbb0ff472e524786fa491a4c2c6ef130945561109154a3fb0d3c8fe5255827e41fa823c2211ff139ce36f8e729c2b0d3470a49258db614bc18a8925208e02a2929c73d0f094946286850b0b1211742d7496b8a1a142c014846912d60bca823c01b003a0bbc068850a92fb15a43b887810f0e1cf41f885f092ef0d443c349738cfa1e324b2c1d30be525763b9877103a625262f8874507f1249e03d807d1b95249606280c705de00a428548898ade0d4406948178e7e1e0a35fd253124e222435f807b00fe183440b85db0c3625da40bc8170ee201fc03c88b7110a2522444c9270c1a01ec03f88890bb622dc442896491131bbc379892724a601e403e89651112207c30d895d0da624924b2c77124a6205c03c807f1291258639f83f2924f1dc431446d384c20c1235fc817124e01ec03f807900fa25846d886d3223e1b5437e83e90e5644cc35f87170a3e186c43f89731d0e177235fc75f0dee24b435f876692c3205c3b8807f00f2239444389498a3e24f62b8862e924f01fc03c807d124e1b4c47388e5103e221c9288302924f01e403e89270e320c0a493c07f00f2207444387170a3d205e40b86f512d2248e3628768902f248c3b9807b00f201f44b286f90de2249c4be881706060d644a4924f11ce2134223841308560f9449e481780f601fc03e88171d0e236c369911f0daa1bf41f4872b226617744aec61b12e5255e6d88261208e239a491c96112ba248c37c895692bb258403c807d04c20c1440b88db1b62255c378895c92472584491510787060f224b1c12121d125864b0896292db1dc4883496392c61be471a896892c738d449649618d7601ec03f807900fa09841828819102e20bc4658e8711b6195432c8db10e561cb423b85dd0732045c4b086f112da41444bb496192c641444b052539c6a24ca883d1070b514946391851ea49f01fc03e87190da54936361875aa49710ac3c15249885e455a923c3ff07e504be2cb812e8f731ee4000800f200d49163a186aca48718f43778666a483061c357523f81c21e3291ec745079948ee1be83ff07e948e60bc8faf036548de07780aaa46b0be4790501b8ad20d44370870e8f1b406c3c65149848245226a5c04f02b131ee23c90aa98e331c463d8d4aa46718042d552318d761ae456f51a5898e47b247ed1a511f946f61fc83091cc123a68d28c2911d230aa8d2d1bd234948be5668479158148b635a922b8d762ad284ac02f212945560899154a45302f405d82890fa605a2913c23d067e0a22801c0eb2005489602181030352054a911c5890be14886110815aa43f191c015521d88b6388290dc4550a2a13c290cc68f22bd39ae1278e6aa42f0cfc1d68e4ea12b035c84a8068a3d306748f4447d807e1344328847c9fcb3f94221517b881645ea90ac6f10c9214043725213841a3dea908c2470541483e1718324a41b0c34905c04d0149459e33e9166a413182c10251ef83d647ba903c7ad0ffe0992902c6070b5d480e2c08598a403201414551ff8bd6076a8fec3eb061d47ee10580e510d147e62c9874698e307ac0f28c70a3ef08648fac5bb02c947ce2928e2323e3414424951ef85fe023a8f6d1ed09a613646ff51ed9bce137c6f551eb89b22e128f4c0df00d1479e3ba862ea3cb082c7b8c0df1ee147860f591e0a3c701f4120878ea3c3036404851df806e07a409651dd8f8e1f827cfc03701b23e7a8edc66523b31d042d751a3898a468a8ebc3b311e53dc60c38f70a3ab1e7403451d385fe024a8e8c63b0cc9473e11e8288a39b100c0ed51cb913a20d41cd51c9a392304426b8dcea393132c25e8c0ea38f038419988c510d21e740018068a38b132426a8c18a387470c6f484e11bd5470e26b84d91c01470626084cd099637da8dfcb9109a62e128dec4cb098e133470151bb8482395a8dcd0fb0cb1377e2638ddea36f13746eb4ee386723b8a8d3c0cb0182469a8dac703201d46ce61284bd183d46c600984aea35f2bfc2648af8a35b20a41af51ab8316082c11b4bf785f60bfc5fb51a98e061e0a5ffc2fd17fd469e298857a9e2b3c5478c4e198e961bd470c51a5a34a137426f8e00a34b37f42708dfe848709141218794a34712fc60d51a18c76199a357c33f1e711aae357873b0d55467e37c8e509f3f07ac7cf4d49a33e35240f48c78a33f07ac0f28c6ea33b1f340b1519b830e32da8ccc5030dc9465e37c80a30a89430611e917097bb115c2784bb1842243025d7cbaf17762eb40f38bb8975f2ebc5d881e917b92ebe0f581e5175d465613086589f3f02447cf812ca0370054002901aa30b100c8c251938cce18c43ca51918c66194a74bc57f1d2d) (ReplayFast.packedGroup 6 0x4ebc21d81cb036a0754923846b013e25745134943928e100c0ea874926ee1d745028a0304c2100c99a81d526ee4c9c3a38631275e10ec0e58943147e2a0c235875706e6160c04f87c1150e233492b4a059286491c5114947880607543a493770eba2a144a38a8f144a09845024a2594824b9c545494783aa251c9238a24a76710ac1f9844b068a4c7c7ab862e953311dc54c4977887625dc1f9495d8d6a1bfc881938708de13a44ae409f839618842018647266e027c897861d25224824028895ca76316042c18ac688d73c4c235895ca74305249d053afa6461e0a923c1cb248e4eb2967c95d259e14429d6c6212757181431753278396100c39e859300463c4c234895d258b10ec99383f292bb1814310853d013244bc30e80d28c4315e42bb80d283ab100c30281d30c360fd472f81d512ca4b1421d802112ba39c431080d2a7131d149c453a98c1216aa89cd1391c1d4e7e9cf8394a74f1b3c89c85daa43f191490f53a5890616ba968c43925a14e8e134827900554e8613c83a6a5a31d8496852dd8eae4b729add35b10554b760b092dc91eb1d5c1b988f4a1c70dcc1e990e2a73f43ec855539d84c24b9a96ed2dd0bb14b9e1b986350afe1d5c3e088cd25ce43ca9cdd0330a394e6637d8776a6170e5c98585bea5a30e0c96853358806009499a53978f2a231c879539586e60f4c0908396a7270dcc3ab88e2a72306d4100538f88de13a429e538d8c6a1b429c5c81f11a14e264ad84832661445e13091168fb320b43ec46218c4213ec2f952dda5ba16fa9c3d02d270b44e4367432780c60c9a9c1c0290b25491e21d8be506a2491a9c0c59f25161ca29bfc6b720e54df6277851ca6f7098496b52df89de11e4901927d113206d446e92df07f14dde72f83f9004a4dda9bcc46709714dde014859321914dd69458658a6e715cc28e53718402080c9b7c04902ad4db63a9936b8afe44129b4c4a11c014d9e0878176a6cb1d7c3c1536384f619a29b0c55d0a194d7e74381b526954d767598866a6b73a1c2ec53598e7e1d9a871c12121c51d7621c875ca6af159c28552b388e2399a73ed2b31cf94d5631d8668a673175c99c85dca6a710ac86853518c1a175a9a7c51d269b221444c534b8b02383a9a4c01b0052124a9a3c4850cd54d16320826b0cd54d0e99883f28193032499b534186fa05341d152cf8ace15a49675339836a4ce299fc6370dfe1b4299ec6b91471032606482eea6774cc41fa53398c1a4cba99bc403266200ac99ac1cf1cbd4cce21c876125a14cc61c4838b00554cbe959931ea65b10ac224532b94860f4c4da52a1a542150a994c34505dd39f62158e7d07ee4c9e1a88782a64b15bc3c1532387e639cc3a35321825a3ad4118531f88561e1298ec45d0a154c6e42787f2a6331d8c14e863b0d821aa298bc6ad0d524c562b684b0a6271d2c37a91528ebb1d741c1840325a34b441f953118d861d9a987c38308720fd2986c38308720fca985c82d11414c2622e850ea5bb228c45a525f87fa497c96e50698bf641a2983c4890b514c163968398a607191c3a35301809203b40524e5f87f2397c1fa52ff89b613542648de6a5fb1d0c1f952fb86e60f4c1ca52f3905e232c1cc92f30cad39ee1b9811d07a639ec0f752f98bf616242d4905108ba4bde0288494a5eb19041358666a5e711bc08b85aea5e30e0c21a83f2a5df0eb447088d70d054bb61c183faa207440c39450e588ee4394881d103119d4bae2c092e98afe2b42973c6b30ed13a6e3058e9aa5cb11e493e52e3918221b2970c1210b354afe029849692fb0a7495f496b8e661cd4353495d8ee225744be896aa5bf0b0c81752dd8856258296dc1270e5e42aa95cd2b9119d07560ea843d24a617c21dac41307694b661b987550f29259e3368667091a259a96bc37307294b5687d839aa5a71d8c1e652c58806074c96252d19cd6441a871d0e312c54b3e3ac8780a59b14848918656a597012c05652c98afe166a8a6c46922994b1e0468520a58b17c439b8776a58720d41cc52c187fa0e0c21283f4a57f1d8c88352bda1f60e62397c8cf11a220d444d872f07314aee13b83248e5f1cbc2cf52b99136168295bc46b0c994ad62c881d70be14ace39f8e5ca56310e4957c7610f094ab623c8e64a1130e0c84452ab87da1d1a954c4630aca142a4b0c9610f094a9e72983f3043e076a458c8b120594a9630385250aba16a42c585890a214a8e0638510a527101c94952a18a2215742a2529f8d762ada4adc6070916256a94ec4071f254a6e74583e6a53318dc9375297804e00740ab529591ba40ba949c36706594a462358510a51f1d7c31d86b0a51b094c7cc528b9136233a944c75f0d614a1e235845d0cc94a1631d86c10d4d4a0e10e810b03b54a0612d866aa4bf10ac92f527f86ce09dc19652658eaa499247ece3f0e8d23a647e88e8a4fb16048168e890b3149ee41788b4a4f311dc5c548b19162412293bd239036149d66e582531e0949ce2508680a4e30dd4880526f91c6238436a526d88ee399a935c15d0b7d3e361ba87530c663e32934c48d24cf0a04335526591c6238276cc0571db1498e42683e6a4c3093c1a682f4a4bf1e1c3c2875f203549760828158a0af1ad482b516581c6459289fc605227d3fd606c8ff49fe708947f94f8b84f23e2a785c20f1e153bfe1098efe825f)))) (q (q (ReplayFast.packedGroup 6 0x401a5d8c07b17610d8e1b5836301a55056300862ea7eb17e49fa541380a2398c0a954119c6a294aa07c04300ed503620582730741502e3af870d0f0550262c181bf0bb1501e8008786a80b049c784540388161ddaa00c05109254ffe30f862a9cf33a6473c8f08a7fb1e0c1a892c507ee04440ed53fb88924fe6219843101a54fde2188783069644aa9fac61b0c554fce2b18780a65b0ff499653f18c0218bc31485610c3e05ec0d8807501a610c49f7c36508994fb63738e150d613b766e28d99192e3b746d45399a38230749cc8c2aa7d741947ef853aa7d305bc1e653e78e7a1cfc08a53e58ec60a7498b53e381d602a25f8cbf115114f86320826b052a09629efc7df0f3d4f763508746a7b7102480553d98b02167a9ebc3390f194f562c4858d03c14cee1028203020a427289bc05102ad36e601581cf2675331e0a0862903fa45542d54bf194fe1714546409f813e189a180c2cb06012ef66578bf1198e2ef26cad1370da1363e2018950991f05048284c87890e162c2d74c7d844e0fd24dec9bd1b72323c17e8d94937b26f417c82ff190d26f663e82fb1b1d07460e889bca7a70d1417853d1868a0bb29e7c2cb07c14f3610e81749f2f00ec7cb53cb84920bca9e4c37d07454f1e10e810b02e54f1610f81e09ce32b447388ad6a7831174015519ba782333c8cd8bc4a78703ec0b253c1a7822f5c0c98d04a78305fc0c08bf4a77f0d3c17a5341a68227f29dec6cb05a54eee2348508a773088c9dbc10f02f54ed61e683c9044605d29d9c7410cd54ebe0f881b2a75b16ec5d853a185960c129cec175078d4e6625f8c22948317fc2c881d114824e5e9ab85f4948317fc52085f10a16074472352e9a7624ba4564538f839a17c29c5c76326561d1a49cc4ef12714e2622d9334a70f0f349bbc10f0e8d4d0650f82cb14754cde09b802aa66b0dfc1c0802aa6570e149954f2d809a3cb2999c22503614cae1c3802aa38f01648e35327829a0ea287fc0a321fd4c4609f83a88f73016c3dc4ffb80a2124c0ab837b1e253bfe08381090e8d2b16379877695530e1c1e44aa18c163fea520c5ff0bdd271e1208efe9387034c04b913e937b16442f84949881e18f437982e30dce26f40e985ff12921dfc1fb49bda62618f437982e30dce1bac2b4850908ba09dc33549778de625b620789518c0a1dda4a3c5830bb910a677e87f2884f109c214492b8de6181472844f98b1e142a011d353004507564de89468193075498885cb0b8e2aaa04fc5411c7213e47214023813e18140118e35125625b45088a130b8a2832011c023013e38d406493ab0c0a100c4a8874506e21ce45208a2b0eee2a441308535276218a410182050c1a06d408b85d924f60e624a8c0c92756254430284031242188421d897707e60d44172878312b61cf4399873b0ebe1ddc7d085310a4e14d42368205027a4cda064c60501921d142d48951271126f64e189c70b8a26f24b6c0c90e8a4e242d440c992da03224e1c5cb0b8e2aa24a3cac51386172455040238c0a1d3c201877706fa2a6404f862f0a6a080c102813f0046256a0eacac7138a1724551402383aa1d644a380230e8d256e544895b262326fc2e289c892b72a242e38a8c83ab075499a84030e7a4c9c9bb409f8c0a100c04f874d0eee1bec04f895b0c0a1d3420187770c5e14c42d4874508560322691c1611a454b9e8408200a5bf0bfc84a4a8f9432098451c495b8c0a027c3a684030eee1bec96f80c90e8a16a4298862e81931814201892107e62a3c17283510f061cf42d4895b09060322547ca8f27594b7e302809f0e9a100c3bb896d0df54b7639f876492db10f421d86050e9a100c3bb93ad0c5e14c44b68950a59f116c25a52738d7628b2923d32b1455442e31a86cea2070afc02282b89ce313bc55d4a9988064d02547c02105dd2a2e306912e950f4e8c1d04a298b0215fc545494388f2250a04fc09f1c6a4d4c3a28a41152e28a45444a418c3625d251fc6ff24e528a65488a7f0b022572513d05f0c5d28963068628944715fc3ab816125ba16fc0da88a1040222548854a05a7160c1a501c63504c20dcc9cb49658b064b724aec4770d76440a4a6c40303a6397c738802101a613ec30c8964928f100c3a48759275e10ec5018746813f24842018605013e10ac22583f3068a0bbc01093ad27661ccc9cc446b8c3a44ba04fc46b013d2516306862a926b3ac492b446b8eb2075454893b115121d7c2358a969243100c21e81cb07e911ae54a86b508d6440a04fc403013e24d44908a89152e4b7c540494388ee2a6a49ac4030c0a1bec7c9475d88f22a6204fc75d12424ec404f874f14562a2454b8a8d0c6a250c49a8a429287100c99949358eae0dcc882846b88ee29fa04fc9212762075499a840326ee4c9c9d78747087210ec49a8631039607545038a4312a22a34130875706e611ac3e0809f119a495c54a49359512100c99a81d526ee4c9c49093b10e8e18c420193af0876072c0da81d50c0a254454b8a2b08d618849d0809f266e2a5412586b50dfe0e9c881938703e24e3a490c1d515211d760ea933508061d243ae9377264e4ebc3a3843b128e250c4ae8a031242253449a939d1289280e0e5874903aa11ac04f864d0036125c967495d8e921d1c011924712ba28a2011c02100464c44326495d8b021d243a386310806) (q (ReplayFast.packedGroup 6 0x158402881e701b206c44cf8151004a041c73687fb005e33ec6b08d5b05f60cc40348cfd9e3e0d7a67dc027133e138467d9497096633f267dc02f01b23ccc8d547fb81b22f245f68be317c246ac4dd8331235a1fea65dc6010c521d34a0a8be70ac231ac227499f933e2fb40c38cfa98d711148754be7810e505406c8cf10c021124226840507fa31ac31481e32442158402880f503ce036490e8cbb02a205f40d8805f044a48e476a83ab1ac62fbc1558d5317ce132c6b44d53841a354c98d82369aa7108419f833b1aa5358e06c8d6317d2359c017820d046e1fdc3d091e89977078c91081e701b2020407c8103292e082c869823719761fdc6b18d671dae3fda869c1e303160624a364cbb8416079c0f180d9010208dc3fb8ed702ca16dca368ff71ad131ae0f581e701b233c404081b31976526c5dc8c6b005e0834869549b83c652663008629208e16aa6bbccc11772132c6614bef9aee132c2648bee9aef2fb42668d76a92f2f2467d84cb19f143ae3bb8531234d021e043877321d61122a17c7f9046d43aea0a80870c0243aa8d3c0f50af543ae8d387730c523ed422750378b6e17324dbc4570aa212a2456c3651ead021e30080d919e2079c875862903c61d3489a9221208639443bb8595010e05f44db85d1115a22a445588290fee1e8c11b80b9041a26945f3844517c60d7c4ddc2fb05fe2f8481b8bde936f03645f6802f00d61e8c3d287f9105208dc05c820d1ad211146b0835f05f60bfc6ad90371aa12696017806a810f01440f381e301b205440128103285e021c4cfc19f03162f22043c595136e267c4d285d10912021c455935913761e8c130806b17bd50be06c8bed19f600bc1058187285e08da875d0eb2465525606180cf0af526de4db808d133d43ae06c8cf1036607ac0f381e3010218042c68629208e2ee4661802f033e01ac3d187f9235608dc875820702e94c762ae931ca92702344d053f183b2463600c93f087c70de41f14cbba92646349e68cbaa92706748c693cd177152461128178a91f06548c6ccaf231952361df844c99e3180467880f30c5d522e3ef87f485a308fc17c82d0a3870ce48e15489987230cc4078c369a6303ec69853f1804e1252695c029004e34aa698c20b02fe07ac01b93209a570e347894d1184163d1c0b14d0d82fe341e0c48c3a99e3017430094870c5233c4831840907fa3ff491081ac99ef19bc11e828a99eb14cc8014cf18c02521c0be93f10c5e18a42b0805d1a560aa415a836706ca0abc688857b1e5a144c2418525291a06a4a4480d3040e08dc3fa87ab19ee343c6838d3119ea0eb46784d079a1a0eb46834d0f98aa0eb462d4cf799ee31746878d3183ce00e40484d118c02521c0be93f10c5e18a42b0805d056a34442bd8237090614941068209291a06a4a448cf69a570174a44844c9a231fdc77d8601290e18bc3148561008e017415a8367055e15ec796851309061494710948b291a06a409a94891a2200ac11d828d051219d419f8d2a9a2334449138d30a91b180431786290ac206b42d582250e7a1d040878ed51f8e4c5c0bd90012491522e3fa87ab0fee20f40be83d91902344c8f081a919a14fc6300948702ba18bc0d681350c520174a44844d05520f1c9f854898ac24fe2a43cf5f0c5d521643187b2a907039c11853cd82164f3272cc0431cb152060218156a8ff05e40bb80c3003201daa3ed029095251ee00780151cad51e62618574a6af11749ab52238dde488aa2ec63b28b948062ad8700a387470c9005477880e34b2a3ad163056d51ce2fc861b0be151c60818176a8df088c0bc546d992e36040f581e719be48846b2546b824e43da9acc0530509416613d935907421dcc82c546987fe0e9aa33c27b0c760e843b98666a8cb1014a31c42f089151860a6907e917b159c28446118c22071c3ef88bca0b341643b3545f880a3f52a2ec6c10ccd516e13d8fd4a8b3141c2f7545780a64f02745ce8b0bb1515633e86731bb548fe199923e9e5f01547975453806203f40f280df038e4f7c035545187623aa29e1c2190b6a4f0aa27c55722d551362a585b722d5512e079805d044e3d52a24c34d01a5511e2a88457094d511607e8209038d3f3626b85191f99095e17882ed04ae1b92a21c20f1ee5510608592588f8b00c43e2543f842205927c8c2191f2150f622984bd0b2e11ea911c63d0dcd22562fd922290e722544394dcd8766373286ec41321b950ee070806ca873190c81c49758e7e1cf40e9897508063452a1bc1d308060fd2766c559047a3b32a1ac26124ad50ce364870e8b7b15fc2de543181be08bca17cef900d550b62608df4a8571824737542986ea1e52a13cbfd0cfa30427f5c0330f163faaa12c5bb200d508e053832ca06b100481a54218dee4764335541fa0720b8c97e50398de640e2a0ec351219245baa0dc40b1d2949fe203927ea3df00dc8f7541782fe505a550c0a315414c462069310921b182448652698df249a281ec6f52079478e20091e2a3a7036c8e951278de2449a80ac0d9202907462ff81d0a7930ffc9e450f580fe43d2791c1851e453b4602b8ed0a01b08348064f8586960dba78ac3391f093b061998ec08a7f037c78a453d8a7e1dc429e5419875a489a766c67d1d9a459aa0bc20b278545d6269803500d5401e0c39175098e392c47c80130006) (ReplayFast.packedGroup 6 0x50f615a8aeaa863038c0708b6aa7df08f414653e38a46448c32c53a790ca229a990c36308954c6e81985d8a60f3d34a2352078a5203bc2ae857aa3bf18cc758ceb10ca546e63a587490d8d46ae5c680531e65469e15a844ea337135c26e8b8896e30d041998b70a2eb08f4887c333051544362998490a1db3d3403750eb90ca216a869c52d09314086299901e9fd318cc96c4fab81c645d27d4c12713d53e5614c83c89f0f1db47bfc2270c513dc63a5874d17122bf45c88f61808e3caa799c74b0e9a3caa78fc6bb137d3a063a587490e9a3a02772c9a704c22742756c9ef0242276a740cacb0d6a2b326c9c173004a0a826c6c76d0ede034c07682049aef00f4a1e4d6989de4e9a6b3c3751ac70b2c1f34d618de6190c3734d5d8c86356e38186e69ab3041492c4d538e9a103c7f4446988d2179c2884d519dfe00aa6a6c74d1a8f0f241e68223270e05d2698c407085e34b24bec43912f9347e81092210bdd347620983e099fb1bf48874cfb8e061a9a678c01b1f2933be02480ac99cb1c0c9244cd584ee1bdc3334ccf8c0e4c1a666c56f0ace403a63ec22118f9332e3af87030d5133162718cc390e6480a51fc6b9147d330602a80e1066202fa65fc3351d5932ee3b88773040532e667e8f18996f03ec1059320995b17e430281da98db01049f14c6b8096417a605c0510b513026732857f1d01301e2c190ec980b1bcc17183f707e61d0c08892590dd5300e17f80db1df620941af4bff8dea19b25fdc6090b5d2fe61d68bee97ef1d3c3a34bef867e0a3a5f6cee51dc525ce2ac897297d316dca0b4be7841a039c3df4be38e1e15bc3c24bdf86a20bd25e9c55f096d2f4614e82b897934fe43c24bc58c0e16c24cdc6750cfa33ba4ccc99903d2079463b499998da07ac6a3498b93163102216c0f301a610b49f74991988e330c0f38cce931b32fc0f38cca931733340f38cc0931307ac0f48d4c915b03640f591e11f5608e2407c03905fe481c8e9478b806601aa043c0d919e222b404381c5838a1e2c0c5818918291e2e0e28bd303422f5a0e2c19f033a061c693408781b233c404381c5115a08e43fb87f50f562f244c88be717d22f7c3a686010c5e18a42b087f30f4244d4910878b1332014408b90431ca22f140d88151131a26244c5802506ea2f8c1cc8f87101e20ac4cd88430596372c7d48bd097c702044de8be317f2132c6c94be385f62fdc2658d8c97a3301460184c9180d2f165ef86010e9a394482180d919e2021c0e288ad04721fdc3fa87ab179226445f38be90c5e18a42b087f30f4244d4910878b133201445e2449f80b6127c4624bc5836211340a880251cd92ee601281509333180431780f50e9a44d43148561022e11bc2bd8489208606c44c6898b13320dd41cc86bb23711e2e89a80390122144c8d38039011e0bdc7b0807917a22ee45e28be31816302470a80ff08ae1e2c5fd4bd19a3e2f442658d1c97bf180431487730e9a18bc2b08bde97d700bc0474be98c02071431786290ac202043a6813908122edc3bb90eb2256088430d842b03c12f9e300921d0c5d2f8607f81649323036404388ad0c0218bc314856119e21d340d8899108122f7e875844e97931804314862f0c36388a5dcc03900d122b60e280d919e218043178629177222b25e0c34b1ead22b6226822500be22b25dcc6010c520894081805f00a22ee42048405178205425e2c0391ec22ffc0474bc18c5208942179276977318043178629089e0d247ab4bb78812080a4cad0c905d9071606c8cf10c0206cc0e28995032e18a44dd919a933f159c2f5915a932f087c1f88fee932b0364678808701024f6c0e285951a6226540d982390fee1f1c8ef86010c5252644dd8bc8932b03640e28037010e064c162cf330471071630081c50c5d09462b3915a838b036467881b301024f6c04381c504a200bc16289950412083c4cf93cd1989265606c8cf1010e02049ed81b3038a094401782351efe1fda162c2c51376526465b8cad033e0824a1842c58416061ca1842518ff626ec5e28bb7031626420e2c08127b6526490e80d919e206cc04093db010e01e43008251041208d43fb87f50fe61f7c3d58995178200bc048808f0c520bdc2898055041218042b089bb0b5641446738cb32776067c0e280ff19ca265c1ed84ed09d61e44462823b058a0cbc1768cd4932b03640438cf1036602049ed8bb90ff626ec4ca4bb981b218046788251041218a406c8087005e132c67881b313763dc465b4995978a2edc0c585b7132926ee30082250b5616340ba47fb8c0218a2128d21d1aed021e0f181e703d650540438251243a1feca4c8cc3099633024cfc20f041632e23fdc25101b233c40f181e703d652645dc46cd8ba6076a128cbe708561d343009415010e036467881e303ce2f9c314856118d61694028841308de488465d8405080e1fec02f8ff1020605440be899f17da2f8c5f489bb17de132467d8d4f17c209449e08beb101e1b345ef480f8cc24d62366c33106be20943ff8039101e08fc168826304ca1b3472a910d0ca50946128824b056d353e8648e6c99f7089c1e19276933f079c06c802f133e132c6ae80690f461e943fc8829046e02e41af82fb05fe35648fe8d4e933f00bc0f380d91ac201a43d187a50ff220a411b80b906be0bec17f8d5b23fa35423fdc1e32442))) (q (ReplayFast.packedGroup 6 0xcc337807d160a555462090a32aae0cec19e8c3d189a1a6c3509559185a16ecaadc77f189155661df817b26ef04349bb555780aa24244628c2d041208346178c3d077e4202aaac0f5188a00cc34b8c4b09be545c337879d1d8e554461a86a30d2e3134aa9c7131895554611f83390515553675b806ca9db03d4622955101aa03c45d680f5188a30c4aa68c3500fa031c0628b0529da3104aa982a112120cec61e83b987720f049bc54ed986203c45d68187041601f402a80f5188a035426390070b761e2c624879d0f422314a97833d29da30f2aa9c029018e12e2aa8c5490a96553e62190651881553603e818704160ce448486af0a9a153c61e94ed1891552e0be81872a9305cc61641918b760642aa3c19f186155160cf8f1a900f201c61d55438d920bd2aa0c3b118750056009801502ca1f4c145553f90d621b47258eaf02ca0044145553d80ba03c4069553b87560f6c21c841d187954e6a2085eb2016100c753553787b654d60f181d8aa67083419a88c4aa6301940d94f4d899a12a47a68f1aaa5f01f419d8ee8aa57202c0d94f4386660ce461c8f43186d202e582952b188a202c61e83bb078654b4620855902d20d5c626552d88ce3882a95c54b0a923104a94cf771885202e40580f30365202e0d98c3102de05c402f817d075602ec2a38c47085a31042a885570ab2310c6248c4d01a60d541a8834b186a30dc61c82411d82202c0f19259185d10b62168e21243a2f4c8b0924d17e1549e2318e20a1173c4c84555258346311aa8ec82101ce016c2a4807f056a30e4914951d1dd208341078c3d18921c6ca765523877e30d2a90c22502e9547677394472a3254741598c32aa3b3bec156871b187630d4626941929fb1dfc61e522986665472074c3330a96016c074856f0ad23124621807f1862083c7748ee7104248a2a7dc821187203a4019806d0f3a2194a798c4d0ade15a46248c432453544ca2351b185f230da76cc0331a8906460bd8c2c82d3155ca7e8c4882cf46c461a81911db2059c19780b1017202f41988335066e05a461b8c3d189a392c12787a31e322eb48b58c450986511c2568c430cde1b84150843924c13b664358e4b29ba30c20b3d1b1186a064476c8bad01c2132c78c879d0f9a059c0b480130176129a76cc1912452152c26180e9094e003c76c8c30a4530644622916b017615642ab8169189a31243ea835529fa21542108c3ca2d745ac61f8047055a312c2649447094e310c22891f2a363064419983b1236208f48e78c4d245220244068ec71c9621bc3ce816702d2004c00180af042e08642538069187a31244108bad06ae53ea8d8c3370ab219f41d8828f10122034725886f2362059aa8fc2b5187154761568c34aa3716dc6235519aa263122a8bc0e300d9545633886cb1e82544e2d98c4688d3159c2345511855e30caa87c2b50d5546ee03e91baaa1b231472b879d000a47a2a85c2b32a131c5462555078cfa15647738efb0952541600a9166aa0703a41a09501898e25caa7fcc3f263b149498e54fd8a9653eea258c44a9f3086c1098c490bd630baa7bcc2f29eb08246184f39985a429c79c54f38e3630e2410c4c3188d127e03d822300be53bc5d68c471862130c2648209188a312c07982b30ac20ad48498c33055a30e461b82f9186a0ccc07288231dc6127c41054f1975a53be2658c46a9db1dfc62654eba2ce3102a74c7130e2a311461c834911f5539e33e84530ab212ba818d0311ca953961f5840f1cd9462e72086269def0efc7038cfb24c11a3618b8f2c8d0f1a343434d05881e025c1024d019a0230742638df29a0312ec2608c2697eb4844160418f831e2fd46c0818d1a09063e8c5818f03463402729c0df1ded342e2008e5298a7314c17e82f918b1314e62982fb1a15538e54489e5024e28aa9c7c5ff271d5386305853a99d7538467585191889538628d85151885537e0c38168a9bb082c2db8168a9b73c6475b9168a9b3014c24c54d780920562869c04d0e961d3486954d580a20562869c45d21a5534e0268f32a9a3004c2534e539ca6087c1f9548f8442178c0ee4caf822207625e5c0f3281d2a7e3288a9e977b4e8c1d24bbb995e2ef4a478bbb03062f2aa67c4c70976307aa66c4d11bf9178629585e104a143c631b90f0a99706fc86d54c9853a0afaa63c581023e166a632c1bf18c931c63009042932331c44c8527f8dee49faa62c60d22594e1627793850bad387e37c8e1ea9871cfc3a186a6a5b3023429151ed8b064b626a4c6b3099a47b20ddc60d1ced06de0db81bb1d89262e6a4898aa48b1cfc92254c19866194461f54bf83ce08c2a5ec3fd07ed3d2e4808f4b22a133ee3af864319f5259e37a8966a97741947ef8540a97300a4013838ca96f1bd433254b584e64c42a59c58309de4e4c47086cea243101489051d98c0e12248ec903ca6071d7c9815321881e4c82a58c4fb0c3217baa57c63d004e0b8c1c590391ece394c2b481d70a11499e37b848f24cd478e171840123c652b619580ed014d52ae320826f207952a615281aaa94f1db431754a588f21ca2a51c74b0e6a1ccc3a486c729430aac35854979602525c5d0549f861a1e5a788c20f046d23ae78888eaa8db51b451851ab898e134c8d5549d898e2d02a4dc4fd0dc9526635886c6a35746ac5ca5497898e2e52a36c479145d) (q (ReplayFast.packedGroup 6 0x30c406f91c718825654617807b036e30d402c82070f463c64619943f017d56562ad8553189a5654621543f836e30d4199943ea38f3f5c61e821f185e01ec61880df044e31241118c2d211e563c47c8c4b036e30d410385570b7647dc8e38e4b18721e8c85fcf192b2d3f5e47c8c4b036e30d4103833f1fae30b410e8225185e3124618807b01be551c85f87f3046d42fe0db8c3500b2081c85f88c51886156c2ab8c4d1882565623192189faf551c0db8c3507660cfc47c8c4b1862037c8eb8fd72b29565e1588c32ab2b30cca1fc2b1187123e647c8eb981be30c247cc8f9036e30d4103943f188219d4266947d067e30f4ac791f51d723c6aa1fd547287d563e11190a6a87f3ddc621807f11f2311c0db8c352b1e31242708f1b0f3a1e843e690bd187a088c10f8c2d185e16d4847943eab27432417a48f9819e030c059958f1892154c62188f909b230fc79cc5250af523e679c8c4d0166563c6248557188223e43ce9591aa8e3c6aac7c1b7186a081c1128227185a490461e4f39816602f40db8c35040e156c6248225044e3ce461e557d876630f247ccec70fba1f3405e81b7186a55f43378ee305160a3c61b823b0022563c61683b3187a089c61888f91891563e10380cf019a08741128c2f1892154c62184630dc23ee617a851107b63ee2abec0b3036e30d4103958f187a55f46248225185a49069208c30ab1f089c624957d8aa6419462141b7836e30c2a6fc4d9099a30fc62086a31c5506de0db8c3b1227068462341b7840e06dc61c82a9175a244c3d187f918623c9606f8236836f06dc43bc0e5186106de61d8207036e209c3fc8237186106de1ac81b72b1e21dc62094df18660b0434b8e07186e0cc479254df848e0a9c84d8c4b24231c546264877ab1e2eb448987a100aa55f43e681b7040e03348fa8c3d066a0d7c43b82a72422312c33794df1892155c774800f1e9921de17b8335175a0d64abe8877109e06dc10380cd18660b0448882f9075e30dc616824f1c0e0bbc112866f0d221b2462492011899563eabe87cd036e033415682a51862312c6198715189a3b2461b824f1c1a310402d91f5187a3c8417b82ef0dc2310c03f85512a6547d61038223043e089c616908f23ea3122abec2070f3a1fcc4898bad055230c461c80e5046d3b2619882f91045244e4898c4b05560a9c61c8c331347038478c4913922630e41518c33187600cc4c7d1e91861244e07095791e3506de14e81b7175a263c15182a71872312c07089130f3a404478d8c3f09be13344d18c44922706dc4c78bad054630e41d58207109e1f344898c3d066a1082752cc3f134738ac620498f836e30cc61d8bad00660eac61891e90f4620fc1ec49138446087c618957d1859244607083351972106417b82f9122506de1d582a9036e30b40d68910922730dc1ed8e14922330ec4208c2f043e08842268c492ae626c2420cec910821f520dbc2a520820a741d58c31055230e40728c33040e033c5828223043a52341de83c502e230f461781fd1222268c4d8898f26f2244c4d98335188212942518ea5201a097412f81b6ab1b0a9c619558b806630caac4c2210f09537e1128227185a537c6185587988e30c40d08c3aab0b22fc4355547aa8e311aac1c5bb095956063ce87cd1fee30eaabfc18d187555e62708c46a9db53b462554df987a55a45d680df040e55e461980331dc201a4617879d04421f34624957329bd55f61e78c2eaaf72eb461e833501be26a4619803319720bdc17c8c37049e383470382ef188219bc3708d45188555e64d483ab175a037c1038c3b1dbe210642083d89353057461e82a3089a30ec0d583af135123e6ab988f897632ec4ab9c5b5188d53b638a8c38a1db19c426690ed09594aae19e8c4d066230e4aaa94ec9def133405e80b1065e018422b8ef70cde381c1509211186e00946198331006630e4036879d10ca129c7888c2d0b7653b47208c489e23088c0bd4ef781623bdc7888c389def133422b80bd095221bc3d3849d01621acc58283311e3630dc70386a10d3630ec0c68c2d1dee4ee495554fb81620cbc07a8f3f11f6158c2ae8c41189a310c33882a9175a3c461518ed9186532361518c328837038c0ce8f1082cf15c415682ab054e1a445d68c3b187230cc01995731882131ca8b879d0f4a3bf4427882929f62eb46468c3906aa1c3c3649085186e381c1d58167185a0efc61e833508360d7c1ed82f71c29059e61c8167188d55ce01986910ae215b47149573187e1b2426995170f3a3bf442c9085186e406c6218ceb0a9255de22a84f2aaeb0aac61c557386aa15b43875571855253caab7cc39056a312aab6c1ef0fd2210c6e5841caad70ebc11e833f0512202477d8e4b1dd2002c0b141678b6e059aab4c3af1875559e26a86bcaacb1364ab1c4b908b630fa79ec6750ce6310479e8c4ca313085c02b83b323123ba477a8efb00220a428c4c00b001a46228a7c32f068e0d2461a8c3d04820ecc14887d3229d5586105820d2abf30b41df8c3caaab1a4462580c701860314aaa8bad01e654f4aaecc452aaf1c8461c5555847e096c3518c410d22312c33780d5018e00cc266806d1a8a1e743cf8c431dfa55543fe8c3905f2421413286c929821c8422e8c450a4a142aaaac0f5188a55542a5854f18821a8c6265555986203d462280d50186) (ReplayFast.packedGroup 6 0x1b7c3a3429fa03630da148c6fd047600a401280b50cde191ca8c83ab0ec60a7c3548c3502ea0ad41a0829102fa2eb4763879d1c4231147bf90beaa33009405a817aaa23082c618550b80ae0164a918c2ca9bf153c2ac8c451ef723ec6204edf9862035403280f7030e082c1d580b51dbe2154a9d8f7b02c6392c3d18f1b1e32537ca6ecc33054e312a7bdc187041603e4001908f2a6a3deaa60c2ab0e3a312a909c33b186d23b66188c3b016a05741058ff702c606ac61e83ab08864f243b4924687ab085c3d080571efe54bc61b879d10ca002c009800301fe231419f8335186a30e41548bad11da381c61d83ab18621e8c41f879d109e085c0c392132ada0f52476c66f0d4623b4620543f9efe01ac26f942f8556312a9dec0331919486e61b8c3d0f3a3b1c7e0cfc11875483e33e84a8a3eb15b405a91c7869654f2844cc35047a31048b3880d1df621bc844951902fa2554860cc450e361c4cab750898ab20d0433e817d00b212bc256800f211231244aa882118894226618820f1dd2039461c8c47056a13246254f5d86963c0a7a3c0df033e01aa764c80d1d8e21bc3ce84a9000e01ba75fc2b505521aaa75ecf7f186230ec1078ebf0835389e19e93bc9a0f341c688c2ab1869341e15a8bad1efe02d433e8c4d0ade0d2c3bf8c3d01a6282e19f805f133730b410b880692ab311c079856108fa3104618805d016a255462584c901a6266c61c80e514161dfc1aa8351187a30d461b820d0cea471c7714a0b9896310462686711872017407980b501a6341ca2482a5053630dc1918c3305f2282a683cc4d1872542c15c499b80ba158407980b501a6310479f834b186a266c355836514f92556a8f82b3186603cc2b0847d188230c407282ad186a30ec4aa8c4d0efe30f410691c728312556618823d01ca017405a916710123bec3fc88251d9230dc8498c3d1117083411b447d80ba02d42b58f9b004e007423e8c4b111638940d68d11188d222e15a8c39245230c40728463188601fc22d8c3f08ca009c05a8b05188a14f46758549188e133c2ba8955111a222c43c88c52a66486c1058209187a174c6168c2f1f4205ec84493c488fb3e6c2318c4308b630fc2288d07188a33ac2a48c4509a23dfc2ba888f10be11f461982af2aad341e7cd80270ad6017405a8c471a0e30b4688c42d02f5341e7cd80f3003a01dc0ae81ac91f302d419783372a7a30e20dbceaf229102d60db8c3511f231147bf8c31016a31241128227044230b461e908f0766561c6884bb19a0e30c205ad1f5175a3d1c47c8c451efe389c62081b7186a081c06780c30a9a2ec40be804500ee30cc00e8047097230fc33784d1016a4304ab74bb191f23114618854d1efe06dc61a8059040e2ec46168223043a30f4617833f00f63af25d8c8f9188a15347138c41019e2ec410f8c3d241e3d725d8cc3b036e30d48fa8bad17620ccc61c82af186608f46178e271882033c1d88fa70faa3abc146920f8cde12da5d8cc2f11f231142a68f7f176147d67a388f9188a3f5e26e8c469e8f311c0db8c3511f231147a3854d1892089c61e8225185a0ecc6188221211e3dfc0c58d109e8f081c6188f47187a088c10f8227185a423c6248d07188e16d40b287d7115e173a7a3c8f9188a3dfc7a380b5186206dc61a8059040e0cfc05f87f92b0e08da7aec1b7186a23e46228f7f016a081c19f8f5c816b23e46228f7f036e30d403d80b5185e087410f8221185a30f4624957323113dfe0738c309e8f19bc7138c41019e12da783c4bb1f61389e47c8c450a96389c616821d185e01ec10381b7186a016461880e7044630f419f80bf117e08946248c470b66483a713cc47186223e4622820701ce062c7a3818b036e30d4a6e91f52af923e67eb8f7f187223e45d681b7186a30ec7138c2d044630f4a0c95109c4f23e45d68c3b1fae3dfc61c8f07189606dc61a80c302ba0ec40d682af186608f41468e27244f007403b4fd7986206dc61a82071012392c4298fd7185a30ec6868fa7076230bc10f8c3d067e10827ebcf07189606dc61a80cf044630f46238fd70cde19d425b8c409faf202441f880d11f22eb40db8c351fae3d7c0be92269faf23e45d68f7f18720abc42b8f07189630fca6095669eff30c407281b7186a081ca4a86031fae05f47bf8c3d046e1fdc41e922798760eb41ec51c7a85e20227ebc0c3292a180c0db8c3506663c1c62588f9175a03347af8077008a530400d801d005a30cc11e8e27051620143fe826505ee0be461b82ef0de2150c37092109c4f19bc33a8e271881209ea1788269e0f23e45d68c31036e30d415a8c390666039447c8bad056630cc61881b7186a3c1c6868c2d04460874112943f187a30bc6248efb00f655ac85e4f07836e30d47838c492ad6471c03d800b185e087410f8c2d187a3f5c1d992269e0f3c1c1128c2c9e0f08846178227187a06dc61a83b31e0e489e3e99226aad7155caca8c40a44f30f40db8c3511f22eb415992271865471e47c8bad056630cc0db8c3500b2081c05f87bd1c963abca1f91c7185950fe0db8c35044630f461d83ad239d471e47c8bad056630cc0db8c3500b2081c7eb908f043e30f4ab58c3a9faf06dc61a82072a82058a47cc1b7186a3f5c61e8223043e563c6168c2f11f2392c7d38c3a91f323e46258fd7187a089c624958f043e))))) (q (q (q (ReplayFast.packedGroup 6 0x34c622855f0ac215746208c4918861754a8986168d3b1b241e28c368c2f430cac28616895b313434e810b185e01ec1f5821300e230d402c87890f7a23040138823189212b433e84b5188112b61f592010d9212b2411c071186a042c617807b04261e240138fd3188219f490b8c3a8f1315642aa954e8d3b1d7c34e44ad821630bc109841300e230d408683eb004a12b234ec66f189a042c6178213082601c461a810f021a0fac0128b050e8e190c256c3c5186e46ec252c0270833153c2ac8c451c4231021e2c2f522da0bba038c4ad053a12b41df83c5003e02d403880d51efe034c62285630ac21e22038c69d1882016c0858c2f095a0efc61e8213021a043c58283c50e8e0eac03d83eb104631340388c450a961ef442a821307d600947bc8419186e0f6c36f8bde80e3042c61784ad07560efc61e8c3b0d3a31044118c4d00b6084c0b7807b07d6007c05a85631862034c07a80f3291a2eb40ce89b31362129425080709047016c109807b07d6007c01280b50ab21ef405f8855105222fc3c98c451db2034c07a8c311872208c80982f71ef20f6c1768c369db331142ac82130aba15846218c490baa184a3c9c5592ae22eb4a7984c705561e4c3388c4a8d3b12b41df810d021e2c141e28747004e1a748af84b90ad61e22256c10f021a009458282a1095a3104343c69d0d4a1d1a256cb05021e043401282a10d363134337810b185e0fac24e86870e0a2eb47a684ad042a31242b385611886311476c94f29e9b156407c80251efe03846228c390aba15841558c431892312c22b85d5099a12a4a8a8867186e1f7c43c91511e9713dc47cc3db2a8512b6582869b0e0a2eb4626855900b619bc03d954709591c16626849d1d7e0ab4a764687960a043c086802505421a6c626801f016a034c3438bad2ae203cc6224687803e02d406980d5160a043c086802505421a6c626855900b619bc0858c2f00f60facaa394f5095b1e4c76584cd006653721f5c025160a0cbc1f58f4d189a3d2c15084ad185a0434087869a895b0cbc00f80b50d0e3d34626802507d63d2c150870501a61a4462588f9188202e407c84ad22de2eb4abf9213aa3605928b7c2a901e655728b2d51b02d512b6197801f016a1a1c7a68c4d004a0fac7a582a10e0a034c3488c4b0cde23e462080bd01621f5c725886f0f46426c262951b0959426e62280f318622eb40c384cd1e353d2e1c383ab1e9a313434383eb160a3d2c61c8331066a30dc61e86df077e0f043a38c2d1876044c6178c311a1a21027a5c0b51e953d3647c8c4107d602f4058832f004a1bf41a18337187a30e484d8c4308ae3b641df8c2d18760aa41558bad189606343388f4c9db3310415082a30cde3afc1558c33175a3b64625509b866e30e447c868707d60cbc012909b05420aac67d509b8d0e0cf461b86e3066e30e41a18c3d07d602c458283ab070e0efc1e08747185a30ec0898c2f05460aa46198bad0066063477048f987d645bc6268343187a0cbc00f80b52136310c2b280d30d0e0fac0128b05067a0cdc47c8c3718721b8c8b282a10d2e1a941b4836d18760bb49e487692ab206ac9235165a136310c2b283eb160a0e1c1e0829d26f1426e1f580b9016203e484d83ab242630f41df9165185a30ec8b78c4d067a0cdc61b8c39215e30cc1548bad031a3c5e0198f1702c545be013916ea4270fac0138343242545961ed909b07560fac05c80f9077e30b48b28bad186234340b187cf0fbe4f742b6856b189a312419e9151186e0fc461753dd87d6009c47c8c4d0d4612e28b2c02722ca388462251658172426c1f583bf185a0eac07c8c3b031a058c72587a3279213a40139165242731348b7c6a322bd459634383eb0032009437e833d066e261461b8c3905c650fc142958aa1370fac1978025016a0a8484d8697189a312c1a194e918791a1e1f580b50d0e313419b8c391e970aac62594fb1c9b1c74622468787d60cbc07c80250d0e158c2b6856f0ad231146208c4918863d2c15083ab1042459461685bb1f223934a235165804a0fac1978f4b05422c14085810f078a0efc61e941d24253d2e385868787d60cbc00f8025016a034c34382f5186e0cc461c870f2aaa3232343c32f003e0fac0138019160a4cc4343870f0d371a6c9ee4687804e007c00c933107b60fac19780f9004a043c2c88113185a14446178c430d0e19bc3518c410fce3d2caad47e7a2da39ac1fd4687854210e48b792ec87d702c419780f9004e006400f80b5186a0d0419f83330672313461e8c39186e3d0c62295192a7a30c45d6942507b64cc41f883eb185e1f9c8de8c330efe1c3c0198c490ef61a1c0878591185a14440c38c431e324f7c8a846878cde02f40588b050e8e1a643438c411896131c6a291651886144c89d47e7986a0cfc61e8341189a556c61a8339186e0d0462686e118861b2419f8c3d284a0fc461783db017a03e401385d522a21f9c43e84f708ae4c546205425986a0ccc61c80b5065e5464a9e8bad067e30f400f8c3101a63d0c6228339186e0d0462680bd0162009c0128b0505ea39b41b58443070e1dfc85f87031892043c8af8c2d284a3102a8ccc35068231342b48c430ade312419c8c37067e30f405e80b9065e03e4012870705ea0f6c1f88c2f0baa45443f388c30c253d0e1a08c4d016a158c7a150bf8ef6) (ReplayFast.packedGroup 6 0x185c616821100f6310402b83eb01f202fc72584a522c91a769f394c30d4e1d0408a46998d321a742528c3c8d3b1a743f28c350d2e312c3518c4d016a53a2460c55f1889208e1a4834f187230dc43b91ba8fcb01c461695410d311f8eab48c3c8fa70ecca7e47b5987a424c61b478980e230b400f80b50f111a76013869d09711e267da80f5187a3cfc1d98c348d3b01c461683eb01f2151c2b585650abe31246218c45043201fc7bf869d10d22ec4616469d80e230b42b5957318911a660388c2d07d603e434485470ad615942af8c491886311410c807f1efe55cc77a4689804e12c2259d43b000a0a22256c7d3229112960389569185910668538f1a85a31f8477d8241021f0ecc1444071804e0b44626810f136601c41688c4d06aa30d41ab8c3d06a230dc20c8fc0883f0eb461d441980e20b446268355186a01640858c2f06ae30f41a88c3707ba09041a58c3910ee107c068807b07d603e401388051df63bac3ef8ee905ae07242a886c90831043e03882d1189a0d5461a8351186e09041a58c3910ee0d5c61e80d1021630bc087810d07d62c1433786991882208c3f2828a85a301c41688c39068a0d1c61b8c35094a2014256866f1dc512b6252880500e20b4461c8347186a0d1461b824129d601c40688027097112960858c2f00e20b4461c8349187a0d1461b83dd068e30d4120841f01a20fac07c80271dd61f7c16b81c90d921b2c20cc5d30a22310a168c419186a042c617807106a630f41a68c3707ba21dc168871529b9127e3da8f2f0cde00d4ab14419804e1064143887700e20344087810d004e0064582849f175a1c5438d8c4b188a0acc7128c330966422224fc41f00b2042c617807b07d63ba403880d1004e12c462094ef2a0d107e08594f6878b53bc4b94071986212b462684a5021630bc10483c50d12310c2568c4d003e02d420f80d301aa01c461a805900f60fac07c8027004a02fc3de87e3118246ec3808c370d923ee21e2c3c51882107c0138f82878b1a2462184ad189a007c05a841f01a603541e28c3d00e230d402c810b185e01ec08783eb004e19f42ac8c3104121ef424f88c11e9a1b243804689895a313400f80b5083e034c06a83c5187a01c461a8059021630bc03d83eb01f200942aa8689188219f46188209017e1ef424f91bb0fc623046248c3722a223e43804689895a313405a841f078a30f4087810d004e2c1425c875f0e8e1a24a748c4a893f016403d87bd28fa3abc24f44ad803e02d420f80d301aa0f1461e8071186a01640858c2f00f6043c08683eb01f2009c0128b050ef61dfc3a38c49042a12b462185530baa02fc3df87e310fa45441ed869d05ea30dc8dd866f0e1d1a7636486431ef112b636e8f4c883f01c461a8789083e30dc120854700b2042c617807b021e0fac4e38c410ad615942b68c490bee310c62682150baa1b2c3df8e570d3a21f433984ad18961b1456e49c7939631140388c350f12107c61b854700b2042c617807b07d6271c626856f0ad2312462182150baa02fc45f8612938f09042a3810b185e0fac8b3867d101a46ec4378215138e312422b85671885272e3c4841f186e151c06383c5187a01c461a810b185e0fac2af8f750ac231046268c490cfa08548dd478980e2042c0878f7f0c2e31142b0855d0bee1e2475c8bac8f1330bc7bf8c450aba310c2b08c490baa157c6268c3103fa039461c950f1862039461c8c351efe31142af8c410cfa27cc11682af13964224619441f821630bca7a854700e230d402c810b185e01ec1f580bf0f7a3ba43df87e31d5e3b9c43e841f189a1e242b2855d1882311433e9505138f151c41084a88f13042c617807b07d6151c0388c3500b202fc3f187bf10fa107c6268ee91dce1ef475783c5187a03e40128c430d3a0bd41ed9151189215ac620867d08ae127c254469d988631342a3807b07d601643df887d1dd23b9c3648985095a1754624856b0ac23104622867d08ae12a42b984f2895b151c013801909ee13d422a8513092a30fa20fc54701f200942b6856f0ad231046248c430baa454422b8f4a878b01c461a8059021630bc03d810d07d603e40128413042612b430b87890fc60f142a3856d0ade15a43df8c411892310c43e85d522a2115c1ee869d09ed0f163c487e3095a185c0858c2f082601c461a810f021a0094582841f0cde1a646208823078a30da411c21307d603e4013824107ba46ec77181c90aa220142e98c431dd6144436482d6878b1c0c1e2441f804e12b476c8617021630bc1f5821300e230d4086810f10461e244298413004a271c1e28c3707ba107a4e3c059160a1b243bc87470dbe271a76cc4ad0c2e042c617807b07d6084c0388c3500b2009c086810f10461efc43e87890fc6104c07c802518923b6462185d522a20f7461b83c50d923de627b845713653b666178ed91e9b144428585fd0be13b6602c86c90dc2271e4e38c369047208c62485571367457c6204823960a457c62089b30aa2310a3c4c027021a043c256810b185e084c03d83eb00e230d402c8617017e151c4118c491012104c0128b050f1231042a88c43136619bc7718c370dc20f124d9c70f13631b743bc87468f132c143c44823960a155c62087898d32457a30bc01f016a03547bf80d30ac63112256c10b185e01c461a801f016a313425680d51efe)) (q (ReplayFast.packedGroup 6 0x2eb40388187016602f4abd89a9189630cc3488cb91c0e46c205fd1d729f901c61aa8357186a475c61e400f960a009c34c8c41017e30bc0888113001e151c2ac85570aa231346248c430bd626c4288400f82d6003c6248169189a072416884ad00e230b41f580f91862082c3e941698d3231042528c350cfa003c624816b05a212b40388c2d07d654440b4416b895a129461a8699188201c461683eb095e05ac30b8c4d0cfa462461e8349069e30e461b871b1dc63114406886f2186539c6218e23187d05ae06884ad094a30d40078c490d3231040388c2d01f202bc7bf8877188a30e43c4834b068a05ac6268c370faa19f40db4617895a129461a8071185a0fac07c835706a230f461b821707663d3a257c4ad094a30d40078c49017e30bc0388c2d07d603e42f58c4300fe12bc30b8c4d06ae30f410b8f368c2f12bc05f8c2f001e31242f58c430ba612b42528c350d3231040388c2d07d619f48c48f41187a1b2c1a78c36895f0344256800f189201c461680f9015e3dfc43b8c4518721e241a5834502d6313461b87cf10f212ba252c4a5069a30dc03e83eb068e30e443b8071185a015c1a98c3d042e23143f987bd10aa03e461887d3042e08dc0b08420895f02fc61786991882174c2f58903188512960078c49017e30bc089811100e230b41f580f9004a2c1416884ad094a313434d81c905420eac77a821729f9129625684a5001e31241688699188201c46169571175a401c61844ad8d323104038951b185912960078c4905a21a646208071185a007c05a8c450ac230c4069820b01e62eb40c3951b001e312405f8c2f0d3231040388c2d07d603e443487b900fe13046218c3f0bd6388a168c01f016a03547bf80d30ac23112007c0bf185e1834252800f075600941688c3506a60a84582811302221a6c899400f85a230d4252835300e230b410c8699188216ec05f8c2f022604441f580f9004a2c147c887d710de12b477a807d00fe003c61b8c43095e0fc4337926105421b8c1e08746895b1a6462088770c2e1a7461c8793189912961688c350d32310400f80b5187a129425680d51efe21dc6228c391eba0d1c626869d0f2719c4a1744ad987a1a6462080f900e230b42528f910fae21bc76b82d1186a08642dd80bf185e044402b83eb004a3bd4a97800f186e12bc1a6866f05421d841e542d185a230e434c8c410f26313433e87e50d3231040388c2d01f20d141a48c37187a0ecc2568f908fcb01c461687e50d3231043c98c4d0cfa01c461682190b760fac0b4479385a230e41a581c90f2630c20e4c0bf185e009c012807d00fe30dc0e48c428f270b4461c834b0c2e01c461682190d3231042dd83eb01f21f4a168c071185a086434c8c410b760fac07c887718621e4c62682d10fa7343443442d1804a01f403f8c3718860b443708bde8f2721dc0388c2d04321a6462085bb07d61c1633e816885a302fc6178699188201c461680f907b60fc461e83b31f223aec80941c98ad21b8417a81d70a2105a6814947b095d02fe0b48705189a02fc61a8071185a084403d869918820fac07c801f016a0d2c30b81c901a654f407a8bad186231140c3854b275a3b443e98c4883931c146268071185a084403d86991882015c1f585470ad215bc2b187bf18863124622886f08ae16ec41084a682d301c461680bf186a550461c81c9017e30d434c8c4100e230b41688c3d0f2605a45d688f318611e4e61c887712e50b460e48877017e30d44b98699188201c4616801f016a151c2a580d3188a03cc5d691d71861072643b8705189a02fc61a8071185a084434c8c4107d603e401380d106ae0d4461e8c3707660f741688973039215442e98c430e121442382c0bf186a01c461682110d3231041f5867d0ab21e4c47c8c3910ee1c141d98823187923e63c98699188202fc61a867d00e230b41a28c372a36453a3c9c699188202fc61a867d00e230b43c987e5aa821a723c9c071185a02fc61a95410e0b1a64620855900e230b410883eb00f602fc61a867d1c9d1a7634c8c4100e230b407c801f016a03547bf80d3188a15842ae8c49202e310a05fc699188201c461680f9003e009405a80bf0d3a03547bf8877188a30e41a38f3f1eba3d5c150855d189a31241d582ab1886312c33890168d3b02fc34e8071185a1c141a98c3d2ad225ca382c07b00e230b410883eb017e1a7434c8c4101f2009415083ab0fc91a7634c8c4100e230b400f8025016a151c2ac85570a9631346248c4506aa3d5c15080d301e63b7c5d640bf836a02fc1a988f900e230b4108807b0d32310402b83eb0f26313434e87050ab20a9c5d688c5187630cc3ce818d1e311e4e3c98c45036a02fc1a988f900e230b41088699188203e400f80b50d22158c62580d31862426c079879d175a1f340c392128f2706d405f835311f219bc0388c2d042201ec34c8c4100ae0fac2a587930f7e3134437869118961314ac1955a91f31a6403888770c2e30e4155869c817f02fc62588f910ee55d247cc071185a30f405f8c4b0d22313425286991882156447c49738d3231040388c2d11f301ec10880f907d61f96a8d8ef4817f30f40da8699188201c4616801f016a1acc34e83550c2e02fc2a3854b01a6311484d80f501e630c43ce8c39175a1f341e78187075655ea05fc0710d3206d4359869d06aa) (q (ReplayFast.packedGroup 6 0x47f41f883ed23790a3614f8c4b00ba02d43f28c39055e0aa46198c3b186a0a3405880af1efe31140898c4d0ce645a4404885308fa108447d447d8fca30e41578c33055230d405a829f189601741468f7f188a044c626867322d2202442980af016230ec23e953d08430d2461e83ad084111f662087e518720abc61982a9186a02d414f8c4b00ba0a347bf8c45022631343399169101a21bc007855d0ac2310c6248901185a42240ba428d8fca30e41578c33055230d411e80f1053e312c02e800f016a11f4a9e85470d5602e47a18341067e31146268c3d23ea10b42b78f3d1882310c62484c508ae12a4435886d117e3abc14683ab03221852355c29f189602d43f28c3908fa54f42a382a9186a30c402e86ab189a044c8fa856f188a310462484c50cea083ca3e46ab853e312c05a87e5187211f4a9e8547055230d402c82af186630c433991691df61aac774820f1892158486046ab989630d433986fd00fe0fa462185650d5511f63f28c39055230d461d829f189630c4197834b06920d146268c3d186e19cc10691bb0a9e156c23e8c448fcb0a7c6259211053e01743f28c4501e602d4405855f01a60d641aa82b9186201743f28c4501e602d4405855f01a60d5c61e820d06aa30d41a88c3704820cbc0078045187605f41d68fbf05123b04617880903c6214c34ec69d03b1202e3f28c4501e621dc618805d001e02d4620880b104231342b180d306aa0d441ab8c35186e30f403e82411dc608348b888090aa2155c3fc8c43189208d40f19259185e3efc61d4821853e5422405c0f3053e312c02e80b50cea19c461a8c4d06aa3c0a3f2c29f0fa71c84625429f98620a7c616820b056a0ab41598c39186a30cc61d8d0d24520ec48e788090ff221dc11b447d9892244c4aa442d8ad2471a14fcc31001e02d40ba842d08fa3104622951d18860a7c61880b5041e08246249539185d11f62168c41001e02d40bd880b188e05f43598c310566068c6198c4d12aa312410785b3056a30e443b823721121fdc773916a885b003c05a817b188e30c402e847d1892083c14f8c450abe10b214fd51f0ae20a7c620847d0c590a7e14f8c3a8f7305f40ba429f98625474621800f053e30fc02e8047278208ec91480b50f723bec0bd83ab055a0a2461a47b99efe1fdc4898236853f12ec618951d1886152c02d92291efe311c61d81a1055a08dc61a87f70fe6541c462947d189a01f4337829e81d3310461a80e90f271c6c62647898432086caaf46e38d7a15b462682ab2aa51a562b586bd0ad630e425c845b187e00d42318c43188e13742b58f7f00da1c6c62683550d291af605a86991e7d1a761ed90128d3303d4a608c448d2b1e7442c85491c5230fc85484550e3613cca198c4c8d17132c26b8ea48c2f38ac61f44af8c7a19aa1f5d01b1885068e1f58c4b0ac630ec25780f3175a185c61a8c39001e02d462381b30d1630dc0d18ea928a20eacaa4468b895e03cc0d98c470ac630ec5d68617186a30e4618819d018a1a2c337868f1882132c91f89af2ad6556c226468b8366311c61d8bad1862067471a86c7056e09ac13b866105da30fc99684d7135d185e61c8c31033a031443b8691054e1c3c61986c91e3252243ce8e07109e0eacab08edf1222557a257cc3b1872158c05a8c47095e034c623805d00be018c5d681af214e3104265891483470ccc43b81a2895f21dc197835706a20d5461e8c37186a0eb475481a39df63b1c412879d06be0be461982b3175a068c78d84d7099630fc62084ad88b64862252c6030af50fae71a83eb00ba017c5d681af214e24621f5c0b502250f5e02f806510ee30e47bf8c45016602c406a80b505223d7447d8f5705a231346208c4910da19c4757951321da0014019828b18660a8c61a401590ee30e47bf8c45016a019414888fb188230b4a8d90a7185a21dc61c8f7f188a02d4032829111f6310426680b3015e02c41eb8c491eae018461a8675002a54fc25443d7a14e30b443b8c391efe311405a8065052223ec62084cd01660f5c168958300c219d461a43d7899a21ac4378e4b0f4e47dc001806e85232eb443b8c390166003c05a834b068e0d146268c35186e19cc771829118821334764817d02ea429a148cbad10ee30e41a48c3d0522072461d4291985a429c43b8c39068e30d41a48c3d07660d2c6268673068a30dc7718ec70f3a20247258f7f188a02bc0b1800300de136490e8c3e83932eb435981c9057a30d41d6887718723dfc62280b301aa02d402f8f5d189a19cc5fc8809101a3b1c41f886f10ae1e741688361188e068c270806f07ae1af4764802d006a0e3c3278c41187e0a141488e2a85a302d406a8f7f188a21dc61c8f5d189a23ec0698c410aba05a422b8c42839321dc61c8f7f188a035405a8061068e0a8c1548f3f1eba23ec6198bad0aba313462080331886133422b816910de1e9ca92806e82d73bf40e4816b186d07262aa9575049e0d4c03f800f06b221dc0e482a71c0e0efca858c2d118a084461790b507e241f4a7282f50de60cb20e4c07f016a2c1434b868b0d2a310402d88c52ab25444616416b8d9605acaba41b783c230ba0b5d0852b1905a62669082822703d47ae407198622eb40c3807129fa02cc05d8061017f1abc61a4071816a2f046188bad187201c42a380b501a602fc61a877f1dbe) (ReplayFast.packedGroup 6 0x2d403788c51dd21e7477d8f1b051205f41d9816782ea30b2037c28d175a131c00a8021186a0ccc43b800f016a085c616806f05123b1c3ce87b91e3501be010841f1869008600a835900420d54626806f29e63112065c20d186101be0108355189a0054a848021069a30dc1aa8c4d002a01bc620869720ca032c621406f80420d3461b807d06a630f41aa8c4d065e005443b828d175a01542ac806f02ce310c98e845d0a4a388c3649223092a53e402987bd1866204c842416780420d3461b8355189a0054065c87706b21b2c153948880df00841a68c37065e00541468bad187e00d42608877051a2eb4153806d18661e9417c91ac8043018405a8021188a3b6c62180cb00de3102065c021188a018405a8f5880df00846228061016a01bc7aa8c4880df0a345d694ef0aa201fc0108c4500c2005443b828d175a01bc62581a3189a0cdc0658f2f00665632065c28d175a003c05a87890436086461e8c2d02d605cc3ce817d1e3501be00a80b501a6158c9084021802a1f4c00a835929e6059c62640158196311461c802100c601bc00a8c4b016a0ac41558c33186a05a43ce8ec72aa245a461b8c4d0ada3b520b4c28d175a00cc7eb9516819730e4010806300de0054625828d175a02d40d1855f189a3b5461b833d055630d412082b1051630ec6198ec700661e744c74021802a312c6888021019631041468bad02d2310c79c8c3f0982310400a8c4b019600840b48c431e7230fc22981a3039231320b4cc41002a00840d18c4d1896115c0b481c99d9a565a0b4c28d29e10406a77878c8043032c620806f016a31140108c43020230dc76a828d175a3cc443787a7098e3dfc6588f1a820300846218c41188a00546258d1100de0a345d68bed1e6100866208c450a960a345d684c71efe032c03780b51e7e30d4010810127ae30da080c06f051a2eb405a83451daa0dbc02f8309185a30ec61983b102d1008606580b51e7e30d46208f7f00de0a345d68101189a0d2c0698021039230dc37082f50856282c61e41c98a960a345d684c71efe4f5a080c3410201032e620806f002a032a080c28d175a3dfca8040cb81a2032c625828d175a02d415882ab186630d40198101189a45a44068ec710de1e740c88c451eae15746248c432a26430a0c8c4c72a2d04061468bad0066003c05a81a30ade31146248f7f2146131c0c883ab02d101be00a8c4b051a2eb400780b500de30d41588c3b186600cc0e4829f188219f433f867905a231340d18f85188a0bdc7bf84c70a96341c132951718921e743cf88651d8e21643fe9419217630f41c883d70ad2310c03f8457288e3fac2dc85bb03221f0439883ab11ba0404754832687af19f4626834b0cde02d4582870f0d921bcc78a8777061630da14fc66f053e2f4c622429f851a2eb400a8c4b056230cc019866f053e151c2b2856d188631341df92cf187d0efe2b884d319d61154a8b86ff0f3a2164279429f851a2eb400a8c4b056230cc019806f186a30ec33780b51c5230fc26995170f3a3b1ca0c8c3d06923f620e4c01500de30d405a829f06ca072462282d118823f641468bad00aa151c2b585650ada31246218c4d00fe0d0475e42d1802a01bc61a8365039231141468bad18960ac461980331876131c683951718921e8c3fc841b18610a7e3ba8771051a2eb400a8c4b056230cc0198c3b00de30d414f80d10a8e07246228f7f06de0bdc19582c305a2310433e867f0cf2131c6838c4d2a2e099462485690f3a1e7c621886510b21ff403f8457288e42ec7f585b90b760e443e0873111ba0404193d38d0baa13da168cc450ada1c5c626429f894a31143ba8771051a2eb400a8c4b056230cc019806f186a19bc05a829f1882018c7148ed5187e0cac269836f2a2e0d2490d429f894a31143ba8771051a2eb400a8c4b056230cc019806f186a19bc05a867d098e341c626951718923e143ce832b10ca3b5480d805f188630b42dd94468523552c6184265847a00cca8b826510021e920e4c0b50346313433e8f7a80df50bc00ac0b5002a01bc61a80610d7a07246208671189a044c72641c98dc62302037c015016a19cc33a8c4d18820d2c1934015802a017c0308c2d186a01bc0e49541126d072600a806f0d66461c4c1406f802a018c030805f0d664914969806e82d34fbc019954c80df0054030828d175a30d402f8c2d187606341d881af121d005614f8c4d051a2eb405a8015186a0b4476a80d3186e0a447718ec70f3a56441469579175900560e4829f189a0a345d6800f016a3cfc1df8c41099a0f5c622855d1886115c0b4886f0f4e0a741518c3300661aac037801508fb05f40b943d79efe1aac64643bf868e02d423e41c9816a12a461a86bd068e0a8c61981c90d56310447d86e3188907261468bad016a00541eb817d1876364c1df81c918791aae1468bad00663514621855d1c9912a614f8c4d051a2eb405a834105a23b540698c3705223b8c763879d095231042ac842089530a345d69565051a56445d642d186820a345d680b501a2151c1688421188211f647d871318891086266878c85a30a345d6800f016a005416883d710da05f47578fa502e50a7e1468bad016a044c1a58c4501a63dfc2a3856d0ad215bc6208c4318923cc403f886d1dce3abc6a2803318660a8c61a90bd1dc630f461b8707215e)))) (q (q (ReplayFast.packedGroup 6 0x31341998c35001a031c58286a307723832000c001051a01c400680f700ce310c037810080cf0054616828d0aaa154c0334071800202ec00a8c2d001a0354062828d175a02d407a94df188a30c4626854d00e2061c6248c350efe1abc61e40bf8d4642ca038c06f18820a345d6854d0a9e312462686a30d2901be00a8c2d051a152c2ac8557188a019e6268071189100861be94688003561c00a8c2d2a2200040338c3500de008461c8015185a003406a828d175a0154765802d000600d40198ed1187e30cc1d5816280df003400780b500fa01fc03d8c37188630bc12783f1216a41f40f085e51a09019e00a8c2d001a03541468bad1862082c4034021802a30b40068c31041603d462280d5051a2eb402a88c50f3a0082000c015185a003406a828d175a30f410b8c31030e02fc00a8c2d051a2eb40068001187230c40c38c3d01aa0a8c6198033121201a400595808003003406a828d175a015400a8c2d187a085c0008ee91df63b5c46287f30f3a01bc06380cb187e057c61a83b30d5e393c25980e90cde019c0c88e291881057e0378015185a30f410b828d175a015400680d5000223143ce80cb187e057c01680331866058e123800d018a03041468bad001e0a84337802b2782116c62182a71882242c625415f802a30b461e8217051a2eb402a800d01aa0004abf8eca81970a345d68035019500060378c3d002a30b41468bad0002002c065879d0f9a30ec0c68ff68197003406a828d175a003c05a829100d101be61e806f186a032c0af8c3f001e01f461b824f00fe310c00680c128ae30cc00583ab002a30b410b80d5051a2eb48538f1682bf032c0058001075600546168217001a03541468bad02be30e407a8c451862134c0c390cd00d5057e065807b185e002c1d58015185a085c1468bad001e02d4618818702c63c343ea81e310aa1a72074c015185a085c00680d5051a2eb402a800f016a311407a8c3118720f3c8068c2f2a6e394a065c015185a085c1468bad0756032c61c87d11875032e34c800c80df00546168c3d042e003406a828d24822eb2010cc4709ba551200ac28d175a003c05a953102e9003600a806f1882032c622816b00de31040108c35001a03a46168217187a02d40319093186e057c3ce8ec728a230ea074c0cb188a03a40378c4100c600540108c3506660a345d6800f016a05ec1d5815f0f3a3b1c7548289051e30dc002866f20ca38a40698c43187e0d441df8c4c82bf032c622806f18820a345d6815f187e059e22d84b0801b032c62280e900de31040318015004230d4199828d175a21dc05a8167186e05cc61f803509a6057c797879d00fe00347638c4305121594849841f187905ce0378c4108b601bc62084b1019631140378c41002a05ae2b6879282cf032c62280e900de310400a8021186a0ccc1468bad10ee015403e91bb1dd219bc3d0815f187e116c8af879282bf00d42699516819703a40378c4100c600540108c3506660a345d6887700aa02d42af815f0346034c1a88c3700fa032c77491bb0f4219bc80886168197057c0378c4100c6157c05a80d306ae032a0afc06f1882157c031828d175a00540108c3510ee02d40b580cb212630dc0b9866f1c5630fc01a816710f61e8477d806902be3aa20b3c06f1882157c0b9866f097211440b38c43189a02d4031816b0196424c61b86cb01d213cc0dbc5130af505ce0b38c43189a01bc620855f016a018c0b580cb212630dc3658021186a090407480150666003c77188051dd621e416b83db0af6144c27a85d3038206da0b5c167188601fc0378c410abe03a40318015004230d41998877016a05cc8dd816b0f6905ce00a8021186a0ccc43b8167188601fc1468bad01d201bc620855f093e19bc3458c4682d703a400a8021186a0ccc1468bad10ee015400780b51cae393c00283ab07663b2c23e8c2c8197032c61e416780de04067bb8c4081d301bc62080e9189a1554a9440e98202312400a8021186a0ccc43b828d175a03a44cd8c3d00de31040318e40820300540108c35066621dc1468bad01d2266c61e806f1882018c05a854d0ab6154c6228c4d18860d5c76d40e9801e02d4080406f801e02d403780bb01d204060ba952b02f501be0108c3500de31140b3801506660a345d688770201057e1d5800f016a05f40af954882cf19f433a81a3189903a60378c45002a008461a8333051a2eb443b8c2d01d219bc0b38c4d0346133421085571892546ca7e83b317de20247638e4b0f3a4514001943a82cf0a345d68015004230d41998877078903a66168015004230d4199828d175a21dc02a80e9189a19f42ac870507d2395c72788c5000a05848ea40e980de311400a8021186a0ccc1468bad10ee068c33a84cd1216310c80d8c371dc63b1c3ce841880df127400a8021186a0ccc1468bad10ee02d4a8180e9098e152c626878d0cde01bc61b835101a6017c616816702d601fc1f5416b80aa23147748f2f1e761e7477d80051e3605841444167842e05ac61e406f804230d41468bad002a540c626849d01d201bc61e835702ce05ac7e78c2c82d70864aad41698bc6076a0b3c021186a090403e854b051a2eb42638015066621dc02a800f016a23147748f3b0f3a3bec78d828902fa05840b3406f804230d4120807d0a960a345d684c7002a0ccc43b8055001e) (q (ReplayFast.packedGroup 6 0x331c3fb4ceb9d160f8a66ec0530cc23caa665c26704ea00aa413c0e5104e0d7a663ced71409330673194d4997f45f46064cb5996a3ab408f811d146132d64e2899d024e269a658c7851923087c382433b867e0cec6cd4c8d9aca325c0f38edc9913400c15b4c7f9c0e0a841aa922298af44ec2f74c53a1c20e62626c73f0e721d14ac9410d821a3c42625c7d50be9312609a81450055282e1048a0a91db190c476447d870e11f23f2c2090fc91b8e01a86e2821f0cfc0874c47898a533a602c4011809311603e8cc09887038478d4c418d82519a520c0251481008e327802297bb15445ee44f58c0613d261fc54b1e0d30f607a8f849877181c9d24c398bf252c261bc1a91cb130d63218cca934b035c4d24185830a4f0a619c5b3289d30c60f2944480c30184a244c2f8c0645022efc5fb0bbd30b63778fc2984708747534bf98d8a41625f7c0ef20412fb630085b09447171c5114beb9cc63fea5f0c43b27f92f5607d8f229787100c6dc4bc1870e4e1a520c01914812ef63028cc697630ff473e4bad88b611942d74b059eee48742a04a3b809e3a42505c0d9297d28161088be093e7180c31749cb85f62faa4e3c55d1e7126ce0238f5f19ea14cc7968277092a124422f890c83eb087c8494169844204140fa8168888b11143bb49b18bd6390a0c5c18b1e1526be39e923c84cb099468084cb098612f460d426584ca26bc26b84cf184126be6f384dd183109961328de893534a2c732499b8df2454a4c7c4131801260e204880892e709245ef4955836a17d2146c57d24d60a323b2c9550eca28ea4aac759147524de1bc8c009207240c936492fa76e3ebc2d5491b8c0a102483a90d0922b05040d94913822e4e42488c29d078d243e302862892171be449749098e9a41ba481d0cf113109961328dfc92031bdc20383672575168609385a091f3049c0f648f38caa43ec43b48ed8e06403c37686f31c2923263b093b49183181c2d448bf80fa3c023e9c7d318a6315a43dc161076d21de1ba839890db4b5492b48578d8a461a42acd9b07ba367a429c2b7109f0d4c150483f8482470a412c40525ba0e82411c4ef22721b3a410c6f122a512be37784ae90270de447b480d807611eca42809090170984464882d260a1952404c36d089d201e10582309003065ca4147fd832e3e223f2c19328a51f8e31987530e611f663af861d0e161e02193c567064d018e03193888fab07640ef82210bdd019e2aa80668fa702046298d0905fe34623e8c46709611f1600d802502a51ee61a98fb68f6b0094014934912ce125a3c9c149026e487a059c5cd114e22a443287f7094e02ec05982308f1b155c2d984a7274e17323c4c75f0f091c167be87848dc7135ca218ef91e8d1af60cb94831d6a3e22357c0fd0f891aae2a9909e8d43080c02482008d3b4064a23469985964cfa34ac47927011a2e30081470b561d142c5858d177919fe20082e3295e252495346178da243641f045e38de64a722dcc10503b5153e02480a6834b04741e981a50fb243da2a3c467096914fe375832b0ad2457200ad231002913de378919889eb1ccc8cf44b980520bb41798351242912ce502865489531bcc17184010655127e656877688fb1094960810b079510862c593e4883f102c99a83a6883719a433687430ee60e9a20cc4790ca50fae3b9866a87af122c90243d5880a0ea21e7c37b02860e921e2c2c307c10efe20782008773102c1398fd4872315142a0832788ba144216bd1cd07e50b46013801d02a10a7e2ae85290a1902d605a8c9118fe0be46444291852232d4692819917a90a461488bc3031a3372148c1830302304a147c3fd08910a3639e874507950a26250868484cb34042698c22849f190c31e86c684371be42bd41c989de4e6c60341c5867246ea0c7c1c5031d068e1ba82611ace0b2c36981e9073106463a7940282f71bdc33541738dfa488a0b5c40d1235058e97381aa82bf1bcc17186ea8203140c7e340e981de0292065c6f921fd030637b827728b902f60f58cbe8173102422540b5816a36ec17e8d96816b0bfc17d8d9080e3039c7e8406f880a3a52033c455213100569168ab0801f1bc4807400d8a5a432a000c015185a02e43f1806f186a0054616828d175a30c40c38001001a0354062800f016a019c1518c3300664aac0348c370f3a093c3e6807105560db484788ec80cf02e41d5806f186a0054616828d175a30c40c38001017a003406a8c3901ee0cdc1988067189a30dc62081a31c0e3bdc359866f0d42310c804917329fd02e60378c35002a30b41468bad1862061c000800d01aa003c05a80b9187203dc19b8331066a019c6268c37187a31040d1824f099a3c6c038879d1e6a30ba05cc06f186a000400a8c2d001a02e461b92ab191902e605c8c3d00de30d400a8c2d051a2eb46188187001a035400780b5049e01c461793bd1dc102e600680f5188a01bc61a8015185a0a345d68c31030e000405e80b901aa0d0c9de8c4d00d21e741ea919c80e30fc485a907d03c217fc682406f802a30b41468bad1862061c00080b9001e0ccc19f8339187230f461b806f185e0fc485a90af03c614fc619406f802a30b461d83b1000200340608f43188a0ccc61c828d175a30c40c380d51f4e3b8472580330f4630cc78d82b109be312a033c001066a30f41988c37066e) (ReplayFast.packedGroup 6 0x1c043ae88ed0d62119c79a475d8e7a179c3c0470199f630d471888ec8db72a6c36d8aa28dbf06fc04681ee8db7005436384910db6095400a86c714c615f42488ab108f219ee55a8d6b1e76233c557889b037e167c52a89eb022e080212ace3504aa1db43b886df0ebe190c38191b50e8e1e0c3738e312986353c944829d055619ea36fca9b04aa2a8c363801509221b6e5588aaf08f235ac53181bf0bc718144f542559c6a2a6c12a8e310bc61b6c02e86431c621c0c944829d0ebe3f6437385670ee61e0c3dc880927f11b6e3218703251233ec155829d1c2a19ee3af91330f063ae43dc45e384aa38c45578aa30b02178c363801509222ac423c8d6b1bd636fc53183df037e2ad45c686331d62295433d87770dae37ea2f1c6e10db62a8c363801509222ac423c8b8d1ad637ac6fd85e31c2a36d433e8a5f037e29543bb45e388f22e3453181bf20b1095671a825487bb01743b9880927f5095612a8a9b2222124455780150d8e2ac455186c90b0211e46df8a9d1ad637bc2758a6307ba0f7c6f2877f0dda37ec3188649067a3ac47e98deb0cf61c044db425584aa2a943ae87490eb22f9486487090dbe0bb43a385e306e229cc53c8a7b14ea160423c8a7d0d6a18cc758875314ed1d7654d825514422abc55286c7002a12443ae8ab103c62ab452c8a09037e02346b58d7318e6145491b8d74955b11e46b581bf14c52a963af91a88ebb124400a86c715622a8c70a86c908f237946f78a9d1b6a13ac276833f14aa1d7436c8dfb1f4237ac33e920f0e034b8c3804a5593d6102453f4a2195362ab454d86f3236a3644363801509222ac455186f308f21d765c6877684ab0b0c20982550e921d646a786f30bc606448da8a7914f629d42c08a55144229f47c68a7684ab1d741a78df905da09545968aa5155d2cb6981876b23692a961a782ed0c96095424880150d8e2cb4372876b132a1df45524b2d8efe42fc5968b9d0baa2ea26fcca9b155b1bcc5568407236a2abc2488aa30d8e005455884791ad606fc52a4aad8de6124456287350dca1c0c38380150d8e2e745c685190a2a2c445d080ef0af51d761a7875d0ed61bcc4ca875f0eb238cc3be8aaf002a1244552c943153b37e46f785d51ad5278e2ea8aa48ebb0d3c24889e305da095c12a877f0e0642fc3a4875c93c70b8454e87490bc61ddca7289e2953b124482c87350dca1dfc381875d802a1b1c5ce8b2d17522e342ea8aad0eba2a7282ccd910eed415e17192fd02bd413624791430b5d40a6056911b009612ba810c26120ad27a62fe85030202265c2f949439546250c55846dd80ba1644a2c802a8bdf17e430d87410e7617bc36e901093b3276413089e89edb01747b650198bf63fea7d4cfa91545405e0998a86a0271c0ca1c50118c361e02543c05d150d3f1630e8fc4a01b1c243c15009a63e1cf42fc925f0bdd401e21790d09ff7186c3144ff7828e41427f5c75f0f121e0420986fd07c21cb43684fd98e0644ca7ebc48311813f461f881dc9f8701740a493369e7f03d479f4fc1820605d27dfd37702e928fe31b8a3e9f73114c23d4fa7880a11227d2c27f065908e63788603208508ce204844e82d705340b587450b5502be11c80af04653e462bf895c920711dc31989029f070234183405d9c6a017248cc16106e64c2a02fc74b0dde1dda02ec05f00ba3e0c0d889189f171d149194f8380be01740c74f818bf641327bfc73d24653df62a584a69ef7174c2844f798ba6071a7aec7450b5d3d6637b8d529eab080486381fc9e9f1bfc3b24f4b881e028c37c832c9e87083c1184f41829a10345fd874507453cf6321870325113cee31986b50ca53ce63a2859105d60fe20d1c8c711a2210c40f883503453cde2c48e0a9e6b1d7c127870322663e6c3584f3188e64f8a793c7711e293c8e3ab8aaa988f311c614942d1bfd3c66202844e87ab051c1ea840521ae06ca78bc2a729313c5637286eb06a22652626c34f1899311e8d28c4718493c3637a84890c0e476a785c6090b6128ee3a68eff0b4a28ea00fc027003e41fc7c58fd49e0f1aec5314f03a53e2b82780c76f089d3bde40f83009deb02340004ee18dea468276fc4bf29993b766fb8e010976380a2d0c5a1024e314a76cca8d0b8a2a222f3c5e70ace4eea768c87900cd3b3627792e49d9738242d74a858b062a1223fc597007a11fa764c02724b13af63a385918b223af2760c605077d3af62c7802a9d77101c2254eb9880e113a75ac6370dfe4e126a5cd4b29aa19aa757c15f0ad240e2756c63d1b7103de03a80f69d5330c49ef8e4c9d4f1bcc32582e10dcd3a9620082e31e4d0b5e16b83fa995f087c1f78cae9d231d347c04e7d88560ff41f94d5180ba010c6a84e59826207f26f1cde328aa36b2729ca491356171c5254e4f93fe27f41e989a09c9b00c406f819300d1390e2058273075138a621580b89c4b1d142c5858d274605aa20cc47925721062706d1552442523c2d54dfd8a82482c29d4de78b0606fc4114dbb8b8a399c43984e29b7309dc0bd4d978ec2186c3c24d9380ea0ada6c8c40f080e27926b2c43f281534963e886b09a33333c3a0903c9a23192c12c4d0d81360c8a684d0e118190e463ba877307210c7e11081dc862749a42078313063e421c82e8fc69a0f211c44b8c0c9a03009c00e815899eb06fc2c08cea998f))) (q (ReplayFast.packedGroup 6 0x187430d8aaf0b06427c52283730eae433c52a8a631d0a18d431990fe94ab0ff422583631b7e422452a8be0a19f2aac2c184130856298c8678e8ca13f10bc924811308991d760df935a88fb2ac46b9852704a627ac4df8aab213e28b423e8a4507a60dcc3ab9101106220ac41a88cd106e210c6008413220a298c86783e7058611243b98407141a42246b392570eba2ada882d009155e160c3ca87e30c6a43fe55a8aa5156d11f64df89eb023a2aac217912d0c1a186c557858308fa298c1ba90cf0bb222d4417839928ee422284fcd73080a11246b9840528c6291412986012086149c4f584130856298c86783e3108e232c84f90fea19f06d40df90cf155d4406516811d21f20e6c5228d31211143fe6b9840528c62ac412986c7156a495c12d8e5b07520dfc0a78449109e423a5f1cbe30f0543b64048feea1c306fc3068ceaa1b33efc1e350cf8b1251ca866c11507ae00aa7f6c0c51fd9430e1b0836901a52f1ea4a862a830706340c18bc68a4f35cc9968526a18322243c14a2783960d8a29cd1550a7124667b686ec8daf1d5c1e989188a73289c3c2452784a635cc36b85390272149a85ec7830696112a293c4090c121d343bb86f121162edc29393c503c242f485fc61f0f11149e30d93f50a4e177a85ed3c503c2033406790bb8c3e42a63878786a14f4f140f090a38c3e1e12845c0990a6a44bc30e861f01a63bdc1b2912a8a731024304874d0eee081429c8f0aa0eb30ac0c68d42944f177c9e246d79ae6102412986090e9a1ddc83a86d70e7a289c09c814b14e6422c897861f0efa07848958bb701da44a2845d49520be421e0f08bb6944f10249ed8bfb2196030c84546d7881218243a687770df6421c09c814b0dae428c30f81e1144e2eda36bc61b20221b5c2ef50a3a25e1e1482f93c5176d421e20486090e9a1ddc9fb90a30f0229dc3839086a147187c845509f8fb20f7283acd73081241d4539890f0896187430f843113853d460698f512755426e0a08609040a18bc7968f0aa11342245165099802a1b1c6f0508f857a423c15c5093857a0ae4023908f81e201da0b1c2b302c54236a5c87d088431d042104d258e821d14692508b8c124ea49ea8200a11309845065087a25e034c077900a977b18245de890d02823c2c3178629009a14cc8aa8f54a1071f141d3447da0121d84960912d08fa187c0ed507d86da3cd283ac605121e4094317861d018a15ea831c6210c5d417682381db07164c8a82cc42b07fa34b2812c90f2756187c6df425384a64cb46b950098c36402279cc0ed0155017602e8f389477017451d4ecb80ba3b2a444c05d11113fbe02e93fa9d7b017475e459180ba1642712c05d1c49332e02e8cca9893017462441f580ba07d248dc05d12351a2e02e868a883f017420f47b580ba1ed27dac05d243d1e4e02e87929db7017476d4fa980ba422a089c05d02253e3602e918a9eaf01749904f5380ba4e2a4a5c05d1295363602e8d8c9e6b01747a94bc980ba2f22791c05d26850d8e02e83629def01749fc4bc380ba2f0a76ac05d2781109e02e84269d9b017499a462180ba188275cc05d2655270e02e89c29c8301749d14e0980ba4cc24b3c05d12cd37e602e8ed49be301748494def80ba418a6f6c05d2049379602e8e409b8f01747da4dbf80ba3d5a136c05d04d90a0e02e828281a70174069402b80ba00aa6bac05d1c1135ce71a8a7e9ab74f341e54be586fa50325d4c6f903212cb67b69038955b186c4c04a9d9216208401144f98c3651cc27c85f294fb224c1bc879494f73ddc35849358c661d4c49a4a799fde17ca53bd495225d094e539825294eb01743af87d9179129ce2fc8ffa94c3104c72a4a5f8c6e440252ec2f517be0d3c3c14a5b8c864fb2510c413154925163788d5a84a738d4129467b8cf643ca129c25315450f86202825586ce113a129ca7f04aa2ac45318aaf0b020f845168375128a28341308a5504a611243c284090c1a288252ac7510ebe2ad4319893484a7160452a8a4504c2104c129805d086210cc3108a5a84a727ac7d481bf10ee094c1f14a5b80ba10c42198413225e183430e8ceb036a409252ac261085e44b43068449081228864f58fa9037e29524a2c4071a62291452c8407155e28844f5844900ba1db42098433086233d4310894487c31d3c2029463148a296450685810c061ddc3788ab70c6a0b2c1f084131f4d0f861bc83e1108e3c8c4714a598df2384252ac5d924f621da510c4f50146017489f80c3019e187c5e4475d9aba2ad233dcef711a10f7e31a84ef0b0211e476692ad220a22641ef9294893713bc24d461580ba11242198363089d095671a8a9b04aa2a8a2f1c1c103863b1212acaaf00ba095424885e3156211e430a8f0309de1f64286871d0e3e1c446f68dc71be25254089461588f22adc277872909361c5c89245e3802a1b1c3ae8ab1155e2ad42c084791e7618540da81bf0bc619ea30acd6b0c2a308c69b475d94c2297452d8a5f09de11e437f849a84ab38d412a875d0e06190c3af87810f06089c8aa93c5211a009c3a388bd0ed61b923aeca9b15460954363801509222ac461184791a6e2ad423c81b51e762abc30ac8cf1136231c7438581205a480c2ec859f09d616d410c81850fae230c30a42559c6a095236dc0252705095612a87450e821cf439b86db0e06) (q (ReplayFast.packedGroup 6 0x3d4e7da8f52a50318c494053c384b60c129e0c0a50af218ba9dec3550f054e5e8ec903d026a05144a5505584f6415482543a788160e9c13f917b0742050c9cb5347a68e5082141c14705054eee395859ea68f0a04765441f8c6219aa1d3c27f0df20e9c20f8743268d107e13f83a7083e1d0c93453ad8e9625425efc485091a00aa1ddc73f17be0eec3c153a78ebe4e966578746a2e752ac8b98cce950728a454153a38c6a3ac29cdc4891f010a0e24491bb18760a0c9025397890a3b329c8c25b28b94e368e3945ca717100c5de51318c0a103c102809d20ee24348988f0aa71342040d653878b124e5c44a449b88f2126a712c6091c49465e0a581391295032e8cb8ed50195486e06082770dee486a9c1c08d0ae6148a9bbce07056d0d1e1a382a0a6c7039c0bf521b864a0cb47039474a37740f48dd91d897ab035c5ea43d78e8a0f5a80bc37d202d2a763058a9c803f103400f49cb81ae272a8f4c0e726c5259e1f68966995f1cfc65750f987a643e27e8c21f1fa1415e2009056989b00cc8f44a41804e29021f6c63f24350eee1f68c4c821b0eec0864c3b8b1630ea7e6c0592a19300e1998c028a7f14fc37342c581be0b125f0c0cd17c12f5601d8fcc8c23085430847b580622f52357c01b0f69066e0cd86aea3c70394a994071841e01c28d5c4df2355347e37991e28bfb17f468f4cb981c232e29b1c54b28f128fe3a98a3ea6b71b0475050458d8218ec13d9363208a4d560288fb2a07f51c40bb8381207d4d0e36093549dc31b047704d258e7a3492050c0a1065a0cac8d0c36105e946668cc850b019e056c8d0533786c20ae2657c745195e51ca99acf130933014424c519d819e46728c5c75f23152ea63038ba8a6631d1c78985a5280139063a2858d0b1639041d2532b8c4218aa8c5cfb523154c9e20693269e8b1d1461d83d69e833f0c2418f409963162430d8cb128e538960a68e2487af0dfc8b283d71d99370e6e18de11e8a36da990c43b01a52a1621e8c7d0f112a0e5428a82a61710143a2858d0b162a1a982c36705814bf62158be2852f18149ed8105176d096614b8258a4d71d7c3c0844924d6113a6b1c3791ac54b9e3ec84f8a5cb1bec8215079862e41e2971c17728e2163491950ed8fb243b280bc3ff202e4f2296ecfa725ab49dc11181b085bf186c2ef425985be0962955c1b32556056275dd2d50856187c75d52d588561e22960d47100014aee63a8ab0a573501c2254255880e0952956c56127e54aae0d9810303613aa62ea8ea8a1b7006c133942297eb2fd415f4fe386f2436a7e1cfe304f209a47e14fe3881a3f8c1d481491d993f0e2068fc31d9a0e8a841c37f21054a9e3958656a13f0de484f5295811a4a5294fd34d0a4141ae37a906a98af17e439d8c5682d718240a68c8702d616ac141c58d05054a768cc9050a3471be47484caf8c3632bc3c2505d87fa1d7c2158bb120124c7c3c1822120b93a8631d91da9a9309ec988441b883641147508c21890e0dfc8b24c199a92468c60c84d118414a6e0df8d66a52b047c000528b8e9649ee37a8e10839b429c0e6861b0e0949ae1b6877f14e9498e15488e89dc309ec7705261985e29d265bc8311056206c4218301196e3e62922cd2b092549060aa8000a2074eac79693da989717e4625429b818a0a6c881523f8206548291ecd75246548a60b794a91ead315e3a0861b18ae404290fcc6d0409457e8af8fd30f01486e24294b6a433011c0d9521786d2484e03a82c0a423488c7b3920f8e0e142275dc3631d75482e025804f0409480630e8628a3eb18ec8bb845b262d0f463b083d105322f8a8edc489296d106e13d841aa3af35d42d451d58b1a471a8e7c351215939be3028e6ea39b0d9c11951c784fa09ac01551b19aea46c28e1c44f237b11243148dc70c5d3e9637b8fa488371acc334841b237718fc3209164a363312491951ad82e20f1a835c48920d6333a851c7610882428a8d4c5f90eed469600c80a8a34322542b391988dd31a840548bb684af095c374519d9f024fc444a51998b1217ec2facc4b020a17d28c3d1870799462e6ba8746a3131d342c48746886f10fc0694435886a10dc069518786f605d408183a2a2cb053c8b2517d8c0e45cc2d585a9090631228b9c6070b1635d4624848b0b6145c632387410c8a31242d547e78706441c6ad87e69817302c2d5516f844e034a0efc10503bd45ae896856f2491459e8969249089a454c2b7834b01a51d763ae8f08a2cb04ec015515386da1132147c425051d45460ae85c09eaf0e1c9f449718706100c9878439279a0f42386c56f1ead1c2e386870b01a5163e2c78970a29f05bc0154c538afe049c629859a879f09e41e7426d88160deca0d826d07414526200941ea28b1dc42d4514186fa0ff472d82791cc24f240828152a27f35d47eb4cb786b2104c05c417f82fe32da712ce250b5507b60f6808703dd44ee0df858319d544e63018ba89237246c487512b8c0a080461181ac94f729ec8075125837e39ea88dc379211144161ba908985964222880d28307a143fe8c68eca92ab13a44aa50cf82c2316a84fc2cb24dd426e3a6942aa11313bc2c181bf25361772558c61f0c512956201909a8e6344e48734527a4c61cc223ec26110ed094e71a8ab11ae6149c129847d07aa28b44f586010ff62aac317860d0c3e) (ReplayFast.packedGroup 6 0x2f648b180f1018a2f5a60cc37d1d9a12e460c4c1f819a030c1b74c1d8d221b9a60dc583126930663a18ecd0a0314047e34bd9808a01dc02183a897af0c8c19686f32b250cce1998252950f18bc31480f5118315842bd433391820ccc27084d509b6306a48cd3992382471454341d583aa2f62460c3331182135c2678c289183307c26e8df48d4b28442e589a08d3f06fc4d64687804e125a241c5a90ee219aa202c1ad22c50f5669f8d3517ad0f067d090b30f01018e48d80628667307419984d109a630aa199cc2709b2380a14dc5b9292a18ba145d16905160ccc6e442719dee4ae20eacd4109a634da031c1d507aa101403188091181018e13881d5080a35446d9829b23660f048908e5b1c92490c160837f00c63b3412993d106ca0db424186868783354420281d5053609a434f82bf236609c4655845b078233ec8db43c1804e10143a7837b07823ea234fd32d04f607541388d5105360d941b6840504d246cc655845b0906009c12990af0d0f23a4a4a8918853735446d9827103aa1014616829b28be396c1d482c1057a1d141bf8253029e0d941b68cab05421a1c7bb85050a0215ec60c429b9aa21014134869f053651948db43c18782111a14dcd510d3e0afc134827904e236cc0ea83d5080a0a6c9858cab0d0e3ddc67d46878c861d3c23686870d4a02fc1be89950dd91a7e13482791aa209c461681d5080a0db434f8f7719561414280857b188d1a7e13482791aa236cc13881d5080a4c2c655864908da1a7c697932d27a11a7e324846d228a1d3c80786eb0d3e0df49e84db78de220926d9c2732609354613881d5080a35448d98e351b66448472d8e4907520dfc6108ed50d8e36dc6e188ed056d370e36393d1222136de3798367201e1a4415b4db383aa09c46a88e35049e10148d9874f04e609a4655930b08ba36cc9e483a30b561cfc7934db3880a35448d981d51c6a09ec1348cab004e1b1c3a7839f231536268878d889a5f3ddc6d943e19eee42cc4c2427183aa10141f0860104e2396c1d4837f029e410c6558d510906308437d43d79a5e2ff2138c1d5080a3544029827107c2075430083d725c935460ea930b20d9332635d89d084e309c42438cab9d9a4fea412c6070a8508e63008e5083ab10143a781d50472209472d8e4907521d1439f874306fe35447c883e119563c542828fee99571dc48e14825a07e08e6202844f22f20754202836706ca32aca2f908326aa396c72483a9095e1cfc3a193d11f660074664823905420af441286c684734934064825327320994155941d04725252664cf77262a1bb2655d1791c760e3c13d8eed05460ac46e680c91bb2005484c8dc31a8636dc65583b11991376615882a3186a07526e6c2b10ed119d66e686730cea37726e6cda30ce236ba48cc57b0ac63b6c48c4db3a1661bb26c4cdd91bbe3052697cda3098e369a34fc69f2165349e1a882ec9a2f3db43734c479832094a60ecdf71be6137c60e485380a2125a34fd3150d3e119a334cd8b19020bf46cd441b883619a46e68d268cd30ec41d68d2e8837345c6d941d5880a19a44298fa703aa378471d8769083636246234de19e32214e334885322f20754822841b1bc145e6a3292dca0eb2b5c56785c5156d41163b48853880a41d4a2f8e5b06fe45e49aa91a727e6411442953f3880a46f687686c6a34f41d44125179880a41d4a0d51418dee4ff283ac27b04b61acc3348e3515c22b5c567917b156d37864ea8dc39c7641d46f04d89871e0a94159826904e636246a18de122820bcc0c48dc2a1af009c00e815290a745e43b891bd10a5370e6e18de0a07f101486b4f19880a469a4e9c74f06fa3af2334c4051c6a274c78c8e5b07521d0c7d38fb31c76014402186692831370e6a18db70762370a7c8c40528053c6613d840521ae38d47d38f19031e38ee202903f06f638ea78cc0c91f2226fa655cc2b1f7a32aa4e9ce35080a1acca038e5b1faa0ea41b88f191f6640fc021941f208a063c4df89c9138a274c3a9857f27e5507e202940707523c647d980431faa40fc71a941981925064129541d822638843584f199e32501c15a840528373f5496a8448a833063c7c8cf911389461e1bd8763230d501e1588f18a80703c422753fd8752050c724874f074e3e9419280a7018a564a8dbc2bf109e111a623c3a900863eca60ccc19188d214e4298446a367014402983a8950f47048d948c1808a01dc0a783a887af181c202930b118216ac241813b07ae2a1a887d10f1826130c608510f899646da601c23d1806443a748c6f51d214fee8b283a2a7f338d40645375a8de52443c2534f89de4d3a7c8c9c91f2227426e9d3751ba54fce31b86ff27e53e9e202844f1f4e0d24a32843325ba0abc72d873f21da54f430e862d20021e029f9c4a11e91297e1bc8a5e9c770e841d1804f1c754fc61a5870ea7df22149f6c57308e24b629bacc15098237628bdc47726ea49b220dcab7080a3c0c35c841b208a2b8a13fd17b04fe4d569aa83a8a3b315cc8ec53e98d7215cc9f3c4711b75106635a86330831476623884a11b7539a673491d88a73163429c4e698912181c37a8c872542012c76594ab014a031c07785111cd14f9685187610bf24f7c30d901114f215a428584f9004e07629efc4391b2d4f763b09010a263050489853d7a14635949eac62127e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63e0c78e35073a390c1298cab09221b1c00a91a719c632741cf81eb1b090e7e4fc89f113de240c4fb439d831e390c05a874f04f618f46a8924320964d2473187450e7e30ac15a81b2831f1a2c05a41158dd61b9438490ac816b29cc71a818f022a02d43a7839d06f61d8473a8295073e435c326439f873a0ee40c7806320824b2c68a439d831e0454031841900c602d4721911a831f38d408a818f04e6102ca068f7f1c85063e05a81151c6a1804031874f0df60e7c837839d09061d840c78e74890738d488d439f8c02045405a839f06f641043b0826904f22fda1cfc0b500c6446a13fc601074a2f2c39f837f109e1b1c8494115822a0e7c205827e873f02d408a839f0f8a33bc179848306f61d848518fc1079a516c3b9827b17f2018c3a780c917d638b415589bd140d120e0318bf922350e7e0318bf904f6410488d41158c0209ec08a837b20821d8409d88c9031f0a546f4411584f60454a38848300c62fe413d83a11b86063c4da411584f63e2c1d240b5816a018c08a90d72342045c75540b5816a32bc1cf50b99c6a37da847cd512107484422e8f66873f390c08a9229016a0dfc39f8e43201a04543a1806307521dcc3739145015a38d468a41159c6a045405a837f073e42e41ce8f7f829e2f661bd837f0d8e2f6208acf8b016b38d47bf80b5022a018c20cc11708313dfe71a8063281a0e9496580b51a2937de3638df6822b09ec6a89413074902d680c8115022e02d486b91a11c6a018c20c4eab9c6a106205ac1150e9e04ec0a78d4d1c6a3dfc08a814f027650343a78f6d016a09a46ba874700c6077c6778e33002a3aaa05ac063022a50345038f7f19de0e843b9813b029e3db4a06874f016a37cc01491791c0e40fa05ac13b029e3db43639083068e423c00a82a91c0e02d2841c7750ee600a484151799a2e483c3754f7f822a1d3c31e9179233a1bbc6a8908326610456031940d074a4b2c08a8f7f1d2634527bfc115281a0e94134827b04f20e8c3b987610e9e43fc6f94115a81a0e948ef876923f23dfc8a09375022948a671a91f9a596018c68a51df874a09ec8ef411587461dcc1d2827904d250343a78e41022a37ca8efce350d8d475e3e28ede9333284455c808d13dd26364cc898d0001471654690e9151147062b993e2909f0a8442793bc9bef00541298491019232ac6fb51b78b063ac287fc60121fd446e50389e514862a045468a571522446c54b4d15936a281c4f28a81252a2a2214dc629053634528d9c6ff1bcd469e9658f390f2e02ac05682bb018a006c1504eab940e27945408a9114ae06fc0468c72978f2f1c0ed4e179c2e3aac3c14bc784422f1a85ccd512172504a8d0d4011aa146762438d50a01b0bb4736900c984f1b6461344199526256c54a8a8108322a228bccd510b4e504a8a2c01d00361c2438382ed0a121baa8a0c1dd043e5622282c5050e0e1b9289fcd1f009212a27d2c61f0c593226205827319123e92074d2a1009203a4052853b018e4a42890c5250c5d443e6f08786a173121c8b250af843e1e1a84ccf1323f1420e3148779117a1b92822ced505da1c244c24f91829e44fc8b24e758ec2232473a8d4691fb2464129464d8c9a23f22c8c5831f2111b62c8846c89733db425c802a9bd304ec0a7874f00563c4c6f4504386f604cc91483a49f2b1d8421f8f949be73db4015914d0dca1bac38482ec9bbb15146ee82c097ef39047658bf71cea37ca2fac5fb0b12462482192b70be9410e8c48f811cea3ea281fc6c7211d403ea3085fd8b12140c2fe90509a9b1d847b687471a9a0a546ba4d5ba61e10e46ad46838c661a0a5fac0e90a751b76302861b03a23f0c014801d0db9058e206813f2622058c69a8bf49f6711dc1294fa788f2477a7aec75f0e06190c89993651eba187c35884431eee0d3c8884f91837e17727aec7030ebe3f643dc8782984f353c3c14aad809a309a4f4c3ff1e4d003e378875f0e06003c7bb8a5a8bdf186c2f78aad13d2494a71dc75f1c7530a630d85f918521b72793c6f11c2125d6324875f0e06119c94482a70d4d01764ba81d300ba1d1a78cd2f925393b7e72f8edd0b71380e1fc8e030b713b7606682ef1c05396e55b8a9b09de2aba723c64704b138ee32190911c2a1aa2701c3f3043e0fe26ffc0d1054137d64e88477138937ce3a78fa9074937a60a791d69bc34ccc93b4ddfa63a0c9c3154dc38eea051c6e14bcb9eba0e922a2c797179615126eed30106de03d42a24c7fa6124d5c8ce9250985731fc6158dd980e60ada6e6c4671c8e4de2613cc270409372609f912a97eb402c83c80a918da2fd260cc381040a30641008c278152030c0f04bd9868e423c6138bd89b872f2c31741638c0a04fc0b193109b670bf450d4bf5818a2fd26a8c27b095d35063a78f689a7f192425cc4b90a0107ee03a81b283230cac0fd819099f709941598d3f25fe33ec6fa84c31bd534fe76e8edf1be613146f44cfb899e12f46ff446d8a0e11b21d3cd3504e60e9c37b8325281a0dfc39f874523424502192d4ad064932ae6558cfb159534de80193769a6b09e485c434785820d1c15e4d2f8de23f1c69386e499f711c423b8abe995711cc23b8ab8985712bc3778ed51e2930a62fc92b498431b2c7814c1f819a307c3638bf48837106c52144838e861d146108482984f03141504bd78e9e) (ReplayFast.packedGroup 6 0x18c4323864300321dcc82085af21fe096c2378ddf0ec60a741e492d304463e54056808114ae2a4c32b88d1103e281c9d08a96826729cc09f840d1b9201140998ee1027e3d0489c800f0ebe385c031937514ae2a4c7e18027214e281c4da8a43151a2a4454b8a8312b60b2c3ab81610c6a427c4098cf3114217542df413f8266011489c80631dc204fc539800f14ae2a4c50389e514862a345488a9715060b2c0df83790eae18d4293413f8d1601140999139001e1d7c0318cb12282385c9ba8045001e018c52b8a0713ca26d45218a8d15222a5c0df91148267018c022814304e603040e6816b026652d4993813e82d701140a1940d00c607347218117018232bc0b58a9314ae27945408a91152e2a0c54481bf0c6a1a543888822839b1c0c6b08fd926ca0b747db416b828650346578063008a03041b8840b0e9e41bc54986f304a61aec540847314862a345488a970eae160c9d1414380c601143a78f5d0266050c206860512a21bec6a4816b0c5218344da8a43151a2a445118a8882671f643af81328287018c0228f5d223504fe5498a4315022a3452b8a91152e256c544875707bd04ce30d85f909f232443c440459c6a0112056c6211c790116056874f0286387c0228143026604fc056806300462a4a0a1c04502861d3c1ff8a590159050e09f804506fa0ffc05686030286405c1d180291dbe186c2c74143815a180c0a1813f008a0df41ff81cd1ff6475a0e6c1330286018c022802104b609e20a1c13f008a0df41ff80ad028609a40e691651dbe13fc16f41cda79201120a1c045015a181c7fd8021015a0df41ff8e031dbe0b940a1843d02d318844f9414386fa0ffc91d85b9019e31f4854413f8e9e02b44f48044826701141ff928b015901160a180ad008a10343a7813306f61d847ca925520fe516c7ea8e75029204dc13482a7054a37348518fa90c42311a099c0ad008a04cc03181cd027e09fc08b8283151226d454992eb14ae290c0b48a948507182c7fd427f808a386405641cd815a0114031840d07460e0439f860b039a08020a1c0ad008a182c2068d40826702b47a08045815a1d3c022840b14b10116022813300c6094c00a8a93152a2a344818a88808b1a2c022413394e6011405682830dea018c13d827f028604cc14d894b0cd50c76975859e85374b3c0ef8a7f13ca2a545468a5715223b6425081bf1ad909fe05686f5209641541bf838117bd0116031827f04b609ec0228279952609e408f90731529011613f827b04d201143b0837b015a1d3c14d900f0be90a6e13f827b008a0dec3b080630e9e450412980150d8e151c4f28a95151a295c54881bf052712846b7427f808a0dec7ca80ad1faa1dd48519062823f233c44d811e84f32a4c0c8c6b51529047e4da811f2389011603182790322406413f8269015a09e403180451f2239047a28292808b030c0228c1e852730ec0bc81dd219909fe13c827f029e094c1498bd907410a4e0a7903f0d8e02b430180630ee60a6c9678dc31f22307c16088e9052636fc314429b8a8a3774149834684f302b413d91bb00c629cc13c8a97136a290c54a8a57151228a408f91c50eaa297a13cc0ad0c0609ec8dd8d510c7a12142468ecd074a1f148908d2e832329cc54989b514862a5452b8a891452047c0b4d1c50eaa18cc53e41639fce1e0a08fc9e5136a047c54440ad9c6a02b40b1837d20e2392413d8a991bed058e0b180ad081a018c0b483b904e6503472194b50e8a1cfc1bf8bd70776213c15b8191063a0d845f18443043e32ea0b4c163015a10343a7895102d2516c37d41698e9e02b4206895102c605a413d86fa82d3018c056840d0742181439f874f0752052409b81cd06fe213c3bb829b0405058e0568605081a1d3c0b486dd12a21bcc3778279026e058c09f837b11923f5415387691bed058e056874f081a254437986ef02d2058a14dcc6d20f60ada0b1c0ad02c642e213cc40d07460ea413c8c1882d33894056c169015a0df4a068e4904f609a41ff874f0536398476e81d70df6127a14dc0ad02d2392413c8269185105a671a829b064a02b4724837d281a4f24965827b1bee04cc24883cf03b605a4a4a862c864b180414dc0ad1c9209ec14d80b509220df4a0693c92596094c6fb839f02662f1a14dc74f015a0df4724827904d235d4a0693c907fe3b7c09d8f6d05361d1a0c7cac7159a1284551414798fe463462540b59956250a056ce35031e02d40568147064a0ee4139840b281a0e9c1bf8caf03be1062192c0ad19de063c05a832527ca077c3b0837b0266051c0a1874f1fc20f3c13d945b12960faa192c18f00c629cc88d418f9c6a02b40c7940d195e077c1bf8273077202d40a383250833124436383cf20060d1a192c74f031e1bcc2058777281a02d4056874306fe04cc0a1802b0a0a0ee413983251c0e32241b490c3094a3e920c7ce3514e6063a1e7c3cf04a5063e05a80ad0286051c099818f03be33bc1298491079f32ac1cfc0150d8e32741cf8d6b03ce36120c7cd51211e4d2482240ad831e11b49f280b5031e11b41bd8761079e41041348e950eea120c8a08e43015a412c71a84188907412c5fb446d94e6063c0318e430905063e3a78e43031e1d8474a80b50ee6410413483cf06f6410c6f944198922094c363801519560e7c6718d6b03d232721cec46d0055)) (q (ReplayFast.packedGroup 6 0x162c6248247049226bc61b906d0b161d14192874d12120a6c37d4c298c02050490f8914984f41dc098840f0c0a028c10180f70ec2428c61484371f2a0f445f1816f278903de2bc809b06d203da60cc9710c06428c314861d18323e5461382751d7130a639c8e1e984f0a6499b4c1f8d8e110614e84410fb2359460cc62101a6430c04d80f682e305c40d54bfb82e206b2358c0d106ae12c43584441888246b25fcc439220d2fde0128385052a4ed25f5c0a30de24a4c3058409267513de378909b09ed1a9e935877d0efe15aca5086a69303182c2049209176e04c49e244f78de2182c204932d1ed211242278e1b1c3a0d242198beb130213dc01281311a5e13f46c649818de2386c74f8bd91bd9248630f829689ef4f1427b877f13011c362158921263e1c343c143258d8e0c925f5c42b08662fac04c8bd91ded2fae305840917d64822464c8c91d492fae5db8105226e449c0f04271881244bc6178a750aee09c25f2cc2f0aee2f225efc46f17d92f1e78489131ca92f0e5e38bc294ef088453b458f8a8e163c0f04bd98de209eca4d4bd79dee24425e8d415254a4a72213c3fd101230e42138448979744242264bc785d63c8a556c64f04a52aa63818e3a92ab25548174811925e06b21bec6f90c06394439c873506f912961fe86031ed21ccc39c86f10856397473e92c5263e1e0c11086e10c4202b429d920d08950df617190351d5e204421341db86fa0b8c76984a51a16009c0ed4a99882611320d1c1a321e52a166789358950751c462d4a7d887e0a648ab834b056d10de851876104f61e048ab861d086d29ee23c859e94bf1d84381829d05bd29663a6858918ae4e9252ac5d31c61073680981cc945306fc0f74527885e428c8b5915328c6034c3b78526944f10bc8519166922311348a98f348a4f10bc3b0912d1222492438482990a4e4362488c29d12222aa4a904a23a82a1fec2b089e992ea37824e9cab124ed26f620390ec937710ac552497581e615ea40fc64f103d191e2fd938684b3191c12c49458c862512280c6490a0125c62c58fd692b732346c045e380f6178a4a6c6051ea11856203861487131d348c543138c7a0c4a12cc38904b1250e3b0897092071aec4814919840a04149e248eba36a44443b58c2691d30b8c60289608a7f02049ed44a582be3abc28441478c02162425281470a7d22563a6889491930b8c82b94bd229215a451348958de608e2413d0fb2329207e2398252902752e48a6480f88064c323e2c5710c5914e63608539053a4c6415e80f11f091e4e20786e98dee4eb236ec40325a11a563a586ef1b1d1a4e7aa862e8d1729545de43d1a7ba365c9fa843f1ffd06060c08d0285af1d843a584af0c7a123c2438eb91a9a16343a3416f8ec20e0c21c915707a22f8c0b7835105ad19369d9906c8c8b15fca1445f58e82465c5fd45a3a53a4144834845d2331163e8d282968a8f181420486e88a8b3bfc6a5453f894a3e0229cc6c117a1109621293be852f181414b90868a4f1cec3a1842f1f2a2f8a282c773089d13fe39e853889f318c440944a98c1205ec8cb9420894b0b448cc449f86ce34da241d34d258d11b630687fa88330ad403a8ef70899103620082e30a7d102e4758fbc87ff0cd441343eb9a3e013425443df8442034a1e7c5631bf90eee6cc8c97101e37121dcd10122d90ea62fc85f0874f2ae40468a10874b488c4c282ed01a2456a14dc643128a0a6a1cfca6509de29aa14dc39f05350e8e37a92a087431d84066844117c50e7e7ec85e722210e06381922286ff10fc3c2437ba46e18ba199c9cd09de2702192c25312323f7c19942e58ac615843c34021a27e008216fc64314f50a6e3218703186a1a4c94442839cbe3b74705427f95022a5c2778a9084f71c2438380d284f3012c83c42738862502a134c1bf139905ae1f3902d029f0b0c0a6c4e91ecd05262c48c57274d050e0a18a4b0ea629420a1c7550eae2b5209fd39b1cd104ee3008c86826f284c0468aba826718dc8d9405d8a06419a022c0cd019e10cc85d401f80ba01143af801f06fa0ffc3a78be5202e41c469a8e49279200a4322897513a63b7a02ec0450ebe007c1be83ff0e9e04cc09d87930292248409b943703a617fc02e8ebd087609a4723894d25cd04de3a7801f008a1d7c1be813302761e4c3a38137029a42642c9940d0e9e007c1be80450ebe4534014892107fe2544962814304f625d409f41439c92007a09fce5f0df607c4310853c827729cc00f837d07fe04cc09d87c5008a1d3c3af90d71c7e1d1c321940d1dbd04ee3a78045003e0ffc1be8133029e04ec8c5802904d2391c70182eb05ca4c0c2d285a326861f648378511150a1bec31093c10a7904ce9e4801e823f08145568200803f011492680450266047c00f925527ba4f5c38193e4823f1d3c0228133053a0dec96987630792018c09f801f1eae047c7ca925518820ee450389e51526295c5488a97150606fc0a187311501050e301822320c5047e32187031f464a242328592803f04fc031804502661d8c1bd829d07924b4c1118c410e9e351c9da8fc1003e410412d8a930c62047c32a86bb04a504fe099837b008a0a7496987630792088ca308ffd027e3fdc44a8fc1137504fe34586010266018c022876306f60a741e492d3044631041dc874f1a8e4ed48c38fc10e82) (q (ReplayFast.packedGroup 6 0x289c210829315122a5442b83d115190a4e42b86f505262a5442b81e302fa0eac53f8a8d1db20f64250883d0fee02bc6c34421853205f40998c3710ae289c10c43d194fe2a0425093e884330eac53f8a89152a2a3476c83d929c627942bf84a10ea620f42cd87f71132224c44e88d9113e1fc451f8e970b822a5c4208219086e23e406a8236853330dc42b8a271456289c61b885702660a621c2ca81140e27940aa8cb5183d0a665468a890afe2a543a98a7f019212844da92e11132224c46c889f147e170454b818907c2361a149d06517a64b3ca7041339d26289c5158c3702661d8c14e86c123ea10848364133944e3a4c3008c370756428c099868b20322f44314837b0c3a3e840be8a7f140e2a5454683d913ca2a04250883d011a15cc3fb8ca112ea06cc5da8c790b723c941048c6e82673a4c5138c3714fe2a5435c8a8d0ea612843b08bf7140e26d4099891514ae0dd45e88a810ae60a6431e86ef070a403414990830cc90a667498a950ea60f4454b827f152218dc165858324dd0a4e61b8e93144e29fc54685c905ae0e1412d866117da2a4408b858310ee20c44158875113e0a4c2724133986e3a4c5138a7f152a1ae454684a1140e1d844f28bd1150229640468a9102660f848148299194504ce3f38a970266295a14cc6010e961bbc16b8777054e0a642084c29a71630a2451c8a322a130de0c88a27186b3a4c5494c1f811a000460ec7971e72306696582c0950b1bbc73745fb8c6e3d221cec79715090e1e60c864123b50e162fd85890e961d84377863d14be0e148c4904d07c20e1c1c18eb9073a117478a4c1987da31247864bf991ba1a625e8c9711a3247546674bad8c86385460e41ff8c1607fa582ced50a812a1667781b294f31cbc32c4a5b93f6049c56749c3959a049c4fc49639422049c4eb495d8e06296a486cbf50fcd081609c820483f70b445d6419183f6149c0c848eb93ae04744d0480b837e28d2398c1bf1ca9125614e801f092a4274a4082bc879f031c27e83cf04ad1a0e95e925689f70b4461d447da29a143a230c61909f629e21e5c6f1018e13f42bb8dfc870b0e1414a824b2192344217ac7410e8a351a149c18d0b8106467498190850f1adc1de4191803e07ec1498a89151a15fc17a8a950c661d4c0c887e70796295a0c8c01f03f62a3417a8a950ea606441498a8908c2295c14c8439122a2fd41439157196a281c51586fd1016235434144618ea618cc2bf83cb936a28ac938896285eb0a4c17a8a9703f62a24546857f14fe03244ae42f585260bd41d4c7d914be1dac47542f58c8607ec3b1829d15120e0c6a393b50032009c3278a7f0192125c93c42938e9a07ec14983830ec2428c21c87e7206a455c1e593cd1f7e39cc1fd429385ea007c5468a950ea618cc52b819120322a442c18293152e1bfc53f84a11e920dd45154293803e2a3417a90191522160c0c890a30ec22a5452b84370752031c32789e5228206fc53f86c7096e0a4a1d4c0c7018a270c2308a2a85eb07ec52b8a8d0e9a1d8c14e8bf70fb2359447582f5152e18d41d4801f03f62a5c31a8d650fb2428c0698a570c0211f453f86bb0e6227944da8a2b023a068c4798a0704b6430c6864731a146359431087d901a61d8c486447d803e2a442c18a970c6a295c540850d09de11f44f281dd037e379c3988719140e430c6af447d952213bc52b89c3140e0b2c8738d7d11c220bc4da8a2b032a11f21d4c58927ba186c6cb83a90dfa177c20981b5279a13a496986cf06e24354473490d81320e441028203092a429a475c29d0ec2297c79e87030de63ddc69288ea892b0e1c0818bd083f7289c0fd41a384c2068a230ca5706ea281c54a8a8d0883098449a43258d6a28e2175c5c526d907ee1758e9303f6193c129832515110bae14e82eb1d2607ec32790a30882094c3ec8d65016a430c069807529920adc359825b0cb2233c44d8a8924da2a321dec57f0b8a4392192ca9512062a32175ce93003e28ac32782531d2607ec54486bb140e2a34130917a85373ddc582854285331d845fc41fb944e3a4c32781fb0532307c60c42998c021d84314861d214607ec3a6864f053605141758295053231246ba80d320da3a7423083bd26610bae30086290c3a193c0fd83252146430c74982eb0d8e0afa192c9750c5d0bae32781fb053604d40a281171d26007c85186010c5218748618d6501a601d4a6482b70d66096c1338d75071241b41b8846f0cb2234441a839914550a6e85186010c5218748618e9324661d142c6858b1f2a0a6c66580d3053a1b1c90b429b8c0248cc2d8858b1996376424a41fb921a07ec0a282eb1d26180400f864f214618a430e829b04a61b1c7d08c35064a0a5414c82852426034a192c01f064a0afc542897519f530d600f82530d8e3e8461a83251e7e498a61ac01f150a0abc47e429b8c0218a430e90a31d26007c14e8d6512fa034c208807505362a1c15b41fb8c0248cc3a290a30c523e5430e81fb01a50bae9c582eb185130ae20391a297eb0e0c21c9034904b181c5fa882497a30a7496945fd8bfa2f424d7c4fd04ad1f9e3b084390fcd24563b083830806356a486d17d070a428c7ca8168864b0ae415e8c3700ea3f9c1e342eb8282243448a8c8f271645f4785874100ea44ac805800d00460bac7e3429b98521804542906d0b62) (ReplayFast.packedGroup 6 0xc9e06083270ad24fc2193c74b04ee05ec295890b090a26241b0836713861e1c19385670c46430a4e1c73d0efa3f94067821f1e9926261b080c117c61e042b38227218525564aa8c17081632624aad4270816325433e8c808fd7103c0ff45fd841a23120a7d40510563a1c421902d029e372a14ec29d15290c4e82b8c0524bd0a7612a829c84731d3411c429d923627e400f8a39053a2b7c547831315c617f456692db08ee2ad22fec31315c6007c14e8adf1432289c5288a390c022ad456a85fd15b625548048a6e8bfb1d5c2c1923114050c4e00f829d15be2a3c5138a5114720dcc48d8c2706262b043f585fd1e322b6a2fec91b143227e400f8a39144e29441b9829d15be2a3c1898ac10fd602346138a6f037e1fec56a860d0b06176474688b70826206c5e54313984e29bc00f829d15be2a3c5138a5114720dcc48d89f9062617f456d81bf1312270c2c18ad49313180c4fc8117156a50543fd85b124622fbc70686c7131231ca2fec313184e246c2fe49c3873220ac4198e870fde17740f781ed09d202046db4313803e0a7456f8a8f144e294451c837312362b344e183991066226c2f78adb15aa0c4c6064c279236309c2528ac0984f0ff400f829d15be2a3c5138a5114720dcc48d8def0fd7144c56689c3245e0e6439788330cae226c9dd429d803e28e448d89f914321d2c613829d15c618f43f583fd226a4a2c3008ac12052270c04680011a960e2c0828e5c8fd70a74571863d184e29cc56d8ad50b06246c4fc8a2714a2007c51c8373143229bc0df8c37158240a404687eb282a1fec2b0860d1d1a104c30f89108fd72b6c4fc8a6f037e160c51c8acd1386412400087eb0fd2077c6a588971d0e040c60685d90b6a313a61bca7315b6246c4fc81bf15aa289c528801f14720dcc50c8bd106262b344e18c53181a224c44e88430fe20f9c61ac2fd20910a7656a8a7315b6289c528801f14720dcc48d89f914320a7453781bf2112358c5608847112e2f441898acd1386303214eca19184e2b5448d89f914e62b6c3a583fd226a4a2c3008ac1159a13bc14e8ab4984f29cc56d8ad5144e294400f8a3906e6286448d89f90dde1bd45718ac121124cb45374a858e962a124aaca19059628e41b985890c6a2a3c979884711c225546b14bf7858605342ee4bdb81be3e3a5ebc9dd024e292253cc12714f117c630d86030e6e1ccc2f890110f0a087c1ab93d4979b3d7c0d688bd809a3d7c2998bef1e5a04c40a0849112963352339c5eb11790f562b0916e83ab07541ea8bcd0ce62f6a1eac4df09b234ca0bbc495259e12d45e9802702ee0f52192c325146d2ee600d8bb8978301f47dd4aa78baa18424b1c96313f910362068aa71ae61134224836d0eea2ed6172857b27fe41f2172c2e5155b1874315440d882629f420681331ae62524218843308562ab45318aa314fa10346b98255141a2a9c54d891b14e627ac557808d037e395481d9048955b50543fd944b24ed2aae20481fe954f35cc30189f30c5215842bc8ab117ad25260998a4507a626fa206ca7d1ae6018c51643eba51a3c22080c6f70c7a252417184af081a04041f54a7d8eb2418412948e9929223a252ccaad154e248c55549918596365478446b186a61ac24a6c7d92146359406949159a1e0ebc1d98c80921b38241fd46098cde300a08fc60920a24ea4785858d023d23e61118fc091bf04cc92342498492007c14248c9880210ac46488e8917f101c1b3921a8ca718d47078823116a22dc46588850ca61c4c9be48579eee2f4c967853a8fcf09843f34841a11a12c241ec6bb14891f9e00f8a1c8fa3268416589ac8f77012c8638c6b064238ba221c0c50186110a3b1c68f21651a1e2a48515120d19360188d448aaf1f3443285bb0aae53448fb459b8fa254b474742df8e060b7a29cc0190d0d125625b84b5018e489a241d1c91ba507ee0fd84b4884b12245ff43cd9dca268217ac73d05e90e162b787ba8483368c2ab8daa80b301641204133803e04ca120c241067222fa0ffc74b03fd0b5e2508cc4852b16a42438c4881431bdc31e894b0cba028210cc6f70c8209bc33541918e82499c6ba41339d260a5409982550322030410c8a95151a3a4c1c2416fa1464f7c0b7421985ae3a4c0998255052a06440be80c1184e0864515438587a22a22189cab50b8a2b3214ac2d70266064437b82770c9a123c24383851d720a549f082d90c021d84484862907920f34185861d1b263f3a16bc13303221d2c37b896d0266064418988570182109453f8a9515022a342b986b90942120c75682d708de36ec5444483952e1bfc31b8a3f11aa237c36793e504fd0b5e099827705ad109637b840706ce240493f94771012436c80f8ead08490c4e0c881330dee1d2c4b6819110ae04cc301842104ee27945e880c902aa1d84851890d14e618a45fb81dd0c3a430c1898a5d0646026c8b18a7d01a50c4e94583131321108637b874b1ca10646210819118691086698813287b3128465143858c0246c46ba84870b510a76959847109050a6644287990a460bfc3924293856619aa099c133186e215c513874b05261d8c14e86c1263214e431d917704fa09ac2b68bc100560fb422d86650ee21dcc851870b053201d454394c8853335948518495129a0e12149c293186e215c5138a2a85270a640998c3710ae)))) (q (q (ReplayFast.packedGroup 6 0x1b6e0288f2b08b6124c37a801f1a9519ee2da84b10ad636aa320c4cf09b613746d08dad17fa18fe15a84ad0c47067c6ce45e98a7a3c3c3cb454b8b6616dc6d5923f1a2514de35a89d08a5706a47af443f899610fa193cd791a26082c06c8197026a05040d882b3056a362c6ce803923a60bfc3d687a910063b5c8f18331140a367c1938d9a890b28146aa443fa60e26920cbc1971af110b62938178884b05540a881090b510d865fe84dd1b510d7e28d880c849736bc2168da4832f092c66881971b51092e1258bfd02fa001ca074357803e055a11ac0ff1a2503b66d2807f23c5024e00f8158800f08d464080931b4e03b46ce8007033f1c6c6d740079b52001c5fe8d79033e0d7c78e8da9000e2ff46bc819f06c203543d187f90efe222c6cf43518a92369211acd79000e2ff40178da906c20d7c0498da71e8e067c3cf87a30f4e1eac3fc88911416355411a8da106a2144c28b843e86a30d7c0498da701aa030c8f080910aea33442a48350846b001c5fe8da9005e0d7c7a387a711221e7c3d580931b4e0d84061851b1f2e1a1c8f08356800f024c6d380071b4603c46ce871b0e4236bc075c7631b59001e0758c811af236a41b080931b4e03542428da1000e144c28b8da508ba094433985d31aaa079c10482351862071c66880f901fe344c0d49520846b1f743f98234800f024c6d3854b1af203ac6408da906c20d7c06191e9111e223477388790f5647846688425000e129c2db8d1303523f02212c0eb190235e48f08cd101aa030c048842503c613f60f385d30b723552242cd7901d632041af80931b4e035428d803b23d2223c4468ee710be1eaca268fb91aee0244689859519a2078c91244619aaa10fe4cf8da4884b035406191e101222f741ab43c98efe36ba1e3c5d322b50eee2d98da887433ddc6d24361812618b21afc0931b4e36a42618da3099e3684063816686af33441a8c3511b490b6e0f58ec3282d024e07780f319022ff416d80931f790c9e85a8d54849309246cd430b89ae13842658da11b5a12b46d14093812636bc6bc8327041e0834185435183c6079c6aa810523fd0c9e0798bfd05b61e8c3fc8f251af10c6e92c8d548617367c3bf8daa85b703cc5fe8d790497067c6d440939b52092c6d080f51b3a0cdc0798bfd00aa03bc640802f00f235e406a84d71e8e1e740498dab0ab6083c462409381aa03cc0778c811af2092c6d08bfd005e135c7a387a30ff2067c0498d5503ce082411740938f3e1eac3ce824b1b4203d46ce833701e62ff402a80ef190200bc03c8d7901aa0b6c8f188c51b3e082c689810b012614646d285eb2882308c0f189cb07e2366a049c09301220bec0f190b51b350b6e06180c50ab215546d18da50c42452a125c0f51b3a0cdc0798bfd00aa03bc640802f00f235e406a8b4b243a368c2ac8da909963d1c3ce87a523c623144148d9f041e08241058dab1aaa344c1258d8b049b0bfc1af424b81e6092c0d993cc8497042c07980c3247204341e18fa91e2609341258a3b0bd21b6a16ccb1f0eed05ee130865521f63c1207bc37504c243cc165867b118e0d644218d1d088d02867a58973223901861f691c712cd001613b800517fe4a2c3a586f70142335439d876704ee10940608bff17e24b3c0308e01053a29fc2508a8c80c30a7435c80608143101c1b38326800b0304002873b0c7a0284480817b05b64bf2050c0c10d8a0a74002865b0c7e190431e873b04ee1bdc3a582d9272e0c2c52b860324f64fac6c880a10f061e04808841301ee18345448a4319ea2a42050c6c50e9649ec6c880c104ee0b649cb830b14ae001431e86410e7629743a1863101421e145f1860d0c360d5497483c90286290c7428a908143196c31e80c106ae1c3c06785690ac6408c05040f782fa144c17b813301ee0ad4155831b12a90286320873b04ee02847b282ab1eae425a185c40125150b6600f86c511be09dc3f58d19003e055465a82d78192337a0bdc6410c7a24049df947681ef0e8421c843f01ee4efc7f28f650e1e15a42b1902282e3101c94540f7844e10e421f93bf06463d9404d83d501a6159c811400584ee05ec002853313e501862038a7e800b030413b830b06460014703874b0dee05ec1938775056e0184a43409f9be24302030c0f7018209dc1858323000a027c3a586f702f60c9c81e86c50d661fac03083231c0e1004203877508de2ac406982dd06a21e1c30d839103ba15c416b840d15122a342e2817085af2fc44ad4171952a10345448a8d05ae2a42030c775156237c2002c27706160c8c04f874b02f6121481e92690d8a1fac00f8005019203dc03094d50ec23bfa030c061055a2fec6f880d3078e0b648a74061856e05c4030400584ee0c8c0bd80c1259e193c09985130776325c6cc8dc5000a08f48e980db1b521eb41a682ad0f4230540368d892146188204fc74b0dee09dc0bd830b064e10043ba87eb06c213f406780d10c42118404f44fd89fa3d8c4c2436184ee05ec299874b0dee0c2c8f383278eee14dc196430b86c20c9c29590c30c3e188c18587868c47188c11386e78c0618a2311d0c3064e0d84295c6f70e96033c295430b864e0d8437b874b061614ae3018777063602b2185c32706c20304067870f1ece0c2c945432786d209dc0bd86f70e9614ac292877706160c9c37393ff04f5) (q (ReplayFast.packedGroup 6 0x1cf43a2952d282904f66bc80511b4236a40018197000e019408481b10f461fe45058c81009223c42a7815317520542049c0931b5636a42da8a58812705740288003208e4884836813d0362010c049413d82aa054c0278e48821300d47a3407780a236846d48003032e12f403b85950c0216a4084813d1a2616dc81b88a710ca1f342ab9447140a36ac18d8da4827b01dc30080510b52042483485951b42114c6d484bd0006065c00392831af235543c68dab2a4206a45fe803501be01ac3cf87a310ba1fe47dc8a0b0a261d0a03bc003000e01dc09e8c8111e2056c68981032272535a0adcda900a2368425e81e6827b36a40288da1097a07c403b80510102180c6d48da1097a04f42a186f504a501de6d480511b4212f40018197000e153c640815b1b4a146403b8d13244a2ff45ea89a5087e1e742d988591b562f746bc822509f901de0ad8da50aa201da0adc0070006153c640849d1b52065c09e8d130b6e01dc1208d7902b635646aa415b998e282a09ecda900a2368425e8003032e48945fe89a50f3a21946198dab288204f203bcda900a2368425e81970b6e3ec443588ab0b9d014602886030b4e000c00f8cc080a336a40018197000e01dc6d1805b127a369c5f78c8100f205946d2855100a208445fe89a501ae10fc3ce87a30b6616dc2a587f91b56344c2b082251af237845058d5502b6034c21a832f0bfa367a108c05100ee368c49e8da71b5214ac0f8cd1303cf16dc52c405180ee368c0b28da50aa2000c49e8da717de320403c805b00a236a40cb84cb09922ff46d6852b1ebe0acc15a8d13003e35e46c58d9d0b6e082c01c82ff07fe3fd46cf81e71aaa497410f85b9064e177c30c818b8a2625d20b2c007127a271c6d340f9803e340203bc0511b52001c22d80f917fa01dc0d48d130cf648746d3864114b103e607c921d1b4d03e60b28c8101f2116c05d85171c8a369205dc1971b5213744d287a711221e8c3fc80d7000615d42a685491b56369492c80bb1aa905960018bef0c5d03e622d80511b52000c0cb8007004a03e408181051a263554108818b190223c42a78bef0cf605943eb889103e22ff403b917d0c5a125c0608fd283e3000c5f78da7000e153c6d480e309ba0d420c5c45b0206344c0828d55042203e46d481970cf6059476b87f7017503fe00181970ece3eac794890680074eac0c58da1000632046bc81f11aaa08240f1819701fe2ff401a80df04621fdc3d0806b09ae36a207fc003190207c46aa81f90092078c0038da9046a157c03b81a91a2615ec07f8b4b0a5214d46d28e2f1b5617542da85530c2108d66d4818b1b42000c64081f11aaa07e43028b4b1b4612f411a85290a6a36947178dab0be616cc4f14235831636842298da9097a016c0018c811af207c46aa820900f607e402481e3032e001c5a580a906c23d6c18b90b71c5e362c6cd8dab007e08fc619878d10ce16543c7835704690d860cb80071b3a039411887f71dce30cc4608daa8317000c6408d7903e2355410481e3000e4eac29990b106c22ff445e82b50a5636a46ce857b1a2603942b080ff031636aa1b0cda3032e037c11887f70ff21e841b08d8b0f16132c6d443619e5a14cc5a5868d06221eec6ce8d9b048231121a8c5130a5a0d442ba400380064eaa01dc0d7032e269423087a31b561fe47a1400386c235540f98d7900062ff401d8da11b52035c0f18197000e0e848588da3099626943cf87a30f561fe41189443041a36ac6cf856103ea371c6cd89cb1b390e8601780d71696144c29880911c5e1ebc6d587f928850d866bc800317fa00bc06b860503c6065c0038a0b0fea1eac04885132756230431442f586c2369a001c0032755050610588070b6e1fac3f94003807636844a58da903c6065c2958f5f1a2605046bc88070fee3b5c0018da308b61b6c33d8484800700ec6d0852b1a26078c0cb894b1af2201c3fa87ab0fee3b5c3f9820b00ae3d7c0a08007123636a403c85b702ca000c7fa809105ee144ca00845d1b4a15ec2a880d10ac623141b78daf066e367201dc94b1b5211bc3028b4b0742344c01d813d17fa0d5c0d492e305ea16a209ecd55032e135c4d287a30ff202ee5058d7880770e84689810303c6001c10e81f31af202ec6d184bd08a600ec289851b0a32369c6d28edb027a2ff43718dab0bd607849b082e925e23eba09ec1a9279900ee01d8197111a20345fe859506ad02ee6bc83a11a26040c01d81e3032e001c5a580bb0a2602443d787f90462083c1068dab1b3e15ac84088f9021a0f0c21a813d26f2119c8aa8f52817735e401d81e3032e001c25380910f521ebc42c87f9046202ec107820d1b56367c2b5914b03ea37946d291192aed129e28d895b1b4d0e8625385b71b4600ec0f181970742024425587ae874314641d044a7923600ec0f1895510d61ebc2538f970122368c6d3851312b7157c003857a92ab078c0cb84ab8ff2201c6bc44a788a612f401d8197289a12ac25394471b4e19bc05d85591b4a36bc6bc8ff505ee30f46ce82fb2036366a4a5c0d91af122364d280d71f95222e19780d28fd721943e684a700260592230c0e7032e00bc4d2879f0f461eac3fc80912142282c289846086af040c02181a906ad1d9e00385130a361d0e2a78c808db7014479581051296116c24986f50db6182c0f8938d2975) (ReplayFast.packedGroup 6 0x27bc20086f31f25062e0b28007006e320406b8dab0a5215746d484e903a235e410780b30a1605fc5fe80df00d105fe364832f008231b401582f705ba08ec7538d9b05a610a40d840b3800633440cb845108ba118c6d08da30b2e12f42d980b282cb001c01b8c8101ae36ac294855d1b52000c668819722ba38c42848da11b4611442cb84bd0f19035e29485eb044219cc14f8027003a19240f080a904f640e201bcda90006334404080371af203640f580d7002636ac0b28d550bd6388c6d08597031605fc689418b8bd651046118403201505966bc80d71b56000c66881eb002636a407e820902a6089409e87c70ffa05946d087f51c461f7c7bc413d8fee079a06bc4e901ae000c66880371b52065c00380d9041e07ac7d680130462144c0cd87f71b423b9c619813d1b45035e5fe80d700d104f62b2857a80d301a46d2406b9b4a15a438b8dae80d336a40348da717fa13740cb800319a200c403587a311563ddc6d185b30b9d01a66d4800319a22ff4018819700d21e74432818b1b4230cc09e418b800e271a057c00319a200c40cb855d0abe36946d184cb0b664c1c03540879b5a021c5fe80af0579021e17b8081000633440cb8007008e062c33482b9068a0dbc6bc8087115a1abc2899329248608462488cf12479062e0c58dad055e067e6ce87151b5d062e009800319a2065c2b18d79031622b2057c03b09c236a2048cd8b05fe367404086690026000c003834505ee271c1b7801f27b627644c2932d27a500ee01d8bfd055e1c7c6ce403b832e26943d187f9032e02bc6bc4013812200ec15f803b1b3a02445fe82370026014c0cb866105ea23fc17b82fb049100ee0488bfd0026369c01d84df01bb0ac46d6403b81222ff411b8da7007635e2048c0131b4e0acc6d682af0e423672009c00319a2024407d8d1301fa355410e8da71b16004c0cf80dd05fe36746d6800319a2065c6bc88ad0e26145c12540dd833e36b46c5800319a202440088da701ba00dc0cb808f0f5a1ffc4548263023636a426d85d0833f004c6c5800319a2369c01b8197000e0ad46ce82ff1af23fd405e820f1b3e36ac6f2819e8027004c5fe81972129004e1088bfd0006334404880fb1a2603f46aa821d002608dc6d380dd006e02040cb80070cd237e4034879d0f3e21943d590a11b4a08d42b285671b4636ac1dd8f7c812308dc6d3800319a200dc0cb8da904821174136809117fa22344d285130f3e3acc096859506360af424886c5036626fa18dc053092502461208f7701210b6e22e91f11c6102466d382371b520904136800319a200dc0cb8da30122144c16d812d0f861f2c3ee88af063636ac2d985cc863711740018cd10ce609446aa85d3186235e216dc0910a2608dc023824108ba165424940919b4e368c6d480dd0006334401b80910f6622448f48d7884db130c7bb8da2848336a411b8da70006334401b81971b4a145c1208bfd04da130c26d8da30c7e36b2136c00319a200dc6d38da50a2e037404887b3112215242ba424189ba223211bcda71b4208dc2678da8846f369c6d08197000633446d48f970f5a1f1c06e85971f12004c1af4235800e3ddc4e383d684232ff46c5819725be367201dc00319a207ac01d41f58416000c66880d9032e0b6a0f8c0031c9a33420b2c00319a2079407e81971b5205947c48bfd033636820f3c0071db615740018cd10fc23dbc0f38d9d1bf20d2442a41e78412065c07f41b1832e0d2c07f8d9c8337117402391f282cb000c66882091002369c06f9443033636ac6d08ff11c46368c2e984cb0fc9054e104800319a203f4689815317fa037c3da819b0fc236840e3815b8ba6388a0a9c003035a344c66880fd032e3d7c6d08f890f861f345f4813daa4e368a07fc0e5045d03b6619935d1f1102ee0038de51b56000c66881970ac635e40fa80e5041e35540f285d50462522c61840a1817621643e6805b1b3a000c6688197000e23141978337066236bc6cd8de51b5603b46d28457014203fc7ba8d1301f647da07fc7dd000e37946d580ed1b4a03fc0018cd1000e18142fc901f1fa232046aa85d522b103fe0038f8c81f3355407e85d5038d02866d280071bca36ac28986030d5613cc6aa86c907e2265c05082f081db11743708569263a4fd428840bb800e2d2c03e807900fe01ec6cd8c811b4a3554026852d124a087c86290050eed00360018cd1032e001c05e83ff190208dc17b800d01da1fca021c04308b612c42b5862c80ef000c6688197044a08846898d791aaa079440340519f563ca43434043800633446d08da7000e36a40218d1301f635e4316820b0d7a07ac0f28c811aaa0884802862e80874eac3168d791b42369c6d484cf000633442cb80430366279c112800319a2001c0f581e51902355402080a7200a51042f44043800633440cb93cd132607946aa4003800e000c0288da100ee368c0218d13020603e46d38767282a48945fe80bb01fe32042a68549009223c4a6b8dab1b4a054c231826d1bc103e603b8da30abe12c403b8da300a2000c232906d01f1024e65686288087010c04980771b4618b42b586888127010c01380771c42368a021c0771b4601446d08da90006024c26784d71b4e2ff4021801f02b218042d4858b1c41024e0ae80771b4601440018b4b0126355409e8bfd0086007c0ac86010b52))) (q (ReplayFast.packedGroup 6 0x39c06c80e51b4e32046ce8113044a1012053cdab002236bc2b780131b3e08340058da500fe000c66880070f7a231441487f3014e320402080a903c607940528d5505ee0884069834b1e423672054c20d0016369403f81971f1d029e106800319a2065c0f5822e80d30154054401180d232040018cd103d603640088da10026367c1a1820d1b56002c6d2807f032e3fc46d1805b1f1d01a60088da11b56001c5a580690096029a054cea31e8d01a60088da10026367c1a18dab000e2d2c7f88da300b601a4053cda70ac23cb45f7840f043638ba034c20d0016369403f8197000e039c5f38f8f1122078c1a8901e8023004c6cf8343041a36a40058da500fe000c668819708de165c0268bfd0022015c004805b1a26368c0388c8100d2023c28990031e162562047c00b1b4a11540018cd1007a065c23d885b10c221643e484f1025a174c0f181e525063552034c46f1b52133c26a80691b4d01c628c8f9e8023002c6d2807f1b52004c6cf820d068601345fe846f0022133c25e84d51b4e368c034cdad1b5236ac0018625056a16c42268fa10d863b62008c00b1b4a01fc6d480131b3e08341a1804d17fa000c668859708de36ac00880e701b203946d38c811b3a010415a8f5b1b5a0abc3128d8b0cda16c454f40118016369403f820d068601345fe8455000633442cb803d032e3ba43db90270f8e217c77587f308f6144c28c8c810082400c63681e305ee03fc7c48d9d002242dc7138d9a809b015426b80df1d460422009cda91b56002c6d28003000e089c00985611be2366c0268da108aa01a45fe81b300aa135c06f81090f3a1e8442c8de51b5e2f0448282090416174c6aa8d131846042c21a8fc880d336ac00380691bca36ba034c04d1b56089c00380130ac237c46e3800b1b4a366c3658da1000e367403482b31b16421440a887d036e019a034cd9d0e2a36b2026cdab000e004c0268bfd00d236b46f28dc7033d01a611380070ac237c46cd82b3056a362c6ce83c9047e002c6d2800319a2001c36587b11ed63202026c0131b5201342658051a43a368a026c0df000633440188dab044e001c00985611be2366c6d48f470f3e1eac0268c8103d6023c4e586691b3a00ec06e404d8f3e3acc3ce8efd0f42037c0018cd10062015411380070ac237c46cd8413001636940cb8f2d17de37941ea8dc705ee078c6d79119065e36747138bc105aa421400882090255004e6d48dab001636940018cd1032e001c6d3801301ce32046f28daf00d22ff4018805109ba3d1c6d0879d0f4e1c6c0268efd112236741a880a9216e09e417b8d9b1b1608fc71340699b56369c0038de51b5e01a415a87131b5901a66d58da7000e3794311404b9b52133c26180439b423fc46d14013800633440f58012806f174c288400b800600dc6408069008201c40058da10a5a0b6a005c04303c601c42318565001635540258dab042a000c66880fd006e32046d481970b2e3e243e187cb0fba22bc0e385d30a1214a46d384cf0ba1010e0388037190201a40208003000e029c294852d178a010a038c037190201a4020804b1b5636a40018cd1000e368c2d98071014e144c294852d1b4e368461f90eb1aed01c60258dab1b52368c2d98069000633440058d5501fa065c0f180ed1b42066c6d3826d14b101a60258dab006e32042748069240e369a025c071006e320402580a3000633446d4852d1b42165c2948da7099e2f140058d5513ce000c66881e51af1012e0018cd1006e3204038852d1b4214a46d38bc50a26002c6aa80fd000e012c05980a48097000c6688da90b2e00f426781970082012c5fe8d8b1f561e7c42e8eb3090204bc1308a0880e3000c66880711b42159c0058d55006e32046d480d7003a01042848bfd0ba6135c3f28d7881af01c46d080371902001c05380b383c635e40018cd11b52002c6aa80fd032e3e243e382090d7a369c09e822502a501c601b8c81000e2d2c86585e126ae407c2078ac4801700dc640800701ae369c0058dab0ace17ac11080d300e2078c92c81dd0032009c08880a5136240d46f283490c4501c606b8da71b5200dc640800b1b56159c2f5915d1b42000c6688597007a01c468993631af101c60058dab044217ac2b380371902000c00394410216308c0388ff3275e10d49ce4071806e32040058dab288235e40fb85eb1846042c2b3915d1b42088400380d301ae369c6d4804100e2144c29780b313620ba45e18de51a2d02ce267800319a2165c01e845108c611ec6d1885f111e47a2038c037190201040058dab0bd6308c08585670442001c636850d00d709ec596400b81ae369c01b8c811b5213a40018cd1032e01a40b28d79041e02cc07382310fee3b5c0c28d13043a042c0058da10a5a01ac00380d302fe142a005c0e7032e083c11887f70f8e1fcc274800319a2001c3fe8009001601ac445807082cb00dc64084e901ae369c0348da90a9a000c668819703c6400c289852d1b42165c26781650aea223c45485d082cb035c6d380e71af101a65fe80e300d1035e01b8c8109d2001c29480d71b5605940f1900317fa01a406f8d7882cb05942f68007006e320406b8dab0a5236a40c5938f20062fbc6bc8bfd0dc636820c5c1650bca000c8288007006e3204294855d1b52334476d818b014e48dc5f78019003a36840ec850b0b2e) (q (ReplayFast.packedGroup 6 0x1dc5198161145e023417b813301264b8c631871f18b102869718c608127400c60c408f80e201a43b4807700ae04cc5258a1d023a023c0498a4f01823a847278133148e1d349968013029228f452991051499024e0998a1d00d24cb48768093147a101c4198e4f0fde02845548a53107a068a050c74d148e05240468a291499023e0998769143a01a403b811d149601c402b8a492226227441a808f149e024e0998a1d265a43b451e840710ee1f9c727408f80d205540998769143a01c40608e4f02661da4038806900ee292c5249113113a20d444c88851ca6047402b8ced011e096ca2e93430dea11bc523871d25b1023e0998877265a28f2038c7690266007c0478a1d00d201dc08e809302aa04cc7298a4b053a2914250807119cd024e034876900ee007c099808f143a0474525829d0c0229140fd84a101261ae467440938ed20a7404781331496291425085c900d2180400f81fb28e234ec0c48d86811f1da41e9801f011e28b2048c61d1ded023e1e98769003e28cc0b0829d00d204cc2e484a1010e18040fd8091011e066499e8d3d28fe3092048c0690266007c14e8a330942021c30081fb28e234ea047c29d003e28cc250933d19d1021e65a815502ee339a03bc07707a6007c4ed407782662772038c133259e12545e984b7096a42cc06880cf005205e4150829103aa06340c184d1177d01a648d80578ed2014600f88de809b3b24339404b916a211c0b540138e961c0c1398fd90ebe004a021c2770201010621588e88077411c72e402b8c7a057c1378281295e141c01540318af23a6a00bc13f09121bd4303814512e245cc95080a525462092009c6ef0702333470a8d25132900464f884a113d5003625186390d01002e014801d050900261bf8704800f0dd4a6540039af2000c004860d0c59000e6d4800d1b42002c6d2800319a200240088d5500fe154c1078007009a2ff4009821d021600243068092802303f40f285d50ffa47746184007801a3684004860d001636940018cd1000e0cbc008801717fa00c46d1855f1c4212dc23280d31b52004c8b0924d0b2e08746aa85f70baa2b22018c3bb0011005e0068065002d00460068011002f2ff46d0800319a2065c6d481b30b2e135c5f689b88023004468980311b3a0cbc0068da10006334400b80fd1aaa087447d8da314b212f46d440178022344c003803b1b360cec19e80168077004468980311b3a0cbc0068da10012000c6688197007636bc1a18d9f044623ec6d1804101da36a2020c00319a2078c0f5949f190100ee0058da50012154c0018cd1022608746aa81e5154d00c600383350085005e01d8d9e802302dc197800b1b4a00346d084550006334401e80090aa6083c03f819701f6505c00b87cf10f200445fe81f5190201040188d9c8083010411d800b1b4a0abc6c5823f1b360c3485b82ef0a261b2427940318016369419a8331066e367c6cd80bb1b5d004672587a303e100360068d13000633440048031282e3b5c3fb8011032e012c0588806809700240068d130062000c66880fb001636942a9820f00fe065c43491fb01b2037c6ce8c8117fa0ad45e640318b760142006c011001a2ff40188d55043a36a406f8055001636940048553041e01fc0cb8007015e222c5ed403197fa000c668800b1b4a3aa4004400d80a200246d480310022002c6d28553041e01fc0cb800700b613246d682b3056a362c6ce80e5001a3e3c021cd9f066e00ee7ba8dae806336a40088009041e000c668819700622ff40238f5f035a00ec11880d901ca32046ce8bef0a6626cc79682b5292a010c0858ec080770044004820f001636940018cd10fea1f7c07c87f50f5600ec299800319a20024107801100622ff4796949505ee011c4d987f31ebe06b40058da50aa6065c0858043056a36744ba80e507fe157c6cf80a11b45010e0058dad0572044c8618f5b216e157c68b91191d7e19d4559403b80063344004820f002200c45fe8f5f035a320480a91e10a26010c0fe821d00960acc01d8dac8097000c66890150022362c04891ef02263672021c0470006021c10886c513d500c60188f471df23dca008c00319a2078c0f58bef190100266d5800b1b4a00242a88da30a92369c2aa8daf002236a40018cd11fe236842cb8fa11c421d8c3ad91611545004e0018cd11b52165c0058da5032e344c0d680fb22c601c464040119b523fc46d084d501d500266d580090022012c6d34011802236bc6d4800906162ff405480131b3e08346d5800b1b4a01fc0018007008636847af81ad044a3fc44448da31b360cec02d84c90f7a36b441482b3056a362c91a8d9c808700446d78da9001212f426a80eb1b4500260088daf0026367c1068da91b56002c6d2807f00063344003800917fa00c406f8f4700d21e8c19d87f900ee2222004c0111b5e004c6cf8da91b56002c6d2800319a2001c0548009014e0cd419d8d9d11120abc11082251b1635540d680fd03ca010c15a8f5f1b5a368432884550ffa11fc43187ca8087000c6688dab002236bc00380131b3e02a400480a7067622241108d5503ca03f41128d13041a36a40cb8da70d7a050402140099b5236ac0058da50006334402b800900b6344c6d180b31b4e3fc46d085970a2a023a059c05b1b4636a40018cd11fe238846d091610b2e2562054cdab0006) (ReplayFast.packedGroup 6 0x3a640f7825b14a6068404684af298e291c2448a48842704cc5398a4d00a201a402b86b3149612842c18f490c6e294c226836d042631d45da42138c06066c558907c810f38d4043421186ce0142105c80b143d02260448782841333240d841fd962e1dda0fbc8eb13f907d67bb8e210a7907c6413937a83d7171496441e7896a12dc0148dfe821f0cfc10b83b30846043a0f2c14b028107662bc9414828347340a041d58a6e48ac4e741d18052485499441c7a1e6007c130813a836f38d44d641b184a6248c4df41ada7563cb45db419f86e640820cecf590dee427489b866a801b1d4c006419b8c060f2a0ccca73214d042626b8108832f099c12c4195844a4eda0c6c23d0515062e02493c081bf037c7e6418984324d1a0c2c1270b0206fc3ae90dd20610106203804080271c0c3af924b0025022621c838326463fe4987408389de06fc73c90311e120834418882b1066237474388430fde383c2ed8dcb03de1cac2c28587059a0b3c04480830d9e156c762403d84c218d41ba82cb1e0a49d49cf8831105600f440d88dd10861b4c18086d10daa3e6406d81e90a320d0c2aa82131d9d060e8778cfd279d04060348050805700ac0804137826e27c20c0c6ff143505fe5808b9509822e320bbd1cb0b3905ae53489ad02c228f20b2d1230a4504be51a812f1465057e0998e4e82a30e6c43b8133147904be0978a2e829f28d44fa90f9149902ee05d89fe8293101c562413d87360e6409983731355041e2b590a480771d3409e918f0076041c0a58141a6a6406448793ab0c3e417c14b4107a2063c2a01dc74d231e04f40a4810720a216ac2be873d0e8a05040a7803b263d053e8c7846f135a03a44e6899d138226fc0df85730c52148c306931a828304f43a6918f0292041c0a085aa820f123c3a68151020e041472e814f0eb21da432d9330829f123c0a8802519de053c539908302a7349c1d2414f890e168c28782f3029d052609e85b120d216a416884250e821d1400d9267009e01248a184af0ee6143c14182f30292053e4ea80e902221f4464241498b52050639e9060827b41ac68c86f51556122432e85b12286109209dce35134d00c60188436825f301c3b2412d956e128456b412b83260602088c33313a9042e3c2810d0e8d03fe1b982ea81f70e0c1dc40f997ae2872076c39f14e103ae4f789f113da00449f340e99382524c4ce40e7837e053a072c6751bc5037640b83fa81771f9c52740a98ede1ce41fc408782fa014412a817d00a24cb4099801f143a02ec9a0817d0152021c72780510d8e38cc8768e17081228cc9ba816119fe06745e782b3056a1e5c3e940bb82fa02a402880bb053a035e3af932d21da1dcc5d682de8177021c05bc0a9016719bc36340b18c3e41f2049cef72575023e16580b0810f05f4028806901521b0414e801f0266393c3598a1d265a287c0438765268202c2043c01f01521b04099817d053a024c50e8a3307c205842508087033206545f9947f1a05021e099817d003e02a40498a1d00a201a4360829d265a28cc0b080b3150a128404383e100ee093c50f808f1a7e17bc244903d146a029c8e381bf1966041467c408f80ee04cc0be8e4f011e40a404692c118bd02ce2e48a3281630de43aa86370dfe1a649778616815305f402b40a7a8e24d9c9024069826622fa02bc13300ae01a43b489aa80d3015c03480a70ed22672053c769003e029c02b89c100a201a405480af880e1be427a8603233e4cb448485f1135a450465a8155139a06fc58940a980ae02a44e88051014e27044d3837300d226841e689c9015e27342c18935053a4cb455489ad13aa3c7c0d140af9342402430d85ef135a30bc4ea8a75245a068a054c05700a2029c4e089a706e6180c034874b0dea0184002913525ea02a44e28cb502aa02bc92189c90192096c62940af935a26844ea82f30596336438e87110e3e335c66d8cd30af2044c800861f14e902a600c83ed0dea180c78691db091235d4082863d28e603a2053c769014e015c02884070a2601a409989bf00c60d9c90d89d1199211cc054889513aa1ca446390ed11a6272451f829c815332d40aa849119c5029e02b80a70ed22682053c069003e02342898c1d0ed201c43008057134e02a412d8393079a490c00089bf05a215cc057846f2686029a057c0510a2640ac0da8647139a2ec434f40a980ae007c4d3837300d2023403880a9011a015c4df8573015e27446648f30815f015c028801f134e26fc2b980af022e023409d80b106b23e0c40e88870a4611bc2d691d5268502c602b89bf0ae618ec3a6805700a2144c034844f0a0a11341fe8665082626b4237852310fe210c0a48701279e2752057c08d073220c440d88851f06148c1ac846f08e6274428291d0815301a400f808d00e2180402b80a7853a272403889bf03f61ae41ec40a186e6314c2d0847114b1024e4a48a2c811f04cc51783d3148d01c665a924080af007c038876900ae023c1e98093137a27f2049c08f0ed20f4c519807100d201dc02b82f7012628c465a81551cfe028460f8a2e81431834930409381261da404783d3146602842e48a2c81431da404783d300e23a8451b8a3302c204cc97192731a85024e17b808f0ed20f4c519816100d201dc0998a2f011a024c79c80a1026606849718c5081271da404783d300d2))))) (q (q (q (ReplayFast.packedGroup 6 0x26d402e801f016e32d411c8319230502de02788c71d0e270403b811700ba26d401d89d50c0a4f6c1df9185064206d44e68d532696271203bc25b003e04ec03b804f11a220d409e4077936a0174203803b13aa01044e8825b003e04ec8d189c500ee267496d8df5137d01de301840700ee41da027c04113a200ec4ea825b215611bc02e89b5003e270463d89c50c022f7c02791cd0849017600f813b1342010401d89d513a2096c02e807f827a20c44668209038d017600f8041134227444da803b13aa04ec48b805d133a32d43a689c9007a06dc03f85270df626ac3ab8209140615f42c18427139900f6010803d03450176010811708124f6c02e807d836e03dc01ec03d0d66015a02ec02318d64eaa020c25b136a1d2c0208117016e20c4415882f1036221442180d7036e0ff402e807f2516268433181010a7e01f2080c9c11342045c01d801f133a03a465a8f831f021c8c088851e81af1d2c4da801f01ae101c37b890912a232d206bc01f02760dd41ed803b13aa26d44d087d10602359c9e7830506b2104c0f480b9133902de01d89d504b6007c09d8277134202dc0db8f050266015c4d586b30d82023c14e40b7803e04ec020874b04b626d403f865f00ae4b5c14789aa80ff26d400f91351cde180465a404184b6007c09d8041105e04f2020c277008101764da84070e961bdc8d489cd116a00ec9458239022227142c09338808322d43a5825b007627544da89a1008206dc1fe928b13820174737807d010232ec0da81d3139a437c4e4407d936a2064043830680bb27044d08819136a02dc4ce4041803e04ec4d088e1108e206401d89d504b626d41ed837506021a649e782cb27960d6414e8413060a02e436080e91d42055438f8cd88077007c09d807d13a201040db80d70076096c0b98cb510ee20ac7438101023e057c03f805d139905ce01d825b003e04ec02081b706ea01f44e88173105e04f41ca811704fa09ac6ba80570cc216b20b9c07d13a21bbc01d80d7133a01040db863d116a04045398115139a2724274859080ff035c4ce8041036e06fc01d807d13a21bbc31e811509d2251c4e4403b823e1dd403e89d1003e26d401d807d13a212bc23780d7133a007c09d8041036e0dd44e28cb500fe06fc9ec88970095057e06b807d13a2007c074902900e1047e08080d700fa2744377874b003e4a2c08f8776820326d406b899d008206dc03e89d10dde1d2c00f813b080e040444a91a9138a039c4e640d780fa274454289b4808301f44e889b5150a26d403e89d1003e01043a586ef226a035c08fc0e92052180403840d7936a0ff403e928b13a101f64da807d265a06da05bcf83010f0d648c1407d810e26ac03e899d016e1c0c7ec875f0f06104c3068a73139a44ec4e440b7810e26ac14e87550c9e075400f813b06e601f405483cd0d063bbc08b8cb50afa48ca054c2551369021e4da801f027604cc672828f053a06dc1ba90211a62268203ec9b50812518c00f813b00fa06dc1ba89b50812193c4d580a9079a13dc4e080b7053a07543aa8683010e045c08f89c4816f01f44da86430e063f643af878313063bdc1c2856711d902a64da86f301523f646668614815326d43798d53138a26ac03e81b70c9e007c14e81d50eaa021c5f589c0810f18cc00f813b06ea11e4758858100ff29cc4e6407da6a626d203dc42b0812232417189612292025c1fb822104f501e651789db011a27f203bd1a302aa028c99d402b805619fa010ce350042254a037ced305c60e2c1fb843d00d5008671a891b123e00844c3806f125a01dc4b780b700f601e403e90490fda206c46e924f060501de48d891f00de24b40108987015225fc3a5808700f601fc03c807d0c0231c489a89331282359c424881b110a237403b830525021b52037c0a912fe1d2c043807b00fe101c8d4897b00de22e40af85db08da25ba037c0870042261c03e884b11ca01bc49f933f12821bf41f4842b26c902a60438021130e36c447280a9125a101c0af823912dd02a606b80b6804302dc48d891f004224b403d807900fa0e3c35f80a907fa250449388491096206c44287ef0da641244bf896f00ee4f0c25740a9804224b4054891b123e01ec03f80790eee46a4300897b116225ba054c07900fa1d3c3b5874d0ede1d2c499896f12fe057c40e86d28043246c48f807900fa101c44a86f312de057c425806f12820df4171802123521d3c0548b071266075ca6b8127162900864b4891f00f601fc03c897b205a22ec3f890491266076c01086310c7a096c4bf8479259901be203891b00f601e403e83db124e0f941f3893308260de43a7893b23523f5403781df088e3bb41848c6682bf246c48f807b00fe01e43f788b9209240b4499897b0e9e46a206bc07900fa255a05bc01f1265021e00f86be80ef11bc03f807900fa1b4c4bf92c7091225a2034c06907a6021a034ce3500d2021c0be8051053a246c03b89bd00a2015c09986c1149e1acc0af80d7265a294c0d18a3c80d338d40be8051016e01a40b980771556260c9a981a1a1a229cc219858e82e705f40438051016e01a40af81330cde068451e814302e506860be932d00a105ce0998a73149a078c0be840d06ea06fc0d08d671caa372c5298413058605cc10941a1837e0f6c08e8133108e2124425882f112e23743f781510d32) (q (ReplayFast.packedGroup 6 0x290c3ac875f053a18dc3b08aab07fa27740038a3c81db1bfc31b90f109de238447288e311720dd4521933914790176539875925d21d7c14e80570ea21cfc1b9805d01da2b0c56b8ab7025a4fa2076c6370f82237499f911f0d320b0c13f8e7d01d901761b98a730eb24ba43af829d0ea24a2c02e8ad70c6e1f0446e8a8d0d320ff4534405d8dea180c3ac875f053a017437f8ab7025a215c35c819b0cee2a5c539875915ba4a2c3af8aab008a0ff44fd81dd14e2085c0df844d1ade0aac6ab419b80ae29cc3ac8add0ebe0a748f6889303d62a5c5558a5a80bb0dcc3ac875f053a29cc974875100ba042e0578add0d7212842fd405d8c061d7c37a885725160dcc539875925d20a7402b875100ba1ae42508f490c6e2a5c555804507fa27ec0ee8a71042e06fc22689f3022635c202ec373156e103431b91ed0f8229fc41588dd15560ff4a35869913bd015e539801f0eb21d843af8751053a4ba45188ac714920dcc02b8acf0c6e23dc46a8a3f1545015e11887330dde015c737819c80af08c43778759003e28c43b08a49046a29cc56492e90e7627bc0ce932d14ce03a441590f90076066c12d811500ba21dc08b810b02da31d4943805683371d641188235142229cc564801f146227bc0ce92e9265a299c0748aa310fe12bc237819b27062ae20cdc231095e1cec37786670eb21d84524823514e62b2400f8a3113de0674974932d14ce03a441590f90076066c2468419255508d612a8759151108c63ac823104aa2a22118c7590ebe0a745398ac90ec22924563801f14622b2c31991ed118e2844130937f154508be35991d9148908a6319863715c1089e5258a13033e2b4a112c2e71a2d088e00f9244843706cc900841884331dec7369222820b05b4335405780ae11348e3836d06ca0abc17280d30c3e041210bc603086210cc3be932a842b1bbc1498c2c84271bbc61682b10cd50826992878483d3102448c8bb6838f163c07793aa809f181405c81c70c3a013a0f2cbe125f9077e3ec8eba83af0d8c1b581d683b71f64139875f0af218840ebc61f1791075683e8232838f41f405c416d8562113209ec8c3027904160b68229020a06aa0dbc7530c8906c619c833d1af506be2348780835b160c074419d9c6a2a220c8c373003e01a487b86d71056183441b898f0f0905ce31b8822821718f4135874b1cda10cc911827b0efe1dec03a81ab2772042a0afc74b0a89055e73193490719020e39a874b29310086010808281bf008406f414780423b120a0c0211e5d04f601087be82770084774411f80421e42088c0211cad04065618a0f0596299207bcbbb035e00ea04fc61d013d03a64218e87037e2fdc6e540d783220a542d540b7824e34241cc407b885601ec18940af9c6a2aba054d37102a9028e34786c680ff52cc507407d95ba27ec538940915ad017696b80f902a1013e3c381130c5501065498477151100f62b083de807700b401e80a901d200ec5398111139a27044ce89d5136a010439581b10ae6147c43f8e871c1e06d40df8bb1036d0106016803d015203a401d8a73022227344e089b5003e04ec4e48583036215cc28f888310fe4e4c74389ab298a175a016ca73005a00f44e08041007627544e6804f138a017403e9343053901f62c08eb50c1a243a02ec9cd009e271401d803d022226d430284091382275400f846f0362398c9b9937126be21fa027c03b007a044401689b50c0a10244e089d5003e013c23781b126e621fc74388db00ba447c0da829d040218ec09c819d0359013e016874b007a010401d89b5095217d4335804f20d901de3028bb714ee0a5a027c60508121cf43a293f708fa050400d86a105de39f427f402d936a00f402781e50059017601d803d0222273423685da805b013c08b89d1136a181401e89c1007627544e28479005a02045db81b514e627349ec8e89269500b6027803d003e4a5c24c89d11382271423c811703c600ec02e8a4126de52040ab8c77176600b4162405d938200ec4e68111253e4f62027c03b13aa27444da8605081200f44e093db040202040da805d138a29cc4e68111009d01764da84090c0a08040da93db010200f45ef89c914e600ec4ea89c1139a04442c185212066383a027c47920a64d2a01ec021008226d401d89d5003e04ec48b803d0812013c4d0807713a20174011807c80ef26d4555803c80bb007c09d89b50076010401e804f134227544e883cd004604f40db87d1196d013e1b38f4a807b26d400f899d015e00ec4ea804f036e26d41fe928b13a200f400f813b13420f3403f404f94e6007c301803d009e268402e84fb0276267401d89d5136a27340df8d67108e212c41787ef027a07bc0f683cd01020e8a02ec99d0076275400f813b138a29cc4e681bf1ace211c44b93f91819013e01e8603003e1be4027815514e626d420383db133a27340df8e511626077410f8d2c809f30ac4da403d933a26d401d89d5003e04ec48b8117196a04fc4e8804f036e00f461589a0809f00ec4ea8117003e32d409f89d10c6a27240d8874d0c0626d448583cd0412195446388d3147e417414e4041936a017403b81170082013c05193da809f007c4da805d080e010437c8077121232d2020c07700ba01044da803b003e04ec02788c7108602dc0db9477239a104c4ce8cb51caa051c13440b780ee) (ReplayFast.packedGroup 6 0x43e3568014820b2bbc17e8aea80e71db43b580810e961d3405684910536040c04d876f0e92043c03991c31db101ce3a4813301ae041404d874d024201cc5448a8d0afe439454b40738e961d3429c84910eda1ccc39c876f0ed61d3c39b836d1fde39f42248c391e22260495694d50a8206ac22e8073092d048604d874b0e6a1dbc3a48a9315a60db47f7844909421a9c14e41058e961d34248850110a6486424b40ad8102026c3b6876b015a048414d8103097e0412090c74b0e921d3405a410f967a0bf45ac4105815a026c260810505fa2d8c15a8aee820b50f45a3410396820bf45ae40ad967e0bf45ad40a9820a2bcc599876d0ede1d343b5874f015a064c10e81fd020602a2082cb330eda1dbc3b58af3015a064c7e081fc8143033c06380d10e6a1dac08980a081ff0ebc52140d78e9e01a43a4803a815b2c8c57981871665028676d86e4813b2bb457c867d1605026e53e80628113180406b406380c629fa037c4392562428c3b0808880c710340318a2d00de27ac04d8aa314e6001c5578185265a298a04dc25314e6028431e809d14c6018c516806f13d61034557809b207a096c782882b01d2160c52c409b80de27ac04d8a0d153602340509029013a298c55781bf081a31a418f87fa8143018c516809d14c60dd404d8a0d00de27ac2068ab701422a6c5398aaf21122962050c13f26b6045c14e86370dfe264204ec3fd0e9a026c03782531d2229cc4848a9b14b22abc3778583156e41745d8829d036a1bfc0b9409b80de026c531840704a629cc210807b03be180400381e48137101c03789eb00c628b4206895f01362adc1298a7308424a2c5578601153600840938aa281372254551806f13d6018c516840d04a629cc0738aae80df01bc542825280df401c55b8063145a4d4c531860508121034522825314e610845558aaf141a2a6c72d8077010201bc41888491e12244c6b1406f8596206c44288dd0606147c38d8e1280d7036c126405785c6100c379806b06563a941b4827500ad01ae2018097013a015e03781cf039601aa025c6f10e0e26ba015c7d91aca1be48518a73129a188404d8e390159001e3ac802b003e1d7c02b8007053a28cc5178a2d267a4762003c02b000e015c3ac875f053a007c0258a371466240c516404b94e6007c3ac8a3514661d8450e86f10e76017454284a513b6287c10583790096225c51682171cce11bc0828c2c80ff18343e2402b800e29cc03f80ff014212bc841934900564cb412a8152805701fc00380a1095e11bc3ac8a7301fe4ba43af829d00ae1cfc087879300560484093859f11262a440748a56821f1d843af80ff000e01fc53980a1095e420c70392430d664d249678e6308de1d6437792e9053a015c00f873302a60f6c6c78cc120520484093859f00022264449813711b2043c4c2825122b63b543c380c7008e3f9c15b410f8eb21d7c14e87510dfa1dec44f8a7f0b8a12841448ce10b82090c08740a180fe03fc3ac825b000e1bbc3af829d00ae1d84399812d02da028409086051b1e25440bb830f018a03442bd862e82ef001c03f875900ae1d7c14e80ff0ec2096c096816d0142048430292230ef218a20b6c26b04ee4cb410c816c81432a3453f8a810b8a0284117412d80fe03fc3ac8277000e1bbc3af829d00ae007c39d8733185a416c08a8d8f265a33048148121024e00041e88136824327c44f6801127d227aa07fc07f000e1d6453992e900ae1d843af873b0e66007c1f080ff007603240348121025a12bc237859d113a20d49ca8f09147a20842528a42825b096c0bb839b08de20cc10a889b181a120c05740ff8c0603fc3bc862b0c06001c07f87091562188207fc07f2516001c3778a730ec21cec848898513e6388c335821523fa443a03fc07f0eb21d7c14e80570ec2094c7198015094204b405a84911cce37ac44c90b303ce23346fd8db5232219dc07f412d80fe1d643af829d04a60054719800700ae180c37888570451042e44f883706e647b40b083b70cf2170203fc75914e64ba43af829d00ae1d843a88a4b15a60dcc3198795118e3ecc79d4007825a042c3ac87610ebe0a740038a7325d2015c3a882531c66005403f84f503362f4c1148a4b15ae2b4c5018a12845317149b4419b93e601fe3b0800704a604b43ac875f053a08a453992e900ae1d4405a807f01ff293c07f8ad2825b007c3ac8007146e015c519875f053a1d941438a2c82171d840038a730eb24ba43af8057003e1d445158a93053a08a435a8a4306e63ecc758407f8d6e3ac41b99411077a292a003c759003e001c03f810b025a27f427a8a2a825b1d6453992e90ebe0a743b0812d000a27fa096c6370ea20dcc47b88d5000a284c51f8a0c82171d640028a1a80ff1d6403f8a970eb201fc00380ed84aa286a03fc75914e6001c974875f053a007c3b08751025a01fc12a89fc80ff04b437f863714e603b41b987c111ba4cfc88f82c31ce2240403f810a81db29cc076412d94e6017409680ed949a03b4523412d8c6e0dcc3e088dd04fe447a02ec01f1455001e539875925d21d7c14e801f0ec21d4439f8007143a28d47a787650c6e017451784ef1046427c0da8a1f1cba28aa02ec63714e6007c9458a2b15560ff44ed820b1fc6287a003ca730eb24ba43af829d0ec21d4402e9411149a1bfc0768a472516))) (q (ReplayFast.packedGroup 6 0x78c95540b396e6014c7998b75099a00745b280e10eda1d2c3b7874d0ed61d3c05994d908ba2ddc32689b703fa21bc94b87a702fa310a059c01d16ca03845b98525032640745bb40ad81422dcc579801d0e9a0afc66e809b16ea132c5bd40a18e961d243a68073014102a6399884e8147130404d40a195262a2404ec477013501ce00e8f00804f1d2c3a480a2803b0074050809b004e01cc04e856d02ce05fc57b40a180e602840828367004e026c3a587490d762a4a050c073013a15b40b38f77093a00743b6874b0e921d343b5853b014202d47b840a1813a01cc2b68167004e026c26d84d1171501ce03980270d66040a039c027013a007404d80bf055246ba013c0270556009c00e82a91601009e04e807301361d2401390b323722e5405083671426128414e40a181361d240508a8c804f00740398749004e0ad45798aed0266035c054836713fe0eb496a8af4815304cc00e809b0e961d243a68a93151211dc57b8539148604cc00e83b1075a2b9c7888af4804f026c3a587350e661d243a686ad262e2d54013845b171a02a41b3804081532df4099801d160203c404e80730ede1d247c289ff076211247888b26813b02cc00e809b0e9a027415582a3055202a45808af302a604cc3578346813b02cc39983c101661d2c3a48015013a0ad40598749172a2eac5aa867d05390276059801d0eda1d243b5829d015a215c04e40b3803a01cc3b687330e921dac33780b305620aac15a808316062bac5768f77047a45a457d88051dd6389c57780ad0536534c186853b03a23882059c7350e661aa4054896a815b00743a587490e9a02b2054c76b0e6a3ddc372801d0eda1d2c3a4874d05520a8c5818b0115d602a414d80ad892202d457b40a9803a3ddc57d874b0e92534c8a38af715de19443658ae0803b026c06f84d701521db43b580b30536534c7bb80ad15421d3c29d8e210e9a007403292ab030d037e054876b1eee1db4059829b29a614ec71080270e6e02b4550855f21861ce41868d0b0faa0c5c01a874d003a1d3c0ac845110ae19bc06f8b5b16322cac35180fd107e2d32056c0a90ed63ddc3b680b30536534c29d8e2101021d2c3a7800b0159037e054876d0ed602cc14d94d31eee2e1c3a587350e921b945c780df0556451c5c68c2116b5037e054876d0ed602cc14d94d31eee2e1c5c785550a76157c42b866f01021cd439986a9169a0ac41a080ad16e6430c10380df166902ce054874b0e921d343a78491021e0ac4155876324b6044c5b980690166038a089c74b0e9a124404d80a924b6466c2698b9e81c72e2459f8b4d171e038ca6d410f8e961d342488177013502a6039874b0e921d3c08782b1055602a45a08b75169e01a409086c7294619bc08994950a262cdc2058c4d025a2c2c3ce830d1d8e55445ae41218152048404d40a98136131c2658b9f0136130426584c7021e1acc032807306b21d2c3a4874d29461bf408994950a2602a4205812d06ce2a4c5448725209e23ba0c9cb730a662c220c3c74904222dea054c74f02fa01a4054410f8136043c5ca816d89962e92087c09b09c213345c9407381361d2c39a87330e9a1d3c17b807300160abc95f82b105464c5c25a816c80e70bdc03994a7021e04b47108f77243a2f4c00e866f015a2b945758af715f6417c289818705561d8c5768b0303a245a45778ed11009061e04d8b0102ff135457f40ad825a487404d8035015a05de07a816389c2135c5c640f5971613645d240ad97a619bc710801d0abe03d43b687490e9a1dac3a782ab0ec6496c0e8829b014a058c0be80690159058e0f180f5058a058c1b290d120fa3f3c10f817682c703d43998162806b00d40198b3e82ef2ccc5988b2f03622c847ce8b28825b043c04d876d0ede04b4a5191c3187904b60968f2d02db05fc0a9c15323d62be20a9c4bf099a2bda096cb1116161334572410f856a0aa408287330e6a1ab43a58749002a026c5888b951e5a04b2082c2a9056a1cd4399876f17a61aa48768c3c82071d2c39a87330e92043a064cb9109962e7a056c0c916f502862508a9480e71d2c3a6876d0ed6020417b8073015a041405081030536124404d815309aa13445cf41539712136c5c541038d66026c3b6874b0e9a1dac5c884d109be2e140818af881431acc04d816d01422e1426a8b92820b04140a9416d868a1db43b5829b292a23ea0a9c0ad0102026c3b6874b0e9a1dac0a98ba1172a0a6c2488b8d099e2e920a9c0ad01360ad40a9816d15fa2bdc0b9c4cf15fd05b604d87350e661dac8df8f770ec61b9499480291f361e020a9c08101361db43a5874d0ed6124414d8af902432e4426e8b92815b026c05684c709962e7c082c3450eda1dbc07a91c306dd02b6040809b015a041409080a1025b2e3425e8ba4824303d41a2874b0ede1d248de836e820b12741a2809b0eda1d2c3a6876b020a0ad457e84bb15ee12442a0845d092e006c17786e12945041604d876d0e961d343b58ba1160212ec0818b8c815b020404d876d0e961d343b586b3097e13140568b8915fa040e24885390d5e011c58240ad8136132425f86b31716028607a83450e961cd439987390ede1d343b584910d5e14949e882ef0dca02840898c3d18fa2f22039c08101361db43a587350e661d243a6876b015a124414d810300e61acc26681050552) (q (ReplayFast.packedGroup 6 0x38d400f8029157a026c01784890cb61bd4003815f0c06086a017c0031c6a1b0414e8029157a1bd400f8a35149a0dcc4fa8bd10c062b2489a8a6b15a2049c2e281eb18a6224c12d841f036d00a671a8029142a38d44fa808d0a26007c51a8a4d06e625e40578573005e2b245688757144600ec034814f023a17240b08831105620cc0d28885106e227c3cd822b045a148c28f8c01076e069c19f84c10b86154c09e8612805f02bc71a89f5003e28d409393ed08e2220c44b831c805305c406082771202127c93f402788f24a9c53d401da2fa192c012801b0c061bc455881d917b209ec11280d28017057c00040038136000c3a4874d00e63b62001c003003a2e9c5b6800b0e2a2e92005c09b0016009c5c580730051002e001800b0e661d2415680828007000c06b800b0e921dbc00e844f00ea1d34544809b005204cc3b68033007206a431786291bca00bc01f8203151a00f42e28355083500fe3a5874d221900e600180d700661db43b7820102664e22019c74d0e9e1d243b7801d089e538c3a6874f0e9600cc29c94d5003a1d243b7844f01361d3476c8b1c80671d243a780030e9a1dbc00e80d7089e002c03a809b00521db4a718b19035218a46f2802f82661d2459280ff1701009e005874b0e9a3d82001d4a70ac6002c079801d16ca1d2c3a4809b0af600bc15980270d8e2cf45ba82ad0cde000c6018193097a2dea017c00b01362df40178b73008e3ccc5ba84c916f500be5be809b09aa2dea014c74b0e921d34020400b813600e4019802f003a1d2c3a4800b15fa2bb40148af700a60aec57586c70cde300c57294d3007d014e3a5874d001600a457b802f15fa4afc22d803f95f2130c57f4029805e002c0b98afc801700bc005802923362e7a014c02f001603243a5874d092200bc0198b5100721db43b5845b29a64afca5d8b0d0c122d0a005c0390066134c26384df00162d545a68b4f095a1c6c5ab400b898e13742698039005e1d2c3a4803f23561b1c3378b8b0eda1d2c3a6876b0e9e124429c92bf00a63374014845d00162dd42a080cb062201a46808b5d16363b8c75b8ef0807f00e426e8033003a1d2c3a482bb0d8e2d1433784c709ba134c8ba88050f562e2c3a5874d0922144c8e98b9329a62c3a01cc033005e00743a587490e9a2dac5788b49286200e43ce8ec70136134c26384df16ce2da45b78cdd095a1b1c59d8b7119ed00e600e874f00723c6c0348b648073007426e8b6c806700bc019803f237200741608b79026600e201fc01d007e00cc8dc82c0807f007401c813316ca0a9c099872116f900e612380a9006700bc019803900aa016c17b8039005e1d3c01f86970d220a9c04d806b00ce2e8c5bc833700d232e2033c4c70e362e5a01fc02f007200cc5d0871b17561a8c01f405b807200cc017805b0d2e1a8c5d0871b1755016e017805b007200cc01f8691054e026c0358067172e131c5d1406ba93a2d0a033c09b0e961cd43a6876b0e9e1c6c5c88b790ab213040348b89134612443ce879f0a2621643d591d3161a434c3728b991cd6115c27986cb16bd016e01c8033005e01565808afd0d221c6c581403fa92e026a01cc033005e00745b78b6b15e21a5c5b48035898e026a019c01d006600bc38e8b6a806700bc01987150e422e8c3518b91099a026a019c02f0e422bf2017c0330d6600bc00e82c0806700cc017801d0eda1d2c3a4809b006a1b1c337803915e22bfc575803f15ee12f457c855f0d1e1a5c5818aed22ea300c4028ae510f203bc903857b15f6144c0338aef069e0f54314403f95d60074578874b0e9a1244299851315ca474c2bb85790f5a3e1c77d80d322ea0d4c5764039805e026c01c855f007e2d1426b8167167d00fe01780390abe059c04d80330e961d2401780350d8e19bc01c868f0d2e015426b874d007e2d348ba8ec70f3a268c2e585c9158d01562af8055003a2db45d38b5301c20cdc0c68c03100a3bec587887901de481ca69857b17362e2c28980670aaa2d8409d82071be100e604d801d0e961d343a7806b00da016a01acb01168e2e9401a806c806700cc017801d0e961d343a7809b00d600e457f805b96da2e4c2608b8b092214cc2898b0f05fe102c0348b7a8073026c017801d0e961d340368af115ea2be419a805b097a2bdc24885250a66144c57d8ae50aa200e406d82ff10060834574406d813600743a5876f0e921d343b584d709962e145b484910a66144c1968b0b05fe102c0be86a480d72bac5a084cb168900fe00e8af109ae2d9a019c033007e1ccc3478782807f2c045d280358abe026c0b3816280671ccc3c2801d23722dbc580802f168e03840198b8d006a2ce403587a5105200fc15d406b80da042407a403f803a2dbc5c183350e721dbc91a8f2100d62d8c17b8b11069a3854077803d07e900d601a8af7007e2baa019c74b0e9238ac363802f168e2e0c5ca8b01006600745b783350eda1d2c3b7874d0ed62ce410680a10aa22e74869845d0a4a2c4424c80bd05b10286580801d16de03840b68140805f00bc06b81330eda274a017c0a1003a1d2c3b7876b0e9e2bcc5b98053015a0a9c1238b7d26b23ccc5ba84cd016619bc3388e8116fe158c1aa870f005e434c80d8328805f2dec17b8af3003a2d9407087350e921d343b5874f16ee1bac1888b09005e1a742e3803b11fe) (ReplayFast.packedGroup 6 0x3c414e812d83be28aa078c6f70342001c0cd866f080229cc078812d25fa28aa0d0c6f7080224220cdc07b145506364428f6709d2147a0c5cc2900a1061e50880a1033905ee5328a2f141e18cc0bd4183803e283c5328a2f02ff0984782883110562374421817186ea060a07dc37506e628f2076d34128da01e464140e1a2fe295a06cc72f27b2195c44e872d258502de37c80e080fb28bc1308a0e8047008c9898072802f007c3b2818713f629cc07680170076015408e839b10563a1c05b860101f6289403e40b7803e1d940c389fb002e00ec02a80ed023a0e6c419889b159e444c56b401781b229cc54b8187003e1d945138a5306e602dc00b8a22816f03b45398029003e1d940c389fb159e41d405b40ed830e27ec539802901b22a5c00f876504b603b407d8a71037e289c04d8ad702e22b3c52d800703d6224c743884314c205fa0b8d397144503b606c8a97030e27ec00f8765007603b453883fd051e10ac9458a53158646041ac836702ca286a076c01f0eca061c4fd811d00aa29cc01480d9152e06fc7848171105620cc30088430fde10846e58db303dd036654b801f0eca01cc06c826101d903660398a97003e1d945398a270052294c1b980d915ae026c7818583126a45ec14e8acf282a076c51140d994e600a40c389fb01f629c40df801f0eca2a5c5138a5306e601cc01d805b023a43e473d8ef324ea39e441580d9082e3a1c41b8ad700fa01dc2c1860f1fd2071207dd32d152d02fe21c9157214629cc1c1876122da04b407d8e0b017e2f8a0b8ca730052007c3b2818713f605c45674187830e062c0c68a971556064e4c181a0831b061c0c58a73152e038c37d8271211624820c5d1cd152d061e9a98a9682ff1e140dd8ad682fb1624014416d880605b20bbc603015905ce20780f080631bc401840998fb235948518a730c0a2534310809882db03c49868439128639ac0a0c6d922ad0196238809a80670e3c019805b0266181401e816c80670e3c02d803327161024544860500e62a340998ab10c5e49dc2b880650136171423b8e67113221d435d84e680670e3c02d81330c0a01cc0a0803302db18a4317920113d105063028ab1071e016c099860514e644f4317912b24ee050463641678b8a026a04cc099072244f2039ca9302ce01cc4fb860b081203cc0338a73265a09c4845861f227901ce569932d14da29cc01481bf003e28dc1ba8255142e01cc5658127013617140f580b71126227442187f1186a372a039ca730052160c9968a6d037e078c0b38255003e026c0b6801d0ff601cc3068e8a82db29cc0148583265a29b40df801f146e0dd401d805b023a1724818875d072e104c306882b0f0a1e248968751053a042c5274167944e2afc12a8a17123627dc046932d14da059c0b64171800e06120b2d0f9011a20c473d881b036a0c0c161816482db246c4fb816d265a29b20b6c01f146e2b2c0938a7304aa285c55f808d005206fc0f787ed27de026a0b3ca4f003e28dc5398a230052449401d4165885652f20b1c5831cee1d4c74141598df603c2050c6f90c0602820a9c5a510a5053e2b68102829309841cd41418c0614d407081f9031504f6132809a813f187c04f412d88022f82054c0a925ed048671a8a8c80df29cc0144003800601ba089c0030445043e00189768213000c40941058006166a081c003108103fe0018ac481fb000c79340f580064cd2079c0031ed103c6001895081df000c82e40e3800639ba070c0031c21037e001919e81b7000c41040d78006242a065c003133503260018444817f000c34d40bd800634aa05cc0031a9d02ce0018d8e815f000c9bc40ad800644d2054c0031e2502860018e508107000c3a340778eae21ea039cae1146e27dc536929b142d01b64ee875713e101ae001814880cf000c3bb405b80d200ea02ac01f00d1014e05d8a4f10da2872023ca33023a27c2020cfc102ea16342d7403f81a20f3a01ec0031c3d00e635c809a805338d4014403380062a72016c3a91eb900a6057800300722b64019802d157a00a423986bb0ae62a441b38605125602e47148add03d21ca404081648073000c01986f712da00a2019ca91006600b4014807700725254077858e807300b4014860527fe071a019d32d152100b60198029005a2aac548402d800629ac0148039177a00b400f80691c3e285451a8375015e2b6435d9021222e0a740078adc807300a49748ad1007229348038a908073000c0148e1f142a007c51a80af0eae2a442048aab1e4e2b6456e86bb140500ce0018029153a4c4c56c402f8ae6026a014c0291c6a2a42014ca27015e38d40148ad90d76293400f8a3504aa28540198069007600e40178e35003e28d40148ad9142a27d49968a6b0346007456e4039803e28d413086bb13ea2af4239808d238100ce35d8373033e4dec88b829d106220ac56e875f119a210c38191950f0611cc209842b157a29ac1e28944805f38d40148ad9003e28d44fa8ac9015e11dc35d8a7904c2095450a40299c6a007c0148abd005e00ec019935b09f60a74244860700d21bd452680af27d62b44053816109423482019c01f1c6a00bc01d814f1066226c51a89f5023a2b248748ad0805f38d40148abd0dea007c51a8a4d06e627d404d802f070e2b240938ad125d21d5c2e281eb18a6224c12d9192805f)))) (q (q (ReplayFast.packedGroup 6 0x27c44f0837522fe40844f78bd100e502060bb8059003e0d9c71a806f053a00ec0348011010228cc5348a271e12089c418882b11ba1a6400b80e901d612249d840818c0603240bb8059003e0d9c71a806f053a00ec034801101be287c51381bf143a05841bc80ef0fd2224c0f790e9010228c40f6829b038e029c69040ef943e160c74388431cee17741f3860d09d20b0c9a0812b0f09037e14e81770c06007c03480cf144e28f40cf90e300e62f4453340cf80de160c064829d00223c241ba875d105620d43f1860d00e61e1c31580e92001016600f83671c6a038c037829d007601a400889fd13ae289c4ff837321ee20ac74388371086033c0bb8a011cf21cc40df8dcb142608341168e7723da01dc307863700b1033e71a801f06ce27f401d806901c6004451389ff21ee20ac421883706e6275c494806f06da02ac50780cf0c0202b45098a011802160c03b80211cf21d740df8dcb082e08b43078058819f38d400f89fd007601a40088a2713fe43dc419889b13ae28440389113026d01d61b38e35003e038c03c807080db028c6bf91e51a41004671a801f1236004408b8cb5019e01bc003932d0b02037c09389e113e2289c023816701f201b4077860d0c3a41f42268ef700ea06ac0ae8195021a16fc04184f9114103be00f80111236033c06f8127144e01b44f88167265a27841ba891d0252046c037825512c600fc08989ed082600bc032920326d622644498885108614742918e551f3213ac22c808503820b1c164814681bf007c008891b265a033c4ed8a1f144e03e406f81130826046206fc04700de183430e8cf520fa2a62067c0cf06da246c00889ef04aa045c0378007265a011c0d4907d0c3a041c3ec803f031e02ac4c540cf803e0044518891b13de09544b18117089e113465e83fd0826299c0378007144e10cc39893b1035206fc07c884919d622143068627007e1e042b892ad246e25d455c8999029e4b645d780a318dd024e003861d1dee42f4069406b9442005a023c0cf0186024a01fc0070c062f94313401383e2196451889a9146500463fd861f0c3a075430f8117144e00443008810802338d408b801f00de00444ed8527143a004c00b806b03ee00fc14e80450dfe18dc06f80472996287a023ce3513b601ac0238bb081bf38d41b88379143e3974023cf37246500fe71a89db00d6004c01d8047143a05843af80ef26ea287c1bc803e80d701bc71a860101be079201fc06f1c6a276c0778a1f037e09cc00b803b008e18040fb82f1268242246798a2f0352076c9ff40139c6a28744ed803b008e01bc2c1801301de2a947ec8a1f08264382009ce350c0201ac01d8047143a05843ab89db00de160c14e8013094a00fc0e881c7143e17041bc81bf1142259442288b30c1a0f9c2ee8c2f058613a45e4812b8e763f1a009ce35053a180403581f70076011c50e81610eae276c0378583145e045c30081d103f600e40e3802f0b822284452888110ea4b640f0846f02564d9c2d640119c6a045c00f803b008e01bc2c180550c02047429389dd00da05840b88073084207440fb813f0c7a004c14e803902160044415887125f6096c257903d08de27b4017809a827f18042108c871c6a149c0378017027e27b40d884ef03ce1d7c0778e1726ea27841658d1a83cf38d4300801f053a01140fd8011085a34e20b8ce350076047429389dd06e601b400f806f008e01540f388391802104c0f581f7033e4dec14e883110561d7c0778aa511ba210c4f08171002d07ae71a8d911a59079e1b98e350076011c2c18055105a23dc9bd863503ee225400b41199456046431681e70aee30bc0ed8ef7053a2f4c51981c71b05079e3168119145602544ed8079246e01bc08984330856287c0d48c6483af075c5174125943a049450f4119812a046451541d7807644b450e89fd13b6144c0468125143e4cbc2159183278e28cc79c816118b9049601d805500de276c0df83e3108e20ec49b8a32823344b450e806f13fa276c49887fb022628c4003842b086210cc2c08781143e06fc1bc8cf507c6083c424884b10361fbc45c902d0aa6079c51780791c1e13b40eb81ef0eca0b0c6938125023209ec181823b01aa0d6c0a341e78c064caa0ebd02d09d2160470787651fb23d9c14e8073064a1d547d341138f0a1fec0034095945601bc0508a2f01e2287c4ed81bf03ca1dc43008a31000e16040f387651a6207a414e8fc51a6228743aa80f1143e0de4003840703ae112c2098ef707c6211c47186310c6601cc93f8db9012a044a0f4c7d9236a04260848f7a83cf101c0788a1f09de4d2c45b88bb11ba213488f829d0fb2075c2258413085e0f8c50e41e581e2287c0df8a2f00d610843b280731466160c40f865281430284515409b89c6026a0f0c4e50135077e25d809a83bb134c04d41d388ea026a0e8c5c90135071e250809a838b1aec04d41bb8ba6164a0dbc5d30a1906c62e9850e8353174c0ee41a78ba60782014c503005106860e98028833717fc01440d18bf200a205fcbf5017d00fe378803e809703440254153a39a151a077c1df01dd04be22f815281d718f410940cd8c7a0852031c0eb00c500260668008825b1d7c4ae40ef937603ba078c401016e03c40398a2f0336005c5398029025a0a7419286ff21e2126c4728a3111721804512812e81e3) (q (ReplayFast.packedGroup 6 0x4f62053c6fd0e1609ec14e90f1002d025e06181cb22510246350809080fb06ec041406b803e015c20180b3010e056404b807300d628ac059840300ae021c0ac80a7012e01f403980331502290c0ce8479038a07c2053c80f08720502035c07d00ae062c345803b02da01ac51540979376014a035c26100d60044130812114861d5c0b092d706e6067c415829d106e0ed4552406b90da0a744dd812100d6290a048c605176e417c897408780ae1bc4011407d80ae4d4c50340578196021c201930f034206d43b083830e1a10e403e807300ae18d404892b0810f00f4043890f0efa10f421d807d0806181430e80a701a6025c6828203039e0fc41f780f50c3a034c04b86050efa1dfc3178a87020a512c19188fd24161b1c7da8f16814f021c03e843b087a243c89894910076007c07880330c3a18143be840301a6025c68282050406052c1f780a9014e065c1c440a780e600543638d291baa207c52381611575021e82c80cb010e007c078807d014e1e1c9b28033053a381c3c18e331f420392053c07d00e6015c31a801f01e21bf405880a7034102c603e807300ae021c37e801f01e2100c058819b00ce0c5465d40b18c6a029e5218a8129660482043c07d00e6015c31a840307ee0fcc0da81a10e7e021c88e878501231e0c30686fd1ad22a02043c40307e61cfc1fb81cb0412430a02bc057002d02062b481b680fb100c374405380a60a740398633003e006400a807d00de4cb45138a33143e28740a18583038e0de47588f49013a3d3c00e8a3080fb01cc14e80530032095400a807d04c218cc037932d144e284c07d81430b06071c7588f49013a060400e818680fb18cc008907311e6231c468883500de4cb453491ed02a1014e14e80730d6a289c12a801f053a014c48d80790022006412a891b00b2000414e8073003e01f4363881f1446330464e4053802201cc00f825500fa02045138255003e01cc008805321ee20c4466881f1e75020612a80730c6600440998033010202ec4ff89dd01d6024404384b281030954319801106e61d54341826100de207c8db8a1280fb18cc507807d145e029c099868306e6291a038c0070f0501661ce801981be38d406780f9019202c400f825500b2006401d8069002201bc8c1912d010203ec418882b11ba20dc421810108261cc40388c0114d1040600b87870f121bf414e863721e2040436840df81be03e602c86e6819f016437380ce81df160c08540eb93fe023452340cf80b218b406482550ae201647ec80192306289c0588e350076007c00880cf01d601bc01d8069143a28f452580810b0603a441540eb8022007c71a803b04aa03240588a270032460c02c8fd90ae2033c0378fed00d2037c0408831105603ac02781ad01f103ae91b8571007639ec00081bf17722994176818c81bf0064064825500b238d400f8a9903ad033e14e806900e60054029817b103e464446788d1110e20d429190f900f1032602c890e8163095402c8019003e38d401d8069019202c400b89d7003e276c0678a2713b9033e4f6801121ee20c441588dd108601bc8c184ef13c2447c1658feb053902c600f89db00d2004451389dd21ee20ac0378fd90161032671a80590076007c03489db0022289c4ee90f7105630bc0378a75016303ac14e40ad8d320a72055d1330539029e13090fd029101ae037858306e643dc3ab882b106e3fa43ca8c01053a18d4035409180e602ec4798a3c810303ec1cb40758bd204f202cc0590032113440483fd082608cc71a803b003e01a4037842f024a03ec024882b106e210c0388c0114d21cc44f8407193ba1cc451e405980320244226404f820e2802024c0111e1243dc5138a3c808b00ec034815505ad006600c836d0fb23bdc058878880330d9402c877100321bc4022907d0c422ab200cc05906da0d9c03880ab219641ec0a980190092013c0e58bed000e0662038ce35053a0d9401d8071204a03ba027c06f009e10ac0d34071944e01bc71a829d06ce007c01d8069002201c44fe89ff0eaa43dc50980df105501c60f18a2700de38d414e8367003e00ec034801100e21d4403a810d0b0602040468a4721ee029c415408183c6004471a8367144e01c40038075021a007c02c877100de0a7401d806900020b44a3890cf148e014c37781fb010101d600f803b00d201e450e8a3300020584541407183c6289c71a8367003e00ec034807100f228745199375219d01c60f1810d06ce38d400f805900de0a741b2803b00d20044513937500e202340008bb905a20a848af807500a61bbc040c1c7002e06c42778c9e80eb43dc0b0882b18be315433c91ec80e301bc2c18a4703a2064202cce35053a0db41b3803b003e038c02c8081015603bc0898075015a180403883a7011a438c5138a46815b01d402c80811c6a00ec14e80e301de044c1b3836d0156007c0348011015a033c532808d144e00040b58a8280eb020471a803b01c60d9c1b680ab06ca007c034801100ea01e45138601000228740648bb928e2324c15089148227038c71a801f1466043671a8a2714960d9c71a8359007603e455d816514d1041e0468a6481f301bc0df81371cf503be00f806f00d200444ed8a2713ba43dc41580eb93e21d5400f89db00d2037e2c180a783a2042a040c0591c6a038c14e801f007601a40bb808113b6) (ReplayFast.packedGroup 6 0xfac16181090dd900d600083db003e01bc01a80530e062a948998ce5082628cc3068a1d0b0633ac0df819313b500d6008806f003e000454289db00f2002c0df81ef14661fa42c18e8708da1762006c01f1456013400083db0092006c359800c80371bbc31e806f248630b408a83c702b611aa006c001009a0034782882b108620c43cc8a07129e18140248a810082009c377863d00de078c1ba83db005e1c941ae835b003611bc0e98065010203342579345033a0bec08a827d1d962ef47cc8a55006a04e40f98413292a3fb40ba806d215a1f6a00dc82b108620c444286ef0c7a0f6c291851d05f6022c27484eb09da0f9c4c286eb0bc608ec693400d80020f6c016829d140e253c302804915020104377806f06ea096c12f825d095e490c23786b3005e0a6441888491e12045c00d8a43001a1c9447788810a46147404282fd09d613b41f38f99082a178a006c299116e212412e825f00de00041ba835d06b60be417f83e70a4607040e1888321ea235c090800d1c0a183c2f1404980020dd41ed8048809b00041ba83db003e1044013804980e600b414e9021140d009e021805e800301bc0248001265a01ec02b89e515020484059806b0b06025c00b84ef0dba290c1b980c9053a1f640db80030d16062c01d81791a45000e0908583033a00bc05c8065269d00060278057140e01240f1800100061dcc21c91572146013c03d8027116a22dc465881b110a2374540808d014e031402687230a3e4b64277846f002e297c14e8081286a01ca040c81b031a12bc16193c2809b023402481e300061dcc21c92af0ec23e0c181825b04c20b0c03992ed28ba01347b38be280f7013c02e4027809e2a04024800108724abc30681e300061dcc3b0820922ae428c1c181330756013c02b808d0242253c73b8e05180e06d40dc81bd09d613b400b83fb04f6297c16180d5053a02bc013807b060a0d6c40c813b105e0e6c1ca812306ee047a03dc08d06062064417839b023a01ec01d402784be098412e811f00e62144814841d038e326a000c04f003e28ac0278a4300ae012402780770076078c54081210b0601ec503808d004e18041bd8ab1125e000474e81350d9a028c14e80812402034a040c43b015209ec1aa80811272005a054c43b0f0e037430682e91d6a005a051c75f0fb21c2c069843b0f05009e0278a8100ae01dc01d807b140e0234090858306e6078c01380730016005c27780c9053a1f6436081b7183a329c388871f0e3a32a46458c3d1949002e003801f0c7a1bbc814800a80f7045c09380a3033901de1b9805521f220ac0908837113e160c3ab8c0102c201dc3ca833f048a07440d285bf01de08ac116860f0221013e996804980f601bc53280571402007c50f80a913c2013c0558883105e012452b40ab805e4b6428f846f103e13a42778073002e3d9c25791cf130902a602b819314ad01ee0378a6500ae280400f813300d200ec52b801114d2288c017858314ce01942cf8899110a4b6448d89e080af01ec068905900ae005c05480bf003e03c42008a81024201bc484858309de1bdc039863514860dcc3ab94b31fba032437e860d015502a6037801701521bdc0398a8109de18d405d86fd0d9e067447284790936221c38e937c817718d4003878101be4ec430688b5270a232c0ce8711294902a602b80bf003e03c4200801700ce0364277819d0176039447280eb0dfa037c45a8897015103ae277910b21e201cc060c0c10539039600f80f100ae02fc2008067017603640ce889b015102ee05d8bd681bf001c3c093b126a1036605d8a4680f7007c37980d101e2100403d80b100cd034612a8a56819f180408b811d031200ec23780890a3a0b840a640a38c0250549008975036500d605180cf181e00d46e740cf83be07746084027871e281ca71819d04c211e41cc872f1066226c01340bb8c0602ea065c17f002d028e6e88c130146375a012c7532531006e3b0806f086e18f425780c5018e0f1c12b86eb1a4e006c01281990d2502e60ce8bf100ca1662038c06f0b060a740088053150a01c4031c51300c501c60df808d01d21fa40f740418dfa0f6c02080cb053a1f643af9249003e040c94240418dfa0f6c02080170dfe0a7489993650fb24c643af801f0f72040c94740418a2601bc37e83db003e26143778a55025a0a7428986fd07b61bfc00b89850dde488c065804300ce1044038802f008101c63b091570f02179c05c4041824201bc52a8a4300e2062c5de81c7007605846eb8d2102b65254020407180e2001c221809f0f01032e37e86ff002e488c161898509d2144c0379249150a032c031c019144600bc01c80628197144c0df87171b96212442588851172147c2ee8583026d030e02981db13e501ae34a806a8177007c51580d1003e001c1b980c300e6010c00b8a81033a13bc2c080c901760a72064c63724ca447a05dc60529c62a044f2877128ba18ec06092cb02be02ea061ca8101a206742c0801f0c0a11e405894e3002e07149c04003817e000a058c01f008601cc302877115021804068800729c606742c0847914f622644668f3b01b20a741308d5d14be281c17181e8808718040588771003e18f4302800702be2794a718a8114ae010c81480bb9dea281a058c01f1456181430080d115122a042c089e5024e03a444980a980ca))) (q (ReplayFast.packedGroup 6 0x362c5860703b22ac43148f370c3a4c84486400b8006002400086070b5625c4605813500de076455886291c121b3404f861d26420fea003c001000e000c9ad80c30005001e001800117a2014a000c0030002180c01f80470c3a24442189062800b000c03380f30dea0042000c001001601741c7819d13ca538c0028a070006001c03780fd0de21604208812102ce303444c8893113a226c46c889f106a00340998a4306e61d5c47a83990c62096c1308073095e199ca2e846f0d660a7400c81c70e2e17041d88684801b51ac0a483970e4e290c039837108724ac431e80830c1a0a32002c00505ee00044f2819d00ba002c001800700de03f40c28e36800b067402e800b0266290c1b9800300de07340028581053a050c03986330d6a0274758400b8002007c0018017033a279451594e3001a01bc090800b00262fc4606401380de160400f8a2b113a226c41a88f5148604cca028a5712fa05ba005c72d0c6a18dc039829d0dea059c9c88c528003000c0048a57000e0004099800b0de21be437a801700ba01cc0bf8a068017007c5158009000204cc0058f05106220cc46e889b033a00f40378a0717e2480c2378031002e0264056400b833a096c1ba8001026605cc0378a070b0204845f8826100e6517414e8753001611bc00d4009810e02ca000c00907b602cc04380008013067402e800d000e000c52b80fb007a01bc5218a070b0204845f8875700261bd4010800900365174237829d0032071c2b88a8b1811002600181ff0eae01bc2c0803d04fa09ac0118017005a18f483384b9053a04c40e38025185a033400480f7114622d2012c4e908de14b493e81b51cb1008e011829d0d8218ec1f68061262e04c415281b2804700e4047402180061bd452181210eae01bc2c0803d140e03ec65f8117001611bc00d825b1e0a20c441588dd1d0e50a4318866500421b0414e402180061a640048016803719ac25786310c76005c3e08bf90539002e2cc88991126227443a889f106a3c1412d945d053a071c005807f0b79004e1c78073006609840e2809d0025002602586f1022a0acc27480291fb618343c2800908863f3c0d540199cca21cc005400d803200340904011819601ca006c01f001a000c4f985790c0618a430f803b002210240494011800600f4008805501c20672008c0db0045003665a80448017071c01c809a8007000c12a8003001604840008017001a01cc00f8a81145601bc27786350b060044a5993850d9e290c30688e111ce1d843c2882f109a006c6f389e48037104c000840f0c0a00cc5e3401180de005c37e86ff0e2e0a74899860d103e0722006ca810f26005c060800100de18dc37f89e51bce0482001c00b001a281c00b800100ba0f6c0378a8109de000c02882cb06ea04842c18025053a1d7c3ec8e17036e36f2001c00100de0f6c5408011177a000a008c37513ca4224090400d8016005c00083db003e003400d813300de00444fe8a2f143a28cc1bc81932112276a008c01f00d200ec099801100de005c00083db0326288c0108a0f1426275c50884ef037e01940b3927c8043000400b8035005e008447388e50fe2221c36f937d00ca27ba01ac9ed15762ae40df81671a0e359a00dc00d0016006a010c01709de000416583db0d32384c14e86fd0ebe4a143608e1725521c446e0401b8002007c00b806f0022006c1658021145e00d44ed80790dbe1fb440d88dd06061c64709403580020f6c0c9402180020b2c008806f07b60dd478483eb106220ac20988dd10861a641f3829d037e4d9437e8e13032627b200dc01100de000400f89fd141e24a40208f0909de20c4415802111ba3a1c4eb86cf0812181439585d70bba18340da8090801b00041ed801f0016005c03986fb001a01bc008805301c61f643af81b71c2e060c277801b13fa24a401089d680370b2c6de400d80a6002c00083db0ebe385c00f805b02661bec039801700de00440718a2300b24ec424880b5038a4e040768a11034627ba005c00d0016006c037801f00d200ec099800107b600d45118053000e1f641ee81e8806b01cc03783db140e00b414e805d06ea098460d8a8c804f0dd4220401b803e002c039806f001a04cc000810f012a0dd412a81cd009a279414e8775037e015a005c00d00161bbc31e806f003e01a401d813300020f6c013804704aa038c51181a9141e284402c89d7000e006c032815f1319009e31e806f003e01a401d813300020f6c0218a071d5a006c0448ea7156224bc74e827a8037007c00380bd1cc6055c03e400b8dde01bc00f800d00d200ec099800107b60bdc511800703d20a740058a81004e1044544801b00ca2a34359802f038e059c661809a8017003400f800107b604cc377806f00d200ec17b8a23000e07a414e863d006a011c00880e3035201640af800b07c204dc03881c7131627b2006c049001a00041ed804f07520732027c00d021e007c04a829d001a01bc024800106ea01343ba8d91037e013c03980578c6601bc0908a2502c5013e073819d15020484017858301d220ac43f80cf1e11013605880fe80930954006c00d006a00040088f09105620cc3f78049053a014c5138a8500de00040278063009a03a42c18a12809f27b40d68aba809b004403786df00c50126008806f07b6007c3af87030fb22a943218ce50826) (q (ReplayFast.packedGroup 4 0x1414e8009038e0482004c003001600f40038121001a01cc00f800300160284004800500021b1c00a86070df2215c14e875306ea18cc00389e500de160c0df8f491ade1bf40d48221215d0036004800714ad002e003800914ae002c002829d00e600440038a0706ea000413080270d0615f408b9232800b0014006803d0005003603980090006003c00b800b000a1d7c019809901f600340bf8f07222d00360038a06800b001400180010c0e07644b887d915621d7c385917101a61ac49b2400b800e0172002c01f000e0024005841100a21d7c00080030c0e007c0038a2b140e001452b400b803e000c050800b000e00ec001806f016e364403b802b1485002e0018007075207340074009800e002c028800300120004303801f001a0a74363801503f600440e38dda8023001c090400d801a10f485f400d8006028c06281688017000c000860701ae000c000801d00e6002c3af829d0c66000400180150ea21cf40038607002e16a423787290242231c0e388d30dfe1a02005c00100060074000800b000600243038011178a122c0ec8629013e0032008c00100161d1400180090c0e0514097801315623cdc1fa801108760062008c58b0c0e031c05281f500224ab403a40198002000c0ec80d28027162c0be8773104a00dc008c569035d) (ReplayFast.packedGroup 0 0x1c6a000c0008bd1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40188 : (runProg 6 (evenMask 217) (s40188,get4 s40188 0) p40188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h56 h64 h69 h80 h84 h92 h100 h107 h108 h112 h120 h127
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40188 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z701 u80 80),(R Z5233 u60 60),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1535 126),(R Z6819 u92 92),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7828 u108 108),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z909,(R (R Z5606 u32 32) u60 60),Z909,Z909⟩,⟨Z1738,(R Z6961 u92 92),Z1738,Z1738⟩,Z2634⟩,⟨⟨Z410,Z3854,Z410,Z410⟩,⟨(R (R Z1098 u30 30) u54 54),Z6022,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1903,(R (R Z7192 u80 80) u92 92),Z1903,Z1903⟩,(R Z2851 u63 63)⟩,⟨⟨Z548,Z4695,Z548,Z548⟩,⟨(R u121 Z1271 121),Z6570,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),(R (R (R Z7449 u80 80) u92 92) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z746 71),(R (R Z5340 u32 32) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1578 u32 32) u63 63),Z6864,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,(R u127 Z2441 127)⟩,⟨⟨Z292,Z3718,Z292,Z292⟩,⟨Z969,(R Z5668 u100 100),Z969,Z969⟩,⟨Z1773,Z7017,Z1773,Z1773⟩,Z2657⟩,⟨⟨Z456,(R Z4202 u32 32),Z456,Z456⟩,⟨Z1121,(R Z6174 u80 80),Z1121,Z1121⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7250 u92 92),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u56 Z2897 56)⟩,⟨⟨Z565,(R Z4782 u60 60),Z565,Z565⟩,⟨(R Z1336 u92 92),Z6682,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7589 u92 92),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3586,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),(R Z5435 u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1598 127),Z6894,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u121 Z2542 121)⟩,⟨⟨(R u71 Z319 71),Z3756,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5745 u60 60),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1822,Z7061,Z1822,Z1822⟩,(R u84 Z2696 84)⟩,⟨⟨Z479,(R Z4415 u60 60),Z479,Z479⟩,⟨(R u7 Z1148 7),Z6374,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1974,Z7285,Z1974,Z1974⟩,(R u121 Z2961 121)⟩,⟨⟨Z615,(R Z4857 u60 60),Z615,Z615⟩,⟨Z1385,Z6741,Z1385,Z1385⟩,⟨Z2213,Z7676,Z2213,Z2213⟩,Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3637,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,(R Z5528 u100 100),Z882,Z882⟩,⟨(R u65 Z1695 65),(R Z6913 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2602⟩,⟨⟨(R u7 Z340 7),Z3805,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1056,(R Z5858 u60 60),Z1056,Z1056⟩,⟨Z1838,Z7138,Z1838,Z1838⟩,Z2761⟩,⟨⟨Z503,Z4515,Z503,Z503⟩,⟨(R u84 Z1209 84),(R Z6478 u108 108),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2012 71),(R Z7349 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z651 u69 69),(R Z4977 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6767,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2323,(R (R Z7764 u92 92) u108 108),Z2323,Z2323⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3503,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z707 7),(R Z5248 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1542 126),Z6832,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2393 126)⟩,⟨⟨Z265,Z3679,Z265,Z265⟩,⟨(R Z938 u20 20),(R (R Z5615 u32 32) u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1755,Z6980,Z1755,Z1755⟩,Z2642⟩,⟨⟨(R u65 Z422 65),Z3875,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1103,(R Z6062 u92 92),Z1103,Z1103⟩,⟨(R Z1919 u69 69),Z7203,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u127 Z2866 127)⟩,⟨⟨Z552,Z4734,Z552,Z552⟩,⟨(R u121 Z1279 121),Z6610,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R (R Z7484 u80 80) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z754 u80 80),(R Z5348 u32 32),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1582,Z6876,Z1582,Z1582⟩,(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128)⟩,⟨⟨(R Z296 u69 69),Z3727,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1002 84),(R (R Z5676 u100 100) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1788,Z7026,Z1788,Z1788⟩,Z2661⟩,⟨⟨Z460,(R Z4245 u60 60),Z460,Z460⟩,⟨Z1126,(R Z6234 u80 80),Z1126,Z1126⟩,⟨Z1954,(R Z7255 u92 92),Z1954,Z1954⟩,(R u57 Z2941 57)⟩,⟨⟨Z574,(R Z4800 u32 32),Z574,Z574⟩,⟨(R Z1340 u92 92),Z6702,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2183 u108 108),(R (R Z7593 u92 92) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R Z5471 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z6898,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u71 Z328 71),Z3776,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1028,(R Z5766 u60 60),Z1028,Z1028⟩,⟨Z1826,(R Z7073 u80 80),Z1826,Z1826⟩,Z2719⟩,⟨⟨Z483,(R Z4447 u32 32),Z483,Z483⟩,⟨(R u71 Z1163 71),Z6406,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R Z7300 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z625,(R (R Z4874 u60 60) u107 107),Z625,Z625⟩,⟨(R Z1389 u92 92),Z6748,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2251,(R Z7729 u108 108),Z2251,Z2251⟩,Z3417⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3645,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z892 84),(R (R Z5557 u60 60) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),(R Z6922 u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2610⟩,⟨⟨(R u7 Z344 7),Z3818,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1064,(R Z5970 u80 80),Z1064,Z1064⟩,⟨Z1871,Z7156,Z1871,Z1871⟩,(R Z2769 u125 125)⟩,⟨⟨Z518,(R Z4547 u60 60),Z518,Z518⟩,⟨(R u84 Z1220 84),Z6506,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2019 71),(R Z7366 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3123 u92 92) u108 108) u128 128)⟩,⟨⟨Z657,(R Z4996 u100 100),Z657,Z657⟩,⟨(R Z1473 u61 61),Z6772,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2334,(R Z7799 u108 108),Z2334,Z2334⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z716 7),(R Z5275 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1547,(R Z6841 u92 92),Z1547,Z1547⟩,(R Z2423 u48 48)⟩,⟨⟨Z269,Z3696,Z269,Z269⟩,⟨Z943,(R (R Z5630 u32 32) u60 60),Z943,Z943⟩,⟨(R Z1759 u100 100),Z6990,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2646⟩,⟨⟨(R u65 Z430 65),(R Z3997 u32 32),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1108,Z6094,Z1108,Z1108⟩,⟨(R Z1923 u69 69),Z7213,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u64 (R u56 Z2883 56) 64)⟩,⟨⟨Z556,(R Z4739 u100 100),Z556,Z556⟩,⟨Z1290,Z6634,Z1290,Z1290⟩,⟨(R u121 Z2128 121),Z7510,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3568,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z780 u48 48),(R Z5380 u60 60),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u127 Z1588 127),(R Z6886 u80 80),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2507⟩,⟨⟨(R u7 Z305 7),Z3733,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1009 84),(R (R Z5696 u60 60) u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7043 u92 92),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2665⟩,⟨⟨Z467,(R Z4305 u60 60),Z467,Z467⟩,⟨(R u7 Z1132 7),(R Z6302 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1962,Z7263,Z1962,Z1962⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),(R (R Z4829 u32 32) u107 107),(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,⟨Z1349,(R Z6716 u80 80),Z1349,Z1349⟩,⟨(R Z2188 u108 108),Z7599,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3609,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),(R Z5501 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R Z6902 u80 80),Z1659,Z1659⟩,Z2576⟩,⟨⟨(R u71 Z332 71),Z3783,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1044,(R (R Z5794 u60 60) u107 107),Z1044,Z1044⟩,⟨Z1830,(R Z7097 u92 92),Z1830,Z1830⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z487,(R (R Z4462 u32 32) u60 60),Z487,Z487⟩,⟨(R u71 Z1171 71),Z6430,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R Z7316 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3018⟩,⟨⟨Z632,(R Z4892 u60 60),Z632,Z632⟩,⟨Z1393,Z6753,Z1393,Z1393⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z7743 u92 92),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3425⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3652,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z899,(R Z5582 u60 60),Z899,Z899⟩,⟨Z1723,(R Z6928 u108 108),Z1723,Z1723⟩,Z2619⟩,⟨⟨(R u71 Z366 71),Z3829,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1073 u69 69),Z5986,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1893,Z7175,Z1893,Z1893⟩,(R u126 Z2806 126)⟩,⟨⟨Z525,(R Z4603 u107 107),Z525,Z525⟩,⟨Z1235,Z6530,Z1235,Z1235⟩,⟨Z2030,Z7382,Z2030,Z2030⟩,(R u126 Z3207 126)⟩,⟨⟨Z683,(R (R Z5027 u60 60) u107 107),Z683,Z683⟩,⟨Z1487,(R (R Z6783 u80 80) u92 92),Z1487,Z1487⟩,⟨(R Z2344 u125 125),Z7807,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z723 7),(R Z5305 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1574 u32 32),Z6856,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u112 Z2429 112)⟩,⟨⟨Z288,Z3712,Z288,Z288⟩,⟨(R u84 Z948 84),(R Z5655 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1763,(R Z7000 u92 92),Z1763,Z1763⟩,Z2651⟩,⟨⟨Z447,(R Z4042 u60 60),Z447,Z447⟩,⟨Z1115,Z6138,Z1115,Z1115⟩,⟨Z1931,Z7227,Z1931,Z1931⟩,(R u64 (R u56 Z2887 56) 64)⟩,⟨⟨Z560,Z4745,Z560,Z560⟩,⟨(R (R Z1313 u30 30) u58 58),Z6654,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7527 u92 92) u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z784 u32 32) u48 48),(R Z5410 u60 60),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u127 Z1592 127),Z6890,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u57 Z2521 57)⟩,⟨⟨(R u7 Z314 7),Z3739,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5715 u60 60),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1817 u107 107),Z7050,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u56 Z2672 56)⟩,⟨⟨Z473,Z4351,Z473,Z473⟩,⟨(R u7 Z1141 7),(R Z6342 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1969,Z7272,Z1969,Z1969⟩,(R u121 Z2953 121)⟩,⟨⟨Z603,(R Z4839 u100 100),Z603,Z603⟩,⟨Z1378,Z6732,Z1378,Z1378⟩,⟨Z2200,(R Z7639 u108 108),Z2200,Z2200⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R Z5522 u100 100),Z859,Z859⟩,⟨(R u1 Z1678 1),Z6906,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R Z2586 u54 54) u58 58)⟩,⟨⟨(R u7 Z336 7),Z3789,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1050,(R Z5826 u60 60),Z1050,Z1050⟩,⟨Z1834,Z7116,Z1834,Z1834⟩,Z2749⟩,⟨⟨Z491,(R Z4473 u100 100),Z491,Z491⟩,⟨Z1182,(R Z6454 u92 92),Z1182,Z1182⟩,⟨(R u7 Z1996 7),Z7336,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z646 u69 69),(R Z4940 u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1419 u20 20) u32 32) u60 60),Z6762,(R (R (R Z1419 u20 20) u32 32) u60 60),(R (R (R Z1419 u20 20) u32 32) u60 60)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7750 u92 92) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3663,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z904 84),(R (R Z5590 u32 32) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1729,(R Z6939 u80 80),Z1729,Z1729⟩,Z2629⟩,⟨⟨Z387,Z3837,Z387,Z387⟩,⟨Z1077,Z6002,Z1077,Z1077⟩,⟨Z1898,Z7181,Z1898,Z1898⟩,(R u126 Z2818 126)⟩,⟨⟨(R Z544 u107 107),(R Z4641 u60 60),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u57 Z1248 57),(R Z6550 u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2071 112),(R (R Z7413 u80 80) u92 92),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u127 Z3254 127)⟩,⟨⟨Z695,(R Z5049 u60 60),Z695,Z695⟩,⟨(R Z1498 u125 125),Z6795,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7815,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z702 u80 80),(R Z5237 u32 32),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1536 126),Z6822,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7844 u108 108),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩⟩,⟨⟨Z262,Z3674,Z262,Z262⟩,⟨Z910,(R (R Z5608 u32 32) u107 107),Z910,Z910⟩,⟨Z1743,Z6974,Z1743,Z1743⟩,Z2635⟩,⟨⟨(R u65 Z415 65),Z3861,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6026,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1905,(R Z7195 u80 80),Z1905,Z1905⟩,(R u127 Z2862 127)⟩,⟨⟨Z549,(R Z4702 u60 60),Z549,Z549⟩,⟨(R u121 Z1274 121),Z6594,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),(R Z7454 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z748 71),(R Z5342 u32 32),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1579 u63 63),(R Z6865 u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u127 Z2443 127)⟩,⟨⟨Z293,Z3719,Z293,Z293⟩,⟨(R u84 Z997 84),(R (R Z5670 u60 60) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1779,Z7020,Z1779,Z1779⟩,Z2658⟩,⟨⟨Z457,(R Z4207 u100 100),Z457,Z457⟩,⟨Z1123,(R Z6194 u92 92),Z1123,Z1123⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7251 u92 92),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u64 (R u56 Z2898 56) 64)⟩,⟨⟨Z566,(R Z4786 u32 32),Z566,Z566⟩,⟨(R Z1337 u92 92),Z6686,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2169,(R Z7590 u92 92),Z2169,Z2169⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z825 1),(R (R Z5441 u32 32) u60 60),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1600,Z6895,Z1600,Z1600⟩,(R u121 Z2544 121)⟩,⟨⟨(R u71 Z320 71),Z3757,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,(R Z5748 u60 60),Z1023,Z1023⟩,⟨Z1823,(R Z7064 u108 108),Z1823,Z1823⟩,(R u84 Z2701 84)⟩,⟨⟨Z480,(R Z4430 u32 32),Z480,Z480⟩,⟨(R u7 Z1149 7),Z6382,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1975,(R Z7288 u108 108),Z1975,Z1975⟩,(R u121 Z2962 121)⟩,⟨⟨Z618,Z4864,Z618,Z618⟩,⟨Z1386,Z6743,Z1386,Z1386⟩,⟨Z2214,(R Z7683 u108 108),Z2214,Z2214⟩,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3641,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z885 u20 20),(R (R Z5530 u60 60) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1698 65),Z6915,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2605⟩,⟨⟨(R u7 Z341 7),Z3806,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1058,(R Z5864 u60 60),Z1058,Z1058⟩,⟨Z1839,Z7150,Z1839,Z1839⟩,Z2764⟩,⟨⟨Z514,Z4523,Z514,Z514⟩,⟨Z1210,Z6486,Z1210,Z1210⟩,⟨(R u71 Z2013 71),(R Z7355 u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z652,(R (R Z4979 u32 32) u100 100),Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),Z6768,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2325,(R Z7768 u92 92),Z2325,Z2325⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z710 7),(R Z5253 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),Z6833,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 Z2394 126)⟩,⟨⟨Z266,Z3689,Z266,Z266⟩,⟨(R Z940 u20 20),(R (R Z5617 u32 32) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1756,Z6986,Z1756,Z1756⟩,Z2643⟩,⟨⟨(R u65 Z424 65),Z3881,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1104,Z6074,Z1104,Z1104⟩,⟨(R Z1920 u69 69),Z7204,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u127 Z2868 127)⟩,⟨⟨Z553,Z4735,Z553,Z553⟩,⟨(R u121 Z1280 121),(R Z6614 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),(R Z7491 u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3317⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3563,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z759,(R (R Z5350 u32 32) u60 60),Z759,Z759⟩,⟨(R u127 Z1583 127),(R Z6879 u108 108),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨⟨(R Z297 u69 69),Z3729,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1003 84),(R (R (R Z5678 u60 60) u100 100) u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1789,(R Z7032 u108 108),Z1789,Z1789⟩,Z2662⟩,⟨⟨Z461,(R Z4246 u60 60),Z461,Z461⟩,⟨Z1127,Z6262,Z1127,Z1127⟩,⟨Z1955,Z7258,Z1955,Z1955⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4811 u60 60),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1341,Z6710,Z1341,Z1341⟩,⟨(R Z2185 u108 108),(R Z7594 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),(R (R Z5479 u60 60) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6899,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 Z329 71),Z3778,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1032,(R Z5777 u60 60),Z1032,Z1032⟩,⟨Z1827,(R Z7074 u80 80),Z1827,Z1827⟩,Z2735⟩,⟨⟨Z484,(R Z4451 u32 32),Z484,Z484⟩,⟨(R u71 Z1165 71),(R Z6410 u92 92),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R (R Z7303 u80 80) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z628,Z4878,Z628,Z628⟩,⟨(R Z1390 u92 92),(R Z6749 u80 80),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2257,(R Z7735 u92 92),Z2257,Z2257⟩,Z3420⟩⟩,⟨⟨⟨Z163,Z3647,Z163,Z163⟩,⟨(R u84 Z894 84),(R Z5564 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),Z6923,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2611⟩,⟨⟨(R u71 Z361 71),Z3823,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1067,Z5974,Z1067,Z1067⟩,⟨Z1873,Z7158,Z1873,Z1873⟩,(R Z2770 u125 125)⟩,⟨⟨Z519,Z4571,Z519,Z519⟩,⟨Z1222,Z6514,Z1222,Z1222⟩,⟨(R u71 Z2021 71),Z7375,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3204 126)⟩,⟨⟨Z663,(R (R Z5000 u60 60) u100 100),Z663,Z663⟩,⟨Z1475,Z6773,Z1475,Z1475⟩,⟨Z2336,Z7801,Z2336,Z2336⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z719 7),(R (R Z5283 u60 60) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R Z6843 u92 92),Z1553,Z1553⟩,(R (R Z2425 u48 48) u63 63)⟩,⟨⟨Z270,Z3707,Z270,Z270⟩,⟨(R u84 Z944 84),(R (R Z5641 u32 32) u60 60),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1760 u100 100),(R Z6992 u92 92),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2647⟩,⟨⟨(R u65 Z431 65),(R Z3999 u32 32),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1110,Z6106,Z1110,Z1110⟩,⟨Z1924,(R Z7217 u92 92),Z1924,Z1924⟩,(R u56 Z2884 56)⟩,⟨⟨Z557,Z4741,Z557,Z557⟩,⟨Z1302,(R Z6638 u108 108),Z1302,Z1302⟩,⟨(R Z2131 u107 107),Z7515,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z781 u32 32) u48 48),(R (R Z5388 u60 60) u107 107),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R u127 Z1589 127),Z6887,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 Z306 7),Z3735,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1012 84),(R Z5698 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1814 u100 100),Z7046,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2666⟩,⟨⟨Z469,(R Z4307 u60 60),Z469,Z469⟩,⟨(R u7 Z1135 7),(R (R Z6310 u80 80) u92 92),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z7267,Z1963,Z1963⟩,(R u121 Z2949 121)⟩,⟨⟨(R (R (R Z598 u80 80) u92 92) u108 108),(R Z4833 u32 32),(R (R (R Z598 u80 80) u92 92) u108 108),(R (R (R Z598 u80 80) u92 92) u108 108)⟩,⟨Z1358,Z6723,Z1358,Z1358⟩,⟨Z2194,(R Z7601 u108 108),Z2194,Z2194⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3610,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),(R Z5504 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),Z6903,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2581 u54 54) u58 58)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3784,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1046,(R (R Z5805 u60 60) u107 107),Z1046,Z1046⟩,⟨Z1831,Z7107,Z1831,Z1831⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z488,(R (R Z4463 u32 32) u60 60),Z488,Z488⟩,⟨(R u71 Z1172 71),(R Z6434 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z7320,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z635,(R Z4896 u60 60),Z635,Z635⟩,⟨Z1397,(R Z6754 u92 92),Z1397,Z1397⟩,⟨Z2295,(R (R Z7744 u92 92) u108 108),Z2295,Z2295⟩,Z3427⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3653,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z901 84),(R (R Z5587 u32 32) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1724,Z6930,Z1724,Z1724⟩,Z2620⟩,⟨⟨(R u71 Z367 71),Z3830,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1074 u69 69),(R Z5990 u92 92),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1894,Z7176,Z1894,Z1894⟩,(R u126 Z2807 126)⟩,⟨⟨Z540,Z4627,Z540,Z540⟩,⟨(R u57 Z1239 57),(R Z6538 u92 92),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2042 56),Z7386,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 Z3208 126)⟩,⟨⟨Z684,Z5031,Z684,Z684⟩,⟨(R Z1495 u125 125),(R Z6786 u80 80),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2345 u125 125),(R Z7808 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z725 7),(R Z5308 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1575 u32 32) u63 63),Z6858,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,(R u127 (R u112 Z2430 112) 127)⟩,⟨⟨Z289,Z3713,Z289,Z289⟩,⟨(R u84 Z950 84),(R (R Z5661 u60 60) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1764 u100 100),Z7002,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2652⟩,⟨⟨Z450,Z4103,Z450,Z450⟩,⟨Z1116,Z6142,Z1116,Z1116⟩,⟨Z1937,Z7232,Z1937,Z1937⟩,(R u56 Z2888 56)⟩,⟨⟨Z561,Z4747,Z561,Z561⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6658 u108 108),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7568 u92 92),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z811,(R Z5413 u60 60),Z811,Z811⟩,⟨(R u127 Z1594 127),(R Z6891 u92 92),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2535 121)⟩,⟨⟨(R u7 Z315 7),Z3741,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1019 84),(R (R Z5723 u60 60) u107 107),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1819,(R Z7058 u92 92),Z1819,Z1819⟩,(R u56 Z2678 56)⟩,⟨⟨Z476,(R Z4363 u60 60),Z476,Z476⟩,⟨(R u7 Z1143 7),Z6358,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1971,(R Z7274 u108 108),Z1971,Z1971⟩,(R u121 Z2955 121)⟩,⟨⟨Z605,(R Z4843 u100 100),Z605,Z605⟩,⟨Z1379,(R Z6733 u80 80),Z1379,Z1379⟩,⟨Z2207,Z7641,Z2207,Z2207⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3632,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,(R Z5524 u100 100),Z864,Z864⟩,⟨(R u65 Z1689 65),(R Z6907 u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2589⟩,⟨⟨(R u7 Z337 7),Z3800,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1051,(R Z5830 u60 60),Z1051,Z1051⟩,⟨Z1835,Z7117,Z1835,Z1835⟩,Z2755⟩,⟨⟨Z492,(R Z4495 u100 100),Z492,Z492⟩,⟨(R u56 Z1186 56),Z6462,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u7 Z1997 7),(R Z7339 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z647 u69 69),(R Z4950 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1447,Z6763,Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7752 u92 92),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3665,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z905 84),(R (R Z5592 u32 32) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1734,(R (R Z6942 u80 80) u108 108),Z1734,Z1734⟩,Z2630⟩,⟨⟨(R u1 Z389 1),Z3839,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1079,Z6006,Z1079,Z1079⟩,⟨Z1899,(R Z7184 u108 108),Z1899,Z1899⟩,(R Z2821 u120 120)⟩,⟨⟨(R Z545 u107 107),(R Z4643 u60 60),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1265 121),(R (R Z6554 u92 92) u108 108),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7422 u80 80),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u127 Z3255 127)⟩,⟨⟨Z696,(R Z5052 u60 60),Z696,Z696⟩,⟨(R Z1499 u125 125),Z6807,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2380 126),Z7817,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z704 u80 80),(R Z5239 u32 32),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1539 126),(R Z6825 u108 108),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u126 (R u112 Z2390 112) 126)⟩,⟨⟨Z263,Z3675,Z263,Z263⟩,⟨Z915,(R Z5609 u32 32),Z915,Z915⟩,⟨Z1744,Z6976,Z1744,Z1744⟩,Z2638⟩,⟨⟨(R u65 Z418 65),Z3866,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6030,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1909,(R (R Z7198 u80 80) u108 108),Z1909,Z1909⟩,Z2863⟩,⟨⟨Z550,(R Z4703 u60 60),Z550,Z550⟩,⟨(R u121 Z1276 121),Z6602,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),(R Z7466 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z749 71),(R Z5344 u32 32),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1580,Z6867,Z1580,Z1580⟩,(R u112 Z2482 112)⟩,⟨⟨(R Z294 u69 69),Z3721,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z999 84),(R (R Z5672 u100 100) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1782,Z7022,Z1782,Z1782⟩,Z2659⟩,⟨⟨Z458,Z4223,Z458,Z458⟩,⟨Z1124,Z6202,Z1124,Z1124⟩,⟨Z1951,(R Z7252 u92 92),Z1951,Z1951⟩,(R u56 (R Z2901 u54 54) 56)⟩,⟨⟨Z569,(R Z4787 u100 100),Z569,Z569⟩,⟨(R Z1338 u92 92),(R Z6694 u108 108),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2171,(R Z7591 u92 92),Z2171,Z2171⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z827 1),(R (R Z5452 u60 60) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1634,Z6896,Z1634,Z1634⟩,(R u121 Z2547 121)⟩,⟨⟨(R u71 Z321 71),Z3763,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1024,(R Z5757 u107 107),Z1024,Z1024⟩,⟨Z1824,Z7065,Z1824,Z1824⟩,(R u84 Z2707 84)⟩,⟨⟨Z481,(R (R Z4434 u32 32) u107 107),Z481,Z481⟩,⟨(R u71 Z1158 71),(R Z6386 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1976,(R Z7298 u80 80),Z1976,Z1976⟩,(R u121 Z2963 121)⟩,⟨⟨Z620,(R Z4866 u60 60),Z620,Z620⟩,⟨Z1387,(R Z6744 u108 108),Z1387,Z1387⟩,⟨Z2244,(R (R Z7693 u92 92) u108 108),Z2244,Z2244⟩,Z3413⟩⟩,⟨⟨⟨Z141,Z3642,Z141,Z141⟩,⟨(R Z887 u20 20),(R Z5540 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1700 65),(R Z6917 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2607⟩,⟨⟨(R u7 Z342 7),Z3808,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1060,Z5954,Z1060,Z1060⟩,⟨Z1843,Z7152,Z1843,Z1843⟩,(R Z2766 u125 125)⟩,⟨⟨Z515,Z4531,Z515,Z515⟩,⟨(R u84 Z1213 84),(R Z6494 u92 92),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2016 71),(R (R Z7358 u92 92) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3120 u92 92) u108 108) u128 128)⟩,⟨⟨Z653,(R (R Z4989 u32 32) u60 60),Z653,Z653⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6769 u92 92),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2330,Z7774,Z2330,Z2330⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z713 7),(R (R Z5256 u60 60) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1545 126),(R Z6839 u92 92),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2401⟩,⟨⟨Z267,Z3690,Z267,Z267⟩,⟨(R Z941 u20 20),(R (R (R Z5623 u32 32) u60 60) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1757,Z6987,Z1757,Z1757⟩,Z2644⟩,⟨⟨(R u65 Z427 65),Z3955,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1105,Z6082,Z1105,Z1105⟩,⟨(R Z1921 u69 69),(R Z7205 u92 92),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u127 Z2869 127)⟩,⟨⟨Z554,Z4737,Z554,Z554⟩,⟨Z1282,Z6622,Z1282,Z1282⟩,⟨(R u121 Z2119 121),Z7505,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z769,(R (R Z5361 u60 60) u100 100),Z769,Z769⟩,⟨Z1584,Z6884,Z1584,Z1584⟩,(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128)⟩,⟨⟨(R Z298 u69 69),Z3730,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1006 84),(R Z5681 u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1790,Z7037,Z1790,Z1790⟩,Z2663⟩,⟨⟨Z462,(R Z4247 u60 60),Z462,Z462⟩,⟨Z1128,Z6286,Z1128,Z1128⟩,⟨Z1957,Z7259,Z1957,Z1957⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R (R Z595 u80 80) u92 92) u108 108),(R Z4824 u60 60),(R (R (R Z595 u80 80) u92 92) u108 108),(R (R (R Z595 u80 80) u92 92) u108 108)⟩,⟨Z1346,Z6713,Z1346,Z1346⟩,⟨(R Z2186 u108 108),(R Z7595 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),(R Z5486 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z6900,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,Z2556⟩,⟨⟨(R u71 Z330 71),Z3780,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1038,(R Z5781 u60 60),Z1038,Z1038⟩,⟨Z1828,(R Z7075 u80 80),Z1828,Z1828⟩,Z2738⟩,⟨⟨Z485,(R Z4454 u32 32),Z485,Z485⟩,⟨(R u71 Z1167 71),Z6418,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R Z7305 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z629,(R Z4881 u60 60),Z629,Z629⟩,⟨(R Z1391 u92 92),Z6751,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2264 u48 48),(R (R Z7737 u92 92) u108 108),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3422⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3649,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z895,(R Z5575 u60 60),Z895,Z895⟩,⟨Z1706,Z6924,Z1706,Z1706⟩,Z2612⟩,⟨⟨(R u71 Z363 71),Z3824,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1070 u69 69),Z5978,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1876,(R Z7168 u108 108),Z1876,Z1876⟩,(R Z2771 u125 125)⟩,⟨⟨Z520,Z4575,Z520,Z520⟩,⟨(R u84 Z1225 84),(R Z6518 u108 108),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2022 71),(R Z7379 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5010 u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1484,(R Z6775 u108 108),Z1484,Z1484⟩,⟨Z2339,Z7803,Z2339,Z2339⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3525,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z720 7),(R Z5290 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1564,(R (R Z6844 u92 92) u108 108),Z1564,Z1564⟩,(R (R Z2426 u48 48) u63 63)⟩,⟨⟨Z285,Z3708,Z285,Z285⟩,⟨(R u84 Z945 84),(R (R Z5645 u32 32) u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1761 u100 100),(R Z6994 u92 92),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2648⟩,⟨⟨Z436,(R Z4002 u100 100),Z436,Z436⟩,⟨Z1112,Z6122,Z1112,Z1112⟩,⟨Z1925,Z7221,Z1925,Z1925⟩,(R u56 Z2885 56)⟩,⟨⟨Z558,(R Z4742 u107 107),Z558,Z558⟩,⟨(R (R Z1310 u30 30) u58 58),Z6646,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2136,(R Z7518 u108 108),Z2136,Z2136⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z782 u32 32) u48 48),(R Z5395 u60 60),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1590,Z6888,Z1590,Z1590⟩,(R u57 Z2512 57)⟩,⟨⟨(R u7 Z309 7),Z3737,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1015 84),(R (R Z5700 u60 60) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7048,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u56 Z2667 56)⟩,⟨⟨Z470,(R Z4318 u32 32),Z470,Z470⟩,⟨(R u7 Z1137 7),(R Z6318 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1966,(R Z7268 u108 108),Z1966,Z1966⟩,(R u121 Z2951 121)⟩,⟨⟨Z599,(R (R Z4836 u32 32) u60 60),Z599,Z599⟩,⟨Z1364,Z6724,Z1364,Z1364⟩,⟨Z2196,Z7610,Z2196,Z2196⟩,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3611,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z5509 u32 32) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z6904,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2582 u54 54) u58 58)⟩,⟨⟨Z334,Z3786,Z334,Z334⟩,⟨Z1047,(R (R Z5809 u60 60) u107 107),Z1047,Z1047⟩,⟨Z1832,Z7111,Z1832,Z1832⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z489,(R Z4469 u100 100),Z489,Z489⟩,⟨(R u71 Z1174 71),Z6442,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R Z7322 u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z641,(R Z4899 u60 60),Z641,Z641⟩,⟨(R (R Z1415 u20 20) u32 32),Z6759,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2310,(R Z7746 u92 92),Z2310,Z2310⟩,Z3428⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3656,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z902 84),(R (R Z5588 u32 32) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1725,(R Z6937 u80 80),Z1725,Z1725⟩,Z2623⟩,⟨⟨(R u71 Z370 71),Z3833,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1075 u69 69),Z5994,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1895,(R Z7178 u92 92),Z1895,Z1895⟩,(R u126 Z2815 126)⟩,⟨⟨(R Z541 u107 107),Z4631,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u57 Z1242 57),(R Z6542 u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2052 u48 48),Z7390,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u126 Z3209 126)⟩,⟨⟨Z685,(R Z5034 u60 60),Z685,Z685⟩,⟨(R Z1496 u125 125),(R (R Z6789 u80 80) u108 108),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2346 u125 125),Z7810,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z742 71),(R Z5325 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1576 u32 32) u63 63),(R Z6859 u108 108),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,(R u127 (R u112 Z2435 112) 127)⟩,⟨⟨Z290,Z3715,Z290,Z290⟩,⟨(R u84 Z952 84),(R Z5664 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1765,Z7014,Z1765,Z1765⟩,Z2655⟩,⟨⟨Z452,(R Z4113 u60 60),Z452,Z452⟩,⟨Z1118,(R Z6154 u108 108),Z1118,Z1118⟩,⟨(R (R Z1945 u46 46) u54 54),Z7241,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u64 (R u56 Z2895 56) 64)⟩,⟨⟨Z563,(R Z4749 u60 60),Z563,Z563⟩,⟨Z1320,Z6666,Z1320,Z1320⟩,⟨(R Z2160 u58 58),(R Z7578 u92 92),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3583,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z814 1),(R Z5429 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1595 127),Z6892,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2538 121)⟩,⟨⟨(R u7 Z316 7),Z3752,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5730 u60 60),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1820,Z7059,Z1820,Z1820⟩,(R (R Z2690 u20 20) u60 60)⟩,⟨⟨Z477,Z4399,Z477,Z477⟩,⟨(R u7 Z1145 7),(R Z6362 u92 92),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1972,Z7276,Z1972,Z1972⟩,(R u121 Z2956 121)⟩,⟨⟨Z606,(R Z4845 u100 100),Z606,Z606⟩,⟨Z1381,(R Z6738 u92 92),Z1381,Z1381⟩,⟨Z2210,(R Z7646 u92 92),Z2210,Z2210⟩,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3633,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z869,(R Z5526 u100 100),Z869,Z869⟩,⟨(R u65 Z1692 65),Z6908,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2590⟩,⟨⟨(R u7 Z338 7),Z3801,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1053,(R Z5833 u60 60),Z1053,Z1053⟩,⟨Z1836,(R Z7132 u92 92),Z1836,Z1836⟩,Z2757⟩,⟨⟨Z493,(R Z4499 u100 100),Z493,Z493⟩,⟨(R u56 Z1198 56),Z6466,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u71 Z2007 71),Z7346,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z649 u69 69),(R Z4964 u60 60),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1461,(R Z6764 u80 80),Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7753 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3670,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z5593 u32 32) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1735,(R Z6955 u108 108),Z1735,Z1735⟩,Z2632⟩,⟨⟨(R u1 Z392 1),Z3840,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1082,Z6010,Z1082,Z1082⟩,⟨Z1900,Z7186,Z1900,Z1900⟩,Z2825⟩,⟨⟨Z546,Z4679,Z546,Z546⟩,⟨(R u121 Z1268 121),(R Z6562 u92 92),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,(R Z7428 u80 80),Z2083,Z2083⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z699 u80 80),(R Z5206 u60 60),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1530 126),(R Z6808 u92 92),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2382 126),(R Z7823 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z705,(R (R Z5245 u32 32) u60 60),Z705,Z705⟩,⟨(R u126 Z1541 126),Z6827,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2391 126)⟩,⟨⟨Z264,Z3677,Z264,Z264⟩,⟨Z917,(R Z5612 u32 32),Z917,Z917⟩,⟨Z1746,(R Z6978 u108 108),Z1746,Z1746⟩,Z2640⟩,⟨⟨(R u65 Z421 65),Z3868,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6054,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1914,Z7202,Z1914,Z1914⟩,(R u127 Z2865 127)⟩,⟨⟨Z551,(R Z4715 u60 60),Z551,Z551⟩,⟨(R u121 Z1277 121),Z6606,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),(R (R Z7470 u80 80) u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3548,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z751 71),(R Z5347 u32 32),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1581,(R Z6874 u108 108),Z1581,Z1581⟩,(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,⟨⟨(R Z295 u69 69),Z3725,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1000 84),(R (R Z5674 u100 100) u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1787,Z7025,Z1787,Z1787⟩,Z2660⟩,⟨⟨Z459,Z4231,Z459,Z459⟩,⟨Z1125,Z6226,Z1125,Z1125⟩,⟨Z1953,(R (R Z7253 u92 92) u108 108),Z1953,Z1953⟩,(R u57 Z2940 57)⟩,⟨⟨Z570,(R Z4797 u60 60),Z570,Z570⟩,⟨Z1339,(R Z6698 u108 108),Z1339,Z1339⟩,⟨Z2180,(R Z7592 u92 92),Z2180,Z2180⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z840 65),(R Z5462 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z6897 u108 108),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u71 Z322 71),Z3775,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1025,(R (R Z5759 u60 60) u107 107),Z1025,Z1025⟩,⟨Z1825,(R (R Z7072 u80 80) u92 92),Z1825,Z1825⟩,(R (R Z2713 u100 100) u120 120)⟩,⟨⟨Z482,(R Z4438 u32 32),Z482,Z482⟩,⟨(R u71 Z1161 71),Z6394,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,(R Z7299 u80 80),Z1977,Z1977⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z621,(R Z4872 u107 107),Z621,Z621⟩,⟨(R Z1388 u92 92),Z6746,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2246,Z7706,Z2246,Z2246⟩,Z3415⟩⟩,⟨⟨⟨Z156,Z3644,Z156,Z156⟩,⟨(R u84 Z891 84),(R Z5549 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),Z6920,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2608⟩,⟨⟨(R u7 Z343 7),Z3809,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1062,Z5962,Z1062,Z1062⟩,⟨Z1844,(R Z7154 u108 108),Z1844,Z1844⟩,(R Z2767 u125 125)⟩,⟨⟨Z517,Z4535,Z517,Z517⟩,⟨(R u84 Z1219 84),Z6502,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2018 71),Z7363,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨Z654,(R Z4992 u100 100),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),Z6770,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2332,Z7798,Z2332,Z2332⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z714 7),(R Z5266 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),(R Z6840 u92 92),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2412⟩,⟨⟨Z268,Z3691,Z268,Z268⟩,⟨(R Z942 u20 20),(R Z5628 u32 32),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1758,(R Z6988 u108 108),Z1758,Z1758⟩,Z2645⟩,⟨⟨(R u65 Z428 65),Z3990,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1107,(R Z6086 u108 108),Z1107,Z1107⟩,⟨(R Z1922 u69 69),Z7206,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R Z2874 u120 120)⟩,⟨⟨Z555,(R Z4738 u32 32),Z555,Z555⟩,⟨Z1288,Z6626,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z7508 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z779 u32 32),(R Z5371 u60 60),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u127 Z1586 127),Z6885,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128)⟩,⟨⟨(R u7 Z304 7),Z3732,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1008 84),(R (R Z5685 u60 60) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1791,(R Z7038 u80 80),Z1791,Z1791⟩,Z2664⟩,⟨⟨Z464,Z4295,Z464,Z464⟩,⟨Z1129,(R Z6298 u80 80),Z1129,Z1129⟩,⟨Z1960,(R Z7261 u108 108),Z1960,Z1960⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z4826 u32 32) u100 100),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1347,Z6715,Z1347,Z1347⟩,⟨Z2187,(R Z7596 u92 92),Z2187,Z2187⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3606,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),(R Z5497 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z6901,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,Z2560⟩,⟨⟨(R u71 Z331 71),Z3782,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1041,(R Z5784 u60 60),Z1041,Z1041⟩,⟨Z1829,(R (R Z7078 u80 80) u108 108),Z1829,Z1829⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z486,(R (R Z4461 u32 32) u60 60),Z486,Z486⟩,⟨(R u71 Z1169 71),Z6422,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z7313,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z631,Z4889,Z631,Z631⟩,⟨(R Z1392 u92 92),Z6752,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z7741 u92 92),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3424⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3651,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z897,(R Z5579 u60 60),Z897,Z897⟩,⟨Z1712,Z6925,Z1712,Z1712⟩,Z2613⟩,⟨⟨(R u71 Z364 71),Z3827,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1072 u69 69),Z5982,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1879,Z7172,Z1879,Z1879⟩,(R u126 Z2803 126)⟩,⟨⟨Z522,(R Z4583 u60 60),Z522,Z522⟩,⟨(R Z1232 u120 120),Z6526,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2023 71),Z7381,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5019 u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1485,Z6777,Z1485,Z1485⟩,⟨(R Z2342 u125 125),Z7806,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z722 7),(R Z5301 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1565,(R Z6847 u92 92),Z1565,Z1565⟩,(R Z2427 u63 63)⟩,⟨⟨Z287,Z3710,Z287,Z287⟩,⟨(R u84 Z947 84),(R (R Z5648 u32 32) u60 60),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1762 u100 100),(R (R Z6997 u92 92) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2649⟩,⟨⟨Z440,(R Z4041 u60 60),Z440,Z440⟩,⟨Z1114,(R Z6130 u92 92),Z1114,Z1114⟩,⟨Z1928,(R Z7223 u108 108),Z1928,Z1928⟩,(R u64 (R u56 Z2886 56) 64)⟩,⟨⟨Z559,Z4743,Z559,Z559⟩,⟨(R (R Z1311 u30 30) u58 58),Z6650,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2151,Z7520,Z2151,Z2151⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z783 u32 32) u48 48),(R Z5406 u60 60),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1591,Z6889,Z1591,Z1591⟩,(R u57 Z2518 57)⟩,⟨⟨(R u7 Z312 7),Z3738,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5703 u60 60) u100 100),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7049 u108 108),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2669⟩,⟨⟨Z472,Z4350,Z472,Z472⟩,⟨(R u7 Z1139 7),(R Z6322 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1968,Z7270,Z1968,Z1968⟩,(R u121 Z2952 121)⟩,⟨⟨Z602,(R Z4838 u100 100),Z602,Z602⟩,⟨Z1365,Z6731,Z1365,Z1365⟩,⟨Z2198,(R Z7628 u108 108),Z2198,Z2198⟩,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3613,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z5519 u32 32) u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z6905,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2585 u54 54) u58 58)⟩,⟨⟨(R u7 Z335 7),Z3787,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1049,(R (R Z5812 u60 60) u107 107),Z1049,Z1049⟩,⟨Z1833,Z7113,Z1833,Z1833⟩,Z2748⟩,⟨⟨Z490,(R Z4471 u100 100),Z490,Z490⟩,⟨(R u71 Z1175 71),Z6446,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),Z7325,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z644,(R Z4935 u60 60),Z644,Z644⟩,⟨(R (R Z1418 u20 20) u60 60),(R Z6760 u108 108),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7749 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3430⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3661,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z903 84),(R (R (R Z5589 u32 32) u100 100) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1726,(R Z6938 u80 80),Z1726,Z1726⟩,Z2626⟩,⟨⟨(R Z386 u80 80),Z3835,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1076,Z5998,Z1076,Z1076⟩,⟨Z1897,Z7179,Z1897,Z1897⟩,(R u126 Z2816 126)⟩,⟨⟨(R Z543 u107 107),Z4635,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u57 Z1244 57),(R Z6546 u92 92),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2058 112),(R Z7393 u108 108),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z686,(R Z5045 u60 60),Z686,Z686⟩,⟨(R Z1497 u125 125),Z6794,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2347 u125 125),(R Z7813 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z745 71),(R Z5338 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1577 u32 32) u63 63),Z6861,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,(R u127 (R u112 Z2437 112) 127)⟩,⟨⟨Z291,Z3716,Z291,Z291⟩,⟨Z958,(R Z5666 u100 100),Z958,Z958⟩,⟨Z1771,Z7016,Z1771,Z1771⟩,Z2656⟩,⟨⟨Z453,(R Z4115 u60 60),Z453,Z453⟩,⟨Z1119,Z6162,Z1119,Z1119⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7244 u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u64 (R u56 Z2896 56) 64)⟩,⟨⟨Z564,(R Z4772 u100 100),Z564,Z564⟩,⟨Z1322,(R Z6674 u108 108),Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7588 u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z817 1),(R Z5433 u32 32),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1597 127),Z6893,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u121 Z2541 121)⟩,⟨⟨(R u7 Z317 7),Z3754,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5741 u60 60),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1821,Z7060,Z1821,Z1821⟩,Z2694⟩,⟨⟨Z478,Z4403,Z478,Z478⟩,⟨(R u7 Z1146 7),Z6370,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1973,(R Z7283 u108 108),Z1973,Z1973⟩,(R u121 Z2957 121)⟩,⟨⟨Z609,(R (R Z4847 u60 60) u100 100),Z609,Z609⟩,⟨Z1384,Z6740,Z1384,Z1384⟩,⟨Z2212,Z7665,Z2212,Z2212⟩,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3635,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z881,(R Z5527 u100 100),Z881,Z881⟩,⟨(R u65 Z1694 65),Z6910,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2599⟩,⟨⟨(R u7 Z339 7),Z3803,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1054,(R Z5855 u60 60),Z1054,Z1054⟩,⟨Z1837,(R (R Z7133 u92 92) u108 108),Z1837,Z1837⟩,Z2758⟩,⟨⟨Z499,(R (R Z4505 u60 60) u100 100),Z499,Z499⟩,⟨(R (R Z1203 u20 20) u32 32),Z6474,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u71 Z2010 71),Z7347,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z650 u69 69),(R Z4967 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1464,Z6765,Z1464,Z1464⟩,⟨(R Z2321 u61 61),(R (R Z7759 u92 92) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3671,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z908,(R (R (R Z5596 u32 32) u60 60) u100 100),Z908,Z908⟩,⟨Z1736,Z6957,Z1736,Z1736⟩,Z2633⟩,⟨⟨(R u1 Z398 1),Z3841,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1088,(R Z6014 u108 108),Z1088,Z1088⟩,⟨Z1902,(R Z7190 u80 80),Z1902,Z1902⟩,(R u56 Z2826 56)⟩,⟨⟨Z547,(R Z4687 u60 60),Z547,Z547⟩,⟨(R u121 Z1270 121),(R Z6566 u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),(R (R Z7446 u80 80) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z700 u80 80),(R Z5220 u60 60),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1533 126),Z6818,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2384 126),Z7825,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40188 ok40188)
