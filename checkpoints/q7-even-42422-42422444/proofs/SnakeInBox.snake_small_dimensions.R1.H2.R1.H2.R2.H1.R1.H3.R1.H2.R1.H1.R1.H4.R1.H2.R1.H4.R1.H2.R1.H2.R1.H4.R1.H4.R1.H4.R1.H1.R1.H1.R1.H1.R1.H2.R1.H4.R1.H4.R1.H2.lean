import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s34512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 7453376426261984362564) (lf 90117)) (node (lf 12953329817) (lf 819738702179123224) (lf 12953329817) (lf 12953329817)) (node (lf 15503777987) (lf 8486484160886587736122) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394278) (lf 999900281473581064) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 684626317392527492) (lf 837753102903230488) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102266058326154) (lf 864791188308672552) (lf 102266058326154) (lf 102266058326154)) (node (lf 6376005711) (lf 981894677043822664) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 7231799298206673846292) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 900822189384204346) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957911) (lf 139646433263656) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023623) (lf 1008926170010091610) (lf 2023623) (lf 2023623)) (node (lf 3547567) (lf 8781505945485701529622) (lf 3547567) (lf 3547567))) (node (node (lf 12416393365) (lf 1117009265149542484) (lf 12416393365) (lf 12416393365)) (node (lf 105015911309471) (lf 8265042165009354391606) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321423) (lf 6272568599774962565128) (lf 15101321423) (lf 15101321423)) (node (lf 3473717) (lf 936856485639094340) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1138823) (lf 3162479) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 864774698050256920) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 7822320312737077985344) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 8191246156226359771144) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9887797105876965343236) (lf 102263909990440) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449600047) (lf 1035930175722176552) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 9372062992111659581512) (lf 16040714439) (lf 16040714439)) (node (lf 17114800375) (lf 6494001592850987663380) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161240211) (lf 900825487650652224) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 105559827677228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843353) (lf 1117015860944076896) (lf 1843353) (lf 1843353)) (node (lf 3260687) (lf 101166076919840) (lf 3260687) (lf 3260687))) (node (node (lf 120409073901723) (lf 1035951068658057312) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441187619047604256) (lf 954863183674900534) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 7305604282303086018568) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 7674728331454972461094) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 1116976278525280280) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399305) (lf 9150539929242110165056) (lf 14027399305) (lf 14027399305)) (node (lf 69826438291503) (lf 828743704692031500) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302673) (lf 100064886702124) (lf 1302673) (lf 1302673)) (node (lf 35737416605713) (lf 109958276907048) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206673) (lf 123152416637004) (lf 15101206673) (lf 15101206673)) (node (lf 16712130745) (lf 7305766418486741418004) (lf 16712130745) (lf 16712130745))) (node (node (lf 10256524826167014998022) (lf 1008916277022687304) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957843482) (lf 1035944469373550636) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51133398212635) (lf 666607519896076296) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277083) (lf 8560172043696106668064) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 126453166194790) (lf 2080595991) (lf 2080595991)) (node (lf 5570617411) (lf 9150620988537844842550) (lf 5570617411) (lf 5570617411)) (node (lf 6913024035) (lf 855774098281185288) (lf 6913024035) (lf 6913024035)) (node (lf 3195211) (lf 8560181056392919564330) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 57727112241161) (lf 1035911484024848408) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982089117834) (lf 981894675969966152) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040927409) (lf 882795696313892876) (lf 16040927409) (lf 16040927409))) (node (node (lf 3288473613) (lf 900819985864507399) (lf 3288473613) (lf 3288473613)) (node (lf 837769598262853778) (lf 1117009263874179112) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995510293) (lf 9371927890719907987540) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204310257855) (lf 101166076837910) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1261021641035644936) (lf 9060515916) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956063) (lf 1144050653250650156) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241869901) (lf 5534689829625983565832) (lf 6241869901) (lf 6241869901)) (node (lf 3162411) (lf 101166882258992) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627843104918) (lf 83569594925080) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 900822187169611834) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 8781397851398063046664) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473749) (lf 891820490707484740) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 8191291225207982391364) (lf 155659)) (node (lf 15101075617) (lf 7379535382582227583000) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453701) (lf 1008908577824047162) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 7305766411889671651336) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 900803498022609030) (lf 83571944030232) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 164929764409356) (lf 981884780365135912) (lf 164929764409356) (lf 164929764409356)) (node (lf 7449731147) (lf 8486511190180933402696) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 6493974571253223391252) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 981886982677020730) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 136347495776296) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005335) (lf 9371954915616207143002) (lf 14967005335) (lf 14967005335)) (node (lf 3227913) (lf 7674737329858134196246) (lf 3227913) (lf 3227913))) (node (node (lf 12416393353) (lf 1008926169741606919) (lf 12416393353) (lf 12416393353)) (node (lf 140200551833775) (lf 9371846809433940754486) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862815) (lf 7305586267904576503816) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408183) (lf 936857585150722118) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3309935) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 7822320290746845429784) (lf 15235113123) (lf 15235113123)) (node (lf 14027399367) (lf 9150485886046581620800) (lf 14027399367) (lf 14027399367)) (node (lf 16712016073) (lf 8191291192222633558024) (lf 16712016073) (lf 16712016073))) (node (node (lf 253969) (lf 9060319272) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 900825483422728232) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412365) (lf 1035944469373550668) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783975) (lf 7305658332095684329492) (lf 17114783975) (lf 17114783975))) (node (node (lf 46730922074117) (lf 1035933476740448320) (lf 46730922074117) (lf 46730922074117)) (node (lf 136902151184537) (lf 109957874253868) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101239497) (lf 1117015860944126048) (lf 15101239497) (lf 15101239497)) (node (lf 3227925) (lf 828753601639006240) (lf 3227925) (lf 3227925))) (node (node (lf 10403094669) (lf 1117015862219309152) (lf 10403094669) (lf 10403094669)) (node (lf 106115691323553) (lf 981884781036519478) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600452128) (lf 738678308946051080) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522881) (lf 828759099868315690) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553286) (lf 8486457120597125791768) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 981890278997311552) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 7453151215494289850380) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433739) (lf 109960491499564) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 119852807847976) (lf 12953460881) (lf 12953460881)) (node (lf 6107586579) (lf 7114358860) (lf 6107586579) (lf 6107586579)) (node (lf 1007723) (lf 8191237155624174780436) (lf 1007723) (lf 1007723))) (node (node (lf 100615985504407) (lf 1035937874786959432) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911211163) (lf 119853479051308) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961242) (lf 12349374587) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244321) (lf 855775199671861286) (lf 3244321) (lf 3244321))) (node (node (lf 6375596055) (lf 1144040758518464614) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 7822284280641524072506) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339076) (lf 936838891574001672) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391821) (lf 999900284157935664) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1630343) (lf 100064618266635) (lf 1630343) (lf 1630343)) (node (lf 1333122667058085896) (lf 1035911484293300248) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 42336231399437) (lf 109958276939848) (lf 42336231399437) (lf 42336231399437)) (node (lf 1712305) (lf 999889286625738764) (lf 1712305) (lf 1712305))) (node (node (lf 5435957257) (lf 954863185889493046) (lf 5435957257) (lf 5435957257)) (node (lf 2523156) (lf 1035947767908483112) (lf 2523156) (lf 2523156)) (node (lf 12544200348022960848916) (lf 9150593983432754987092) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204243140798) (lf 7010510428015306260502) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 84122774184073) (lf 136348770959436) (lf 84122774184073) (lf 84122774184073)) (node (lf 96111964126363120197550110) (lf 8264979114614571089974) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 6493920521460625080328) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 1044931881579905072) (lf 3375405) (lf 3375405))) (node (node (lf 53330676293657) (lf 1143997876691861528) (lf 53330676293657) (lf 53330676293657)) (node (lf 954873085387358340) (lf 981886979388571706) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407277777063) (lf 7453250292487068925960) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 1071964475802632260) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 8560226107782356140102) (lf 548883)) (node (lf 8265006124671624741008) (lf 8264979098121896673304) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 44535120453641) (lf 1116994970223149114) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498665) (lf 7305793433487435923464) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 352267) (lf 83571944226840) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 1116992771199516712) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 1035937872303915080) (lf 14027448523) (lf 14027448523)) (node (lf 135255098540210) (lf 7305631310497920057364) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10134659219) (lf 102263910334522) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 100062269456428) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716375) (lf 1144034160576069722) (lf 16577716375) (lf 16577716375)) (node (lf 3178765) (lf 7231889373497756303386) (lf 3178765) (lf 3178765))) (node (node (lf 10404368998033136959498) (lf 1035947770123173978) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9371810785588751548574) (lf 100062269636662) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202699612367) (lf 8559964864919107715080) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391803) (lf 1044949473765949520) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 11074289796) (lf 900803495471939608) (lf 11074289796) (lf 11074289796)) (node (lf 13490512009) (lf 1008911876090331200) (lf 13490512009) (lf 13490512009)) (node (lf 58830516477995) (lf 8781695088973470040072) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385035) (lf 6711214091) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 105560230330408) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 1008926169741606988) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 7231916391796985692180) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 1144019867529101376) (lf 14295408787) (lf 14295408787)) (node (lf 136351858475160) (lf 116553870311468) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711852185) (lf 1117019159478976612) (lf 16711852185) (lf 16711852185)) (node (lf 3277079) (lf 855785095008075808) (lf 3277079) (lf 3277079))) (node (node (lf 10738679948) (lf 126453166162020) (lf 10738679948) (lf 10738679948)) (node (lf 106115624206496) (lf 9371927874227233570870) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321377) (lf 7305631303900850290696) (lf 15101321377) (lf 15101321377)) (node (lf 3211591) (lf 882806693443436586) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 8265123213309972791320) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 105560230625344) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718383) (lf 8781316788803793485836) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695879) (lf 6711246859) (lf 1695879) (lf 1695879)) (node (lf 483379) (lf 7114162216) (lf 483379) (lf 483379)) (node (lf 1794259) (lf 136347495776332) (lf 1794259) (lf 1794259)) (node (lf 25502367836) (lf 8560181044298291658772) (lf 25502367836) (lf 25502367836))) (node (node (lf 12282224791) (lf 1144024265575612488) (lf 12282224791) (lf 12282224791)) (node (lf 102816283967642) (lf 1035951066443415596) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245001371) (lf 738667313829609480) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 1044926384021766182) (lf 3227943) (lf 3227943))) (node (node (lf 12819112095) (lf 1144050654123114616) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 864793390150582330) (lf 15235342531) (lf 15235342531)) (node (lf 195720049893444) (lf 828753600028393480) (lf 195720049893444) (lf 195720049893444)) (node (lf 3178833) (lf 8191237171017337569328) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40134926016521) (lf 126452897726475) (lf 40134926016521) (lf 40134926016521)) (node (lf 58827831877675) (lf 1143997876692402200) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132727140365) (lf 8265096218100487585864) (lf 51132727140365) (lf 51132727140365)) (node (lf 974947) (lf 855785093665898508) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 1008906381418037302) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 123152013983784) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295802005) (lf 1117009263874310228) (lf 14295802005) (lf 14295802005)) (node (lf 3187075) (lf 855785094336987158) (lf 3187075) (lf 3187075))) (node (node (lf 10805780631) (lf 1008922874092453972) (lf 10805780631) (lf 10805780631)) (node (lf 106115691405487) (lf 864791189114060854) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701903) (lf 7305577260705321746440) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506477) (lf 111063023779914) (lf 3506477) (lf 3506477))) (node (node (lf 10625756967207516225552) (lf 1008889885857513496) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 116561655931012) (lf 8043735281518988918842) (lf 116561655931012) (lf 116561655931012)) (node (lf 131407143526599) (lf 7231916385199915925512) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211615) (lf 1044943977549987910) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 9150422813661565763608) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 1116994970223198266) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 8560172030501967134728) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1400971) (lf 1116976279532273688) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 954865381221548072) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 1035937872572366920) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 101166076821524) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 1116994971229945914) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 954865381221548076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040021) (lf 1144034160576118874) (lf 2040021) (lf 2040021)) (node (lf 3326221) (lf 999900282681540634) (lf 3326221) (lf 3326221))) (node (node (lf 14698143899) (lf 1117012563684425818) (lf 14698143899) (lf 14698143899)) (node (lf 1581121) (lf 8043735279319965663286) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 6493947543058389352456) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244351) (lf 882806693175001126) (lf 3244351) (lf 3244351)))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 981868287690899480) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 8265096213702441074752) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176132714901618730) (lf 738671712144621580) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 647215) (lf 126453166161960) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 981894675969933352) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 1117012562409111628) (lf 14027448521) (lf 14027448521)) (node (lf 206716307161192) (lf 891813891221798932) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954846693886673028) (lf 954873081494143048) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576050203) (lf 136347495530540) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867118911640) (lf 1144050653250650212) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3490073) (lf 1071957877122252832) (lf 3490073) (lf 3490073))) (node (node (lf 2214846491) (lf 136348770959460) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1035927976699265078) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 747687707224096776) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 7674701312056231444522) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 9371927857734559154200) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981897982089117834) (lf 9150620994035402981440) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958121) (lf 765702106002046988) (lf 1958121) (lf 1958121))) (node (node (lf 7600842271574581133446) (lf 136347495268363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 1008922871206674472) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 981901273710936148) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529086) (lf 8191048005539336503318) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 13745439023113) (lf 119855827861580) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244527) (lf 136347495727148) (lf 35738356244527) (lf 35738356244527)) (node (lf 120410617757850) (lf 7231754255613330292744) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408169) (lf 909820594223661098) (lf 3408169) (lf 3408169))) (node (node (lf 14966579355) (lf 83567984312344) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 8043681238323460374586) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 7453232278088559411208) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 891817192172601406) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760605864921497911300) (lf 83565568262155) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 126450682658856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249052440094493409292) (lf 9150539933640156676168) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1007699) (lf 7674737324360576057356) (lf 1007699) (lf 1007699))) (node (node (lf 10805715081) (lf 1116992772475125814) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503480342) (lf 1144037459110920232) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728663) (lf 9371981933915436531796) (lf 1728663) (lf 1728663)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935))) (node (node (lf 88520954912905) (lf 116557561495636) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691372703) (lf 9150449851752004452406) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321435) (lf 8781316786604770230280) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 130854233079918) (lf 3309873) (lf 3309873))) (node (node (lf 15100813471) (lf 819738700165857304) (lf 15100813471) (lf 15100813471)) (node (lf 12027736546106405347334) (lf 9150539925943575281722) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941351) (lf 882806691161735176) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342687) (lf 999913478834339920) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 7674737355146901635140) (lf 155653)) (node (lf 15100813465) (lf 9150404799263056248856) (lf 15100813465) (lf 15100813465)) (node (lf 15503843527) (lf 981886980462428218) (lf 15503843527) (lf 15503843527)) (node (lf 8781695141208057757862) (lf 1044936277747367944) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7379382255801213173892) (lf 864774700399067160) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 900819985864507432) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 9150566955237920948296) (lf 7449747535) (lf 7449747535)) (node (lf 13651140118577370775602) (lf 7305586274501646270484) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14027202705) (lf 954865384644313146) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 126450951569448) (lf 105015777091751) (lf 105015777091751)) (node (lf 1630359) (lf 8486511200076538052698) (lf 1630359) (lf 1630359)) (node (lf 3383707) (lf 7305793441184017317910) (lf 3383707) (lf 3383707))) (node (node (lf 101715631349897) (lf 1144030862041055239) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200551866551) (lf 900819987743703094) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114603743) (lf 828744803935240200) (lf 17114603743) (lf 17114603743)) (node (lf 3506485) (lf 999906880422395972) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 864774698452910104) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 8043681241621995257920) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757367775272) (lf 8560181037701221892104) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9731940485) (lf 105562176487464) (lf 9731940485) (lf 9731940485)) (node (lf 11879702699) (lf 102261695397928) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 981901273039798348) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 828753600833699860) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 105559827677195) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 109956263641132) (lf 106115288719513) (lf 106115288719513)) (node (lf 2040009) (lf 1144037459110953056) (lf 2040009) (lf 2040009)) (node (lf 3293455) (lf 882795697656070176) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539877081226) (lf 123154362876000) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926222913568) (lf 9150539923744552026166) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332555735073) (lf 7453178234893030866952) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408193) (lf 8191237165519779430438) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 1143997876692156440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035209) (lf 9371900858127027437632) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503516619794991923246) (lf 7010429357724455305228) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 102258474057739) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 1117002666804314152) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229322158224) (lf 1117015860944044108) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712016057) (lf 8560145015501272629268) (lf 16712016057) (lf 16712016057))) (node (node (lf 10256632915856673923078) (lf 109960223293512) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11585104749883086422042) (lf 116555346772012) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 891787501265010696) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 8560181050895361425440) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 1117019160485757030) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 1116992771199942710) (lf 6644359235) (lf 6644359235)) (node (lf 15504007363) (lf 882795696045457416) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 7674755355251759988778) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 83569998069784) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921925) (lf 1008916274136842312) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040730801) (lf 891802895568650252) (lf 16040730801) (lf 16040730801))) (node (node (lf 5435957261) (lf 900819990092513334) (lf 5435957261) (lf 5435957261)) (node (lf 2523186) (lf 1144030862041055272) (lf 2523186) (lf 2523186)) (node (lf 1531274456545771588) (lf 1008922871475208276) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 140203773386943) (lf 855774099220709398) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1261025489527685128) (lf 6711509003) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 34638576148527) (lf 7379535399074901999670) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321749) (lf 5903624711100845686792) (lf 6510321749) (lf 6510321749)) (node (lf 3195179) (lf 882802294994272304) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 1035911484024356888) (lf 1318945) (lf 1318945)) (node (lf 55531042021381) (lf 9150485882748046737466) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608643271) (lf 828755799051681800) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490133) (lf 936856486981271620) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 8560226106682844512324) (lf 286731)) (node (lf 106113677861009) (lf 837753098675372056) (lf 106113677861009) (lf 106113677861009)) (node (lf 57729259987013) (lf 9150593969139103825978) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 7453340364479616499720) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 954846692946640920) (lf 1138699) (lf 1138699)) (node (lf 164929965760524) (lf 100062269456424) (lf 164929965760524) (lf 164929965760524)) (node (lf 6375989319) (lf 1008916274808094792) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 828750302298767380) (lf 1859795) (lf 1859795))) (node (node (lf 3422724115) (lf 1008908580172857402) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 139646433312808) (lf 135802102669479) (lf 135802102669479)) (node (lf 14161600663) (lf 1035947767908565082) (lf 14161600663) (lf 14161600663)) (node (lf 3260681) (lf 8560181045397803286550) (lf 3260681) (lf 3260681))) (node (node (lf 6789122479188201341064) (lf 1008926172627337306) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200551833759) (lf 954863182198439990) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070927) (lf 7453160220494521352200) (lf 14967070927) (lf 14967070927)) (node (lf 3424567) (lf 1044943976207810630) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3342703) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 8043681219631762702360) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035271) (lf 9371846814931498893376) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080093896) (lf 8560226073697495678984) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385041) (lf 116557292929064) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 954868679756480552) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 116555346772044) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089207) (lf 8191102047635353419796) (lf 2089207) (lf 2089207))) (node (node (lf 5704458261) (lf 105560230330379) (lf 5704458261) (lf 5704458261)) (node (lf 105565532897432) (lf 109958276907052) (lf 105565532897432) (lf 105565532897432)) (node (lf 16711950549) (lf 1144037459111002208) (lf 16711950549) (lf 16711950549)) (node (lf 3162391) (lf 7231871362397781671968) (lf 3162391) (lf 3162391))) (node (node (lf 10805747853) (lf 1144037459715145824) (lf 10805747853) (lf 10805747853)) (node (lf 106115288670369) (lf 8486484158687564480566) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 6125039683181291503624) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3547567) (lf 7010555475006696325162) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 954846691000483864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 9150566950839874437184) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911055) (lf 7674512144379207122956) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695883) (lf 5100634123) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 123151745384488) (lf 105564995960976) (lf 105564995960976)) (node (lf 1745107) (lf 136347495727180) (lf 1745107) (lf 1745107)) (node (lf 1007707) (lf 8560172037099036901396) (lf 1007707) (lf 1007707))) (node (node (lf 10671562903) (lf 109958276907019) (lf 10671562903) (lf 10671562903)) (node (lf 104466155454634) (lf 1035947767908483116) (lf 104466155454634) (lf 104466155454634)) (node (lf 104576584825608357357895706) (lf 5460866824533992112136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277089) (lf 882796797436133414) (lf 3277089) (lf 3277089))) (node (node (lf 6375858207) (lf 136347495776267) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 8043645209526441345082) (lf 15235326147) (lf 15235326147)) (node (lf 195720049893474) (lf 999889286357303304) (lf 195720049893474) (lf 195720049893474)) (node (lf 3457357) (lf 1044936280431722544) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 109960223064075) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331929608) (lf 9150620972045170425880) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 51132458688525) (lf 1117002666804346952) (lf 51132458688525) (lf 51132458688525)) (node (lf 15638077617) (lf 1044925282899525644) (lf 15638077617) (lf 15638077617))) (node (node (lf 3288604689) (lf 981884783385329718) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 119853881704488) (lf 1499191) (lf 1499191)) (node (lf 1531274456545656852) (lf 9371954912317672259668) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 140203706269886) (lf 7305658333195195957270) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10268893333) (lf 981901276059746388) (lf 10268893333) (lf 10268893333)) (node (lf 96114251527134608588390430) (lf 837769592960401462) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034767) (lf 828743704423596040) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391789) (lf 104465954013246) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293649) (lf 837753097467297816) (lf 53330676293649) (lf 53330676293649)) (node (lf 109964384813188) (lf 1008908577555447866) (lf 109964384813188) (lf 109964384813188)) (node (lf 135805324288199) (lf 7674611221371986198536) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440987) (lf 909835988728627270) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3309929) (lf 8781587036667273412678) (lf 548899)) (node (lf 1335331) (lf 837753100285984792) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 1144016568390025274) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 7453367386077380771848) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 614411) (lf 1035911486239457304) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1144014369366392872) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 109958277136456) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 8560009907512451268628) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1035930177937129530) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 100062672109612) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568218308758) (lf 1035947768177016922) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195149) (lf 855785094605422618) (lf 3195149) (lf 3195149))) (node (node (lf 10404369013426501148682) (lf 1035947770391609434) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9371810785588751483038) (lf 100062672289846) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699612319) (lf 738675010411118600) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440955) (lf 6494019617145101828134) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 11074289796) (lf 9150485864056349065240) (lf 11074289796) (lf 11074289796)) (node (lf 128106595147913) (lf 105559827775552) (lf 128106595147913) (lf 128106595147913)) (node (lf 13355992209000575549514) (lf 5534689831825006821388) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 647179) (lf 9328951336) (lf 647179) (lf 647179)) (node (lf 16040452263) (lf 1144019866924613672) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 119853479051340) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023607) (lf 7305703368091958116372) (lf 2023607) (lf 2023607))) (node (node (lf 10268876933) (lf 109960223096904) (lf 10268876933) (lf 10268876933)) (node (lf 1116998273120780440) (lf 123151745384492) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711950537) (lf 1144040757645852772) (lf 16711950537) (lf 16711950537)) (node (lf 3293463) (lf 882806692772347936) (lf 3293463) (lf 3293463))) (node (node (lf 10335977612) (lf 7114358795) (lf 10335977612) (lf 10335977612)) (node (lf 869299194036617376) (lf 1008906378800791606) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025113761) (lf 7674566185375712411656) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227975) (lf 909828291207708714) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 981868288362102808) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 1116998268758032448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773452495) (lf 738675010679554060) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433759) (lf 126450682658827) (lf 1433759) (lf 1433759)) (node (lf 417811) (lf 136347495530536) (lf 417811) (lf 417811)) (node (lf 1728707) (lf 139646433312844) (lf 1728707) (lf 1728707)) (node (lf 2089087) (lf 7674755343157132083220) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 1144024264971190283) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855786745484361882) (lf 1117015860944044076) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489244874) (lf 6272523563778688778248) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260711) (lf 792727003911815210) (lf 3260711) (lf 3260711))) (node (node (lf 14966595743) (lf 83565836828696) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 9150449853951027707962) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 7010510420318724866056) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 7674737344151785357360) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40134926082057) (lf 139647037456395) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 9372062965723380514840) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249052440094493458500) (lf 954873078876897352) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 974931) (lf 882806691430170636) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 100064618643510) (lf 10805715085) (lf 10805715085)) (node (lf 11437260579116744491030) (lf 1035951066443415592) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 117112082825364) (lf 1144030862041186388) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195139) (lf 882806692101259286) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462601) (lf 116554944118791) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691405471) (lf 8043645207327418089526) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701855) (lf 7674512142180183867400) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522861) (lf 114361558663248) (lf 3522861) (lf 3522861))) (node (node (lf 87046201075363972919787536) (lf 83569594957848) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027628456416746422278) (lf 8265096210403906191418) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526567) (lf 7305703361494888349704) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244383) (lf 1071965575314260038) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 9371783742546483036184) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 1144016568390074426) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738601) (lf 8781532959386884407304) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1663115) (lf 1143997877296545816) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 981886979388424232) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 9150620998433449492552) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 909817294615035924) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 1116994970222805003) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 102261292744748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745049) (lf 9372063002007264231514) (lf 1745049) (lf 1745049)) (node (lf 3162383) (lf 8191210137324945391642) (lf 3162383) (lf 3162383))) (node (node (lf 12550627475) (lf 1144034161180262490) (lf 12550627475) (lf 12550627475)) (node (lf 35738356162593) (lf 8265096208204882935862) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 828747002958528520) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 909828290939273254) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 83569595219992) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490495625) (lf 954868680830386240) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 6124985642184786214924) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 136348502523944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 1008916274136809512) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206735) (lf 1144034160575987788) (lf 15101206735) (lf 15101206735)) (node (lf 25233924214) (lf 936849887495585812) (lf 25233924214) (lf 25233924214))) (node (node (lf 1237015) (lf 981894678989979720) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 981901273039798316) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 1117019159479009382) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 7305793446681575456800) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 139646433263627) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 100062672486454) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 765702105733611528) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 8781505956480817807402) (lf 3457353) (lf 3457353)))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 1008889886126374936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113263322349706) (lf 1116998268758081600) (lf 113263322349706) (lf 113263322349706)) (node (lf 1958097) (lf 792723703766319116) (lf 1958097) (lf 1958097))) (node (node (lf 1187857) (lf 136348770959404) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 116554944118824) (lf 12282388627) (lf 12282388627)) (node (lf 51132995625029) (lf 8486484175180238897236) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544902398014) (lf 828750302432985110) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143619768329) (lf 119856096297036) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244511) (lf 139646433263660) (lf 35738356244511) (lf 35738356244511)) (node (lf 999919527894007962) (lf 7305541231908302716936) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424553) (lf 936842191987933226) (lf 3424553) (lf 3424553))) (node (node (lf 12819095703) (lf 954846689523728408) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 8265042167208377647162) (lf 46734412161093) (lf 46734412161093)) (node (lf 56631493189671) (lf 7674593206973476683784) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375445) (lf 909831590682116158) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605869319544422404) (lf 83571943768088) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 837765199679471754) (lf 7113900072) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 9371900862525073948744) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 5903633724897170210836) (lf 1007667) (lf 1007667))) (node (node (lf 11879456905) (lf 1144014369970962486) (lf 11879456905) (lf 11879456905)) (node (lf 93696104730988573316399126) (lf 126450683117608) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827015) (lf 1117009263874359380) (lf 1827015) (lf 1827015)) (node (lf 3416479) (lf 1044936278686892054) (lf 3416479) (lf 3416479))) (node (node (lf 10805780629) (lf 1035944471588290644) (lf 10805780629) (lf 10805780629)) (node (lf 140200686117047) (lf 900819986133090358) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025195727) (lf 5682272789415183171592) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375413) (lf 909831589339938878) (lf 3375413) (lf 3375413))) (node (node (lf 106113677910169) (lf 7822239225953552613400) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027736546106338197510) (lf 9371900854828492554298) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 891813890416492552) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 1071971072872398928) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 8560181070686570725444) (lf 286725)) (node (lf 12953329809) (lf 9371765728147973521432) (lf 12953329809) (lf 12953329809)) (node (lf 8486430125394151096454) (lf 9150566947541339553850) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 1071957875511640072) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 900799099506311300) (lf 900803497418096664) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 164929965760554) (lf 100060658843688) (lf 164929965760554) (lf 164929965760554)) (node (lf 5302214727) (lf 9371927884122838220872) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 8559964871516177481748) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 954865384912748602) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091735) (lf 1117019159478976552) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023575) (lf 1008926170412744794) (lf 2023575) (lf 2023575)) (node (lf 3178761) (lf 7674728322658879438870) (lf 3178761) (lf 3178761))) (node (node (lf 10805780617) (lf 1144030862645379156) (lf 10805780617) (lf 10805780617)) (node (lf 140200551866543) (lf 900819988146356278) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321375) (lf 7010438362724686807048) (lf 15101321375) (lf 15101321375)) (node (lf 3522869) (lf 1044942876696182852) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 9150449835259330035736) (lf 15235080355) (lf 15235080355)) (node (lf 128106595147973) (lf 900825485301841984) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016103) (lf 8781541966586139164680) (lf 16712016103) (lf 16712016103))) (node (node (lf 79174300680324) (lf 109960223064104) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879702695) (lf 1116994970222805032) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 1008922871206674508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040055) (lf 7010510426915794632724) (lf 2040055) (lf 2040055))) (node (node (lf 46730922074131) (lf 105562445217856) (lf 46730922074131) (lf 46730922074131)) (node (lf 136902151184567) (lf 954873077803057196) (lf 136902151184567) (lf 136902151184567)) (node (lf 1646745) (lf 1035951066711900256) (lf 1646745) (lf 1646745)) (node (lf 3326223) (lf 891802896910827552) (lf 3326223) (lf 3326223))) (node (node (lf 10805797013) (lf 123154631311456) (lf 10805797013) (lf 10805797013)) (node (lf 106115691389105) (lf 9371900852629469298742) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348688) (lf 7674539163777948139528) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440961) (lf 7674737338654227218470) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 8043735262827291246616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012041) (lf 981890278594658368) (lf 15638012041) (lf 15638012041)) (node (lf 13503584176538449985582) (lf 7231790286609372577804) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1695889) (lf 109960223064108) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681310224) (lf 1144024264971190312) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728595) (lf 1144037459110920268) (lf 1728595) (lf 1728595)) (node (lf 136905708339384) (lf 7305793440084505690132) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10256632915856606773254) (lf 109960491728968) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276715) (lf 1117009263874179116) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 936823497538797576) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178785) (lf 792724804888559654) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 1117019160754192486) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 1144014369366818870) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 891802895300214792) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 8191264189316566958122) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508168) (lf 1116976278525476888) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 44535388921869) (lf 109957874286664) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908945) (lf 909817294078165004) (lf 1908945) (lf 1908945))) (node (node (lf 2214731785) (lf 900819990360948790) (lf 2214731785) (lf 2214731785)) (node (lf 20669939732) (lf 1008926169741606952) (lf 20669939732) (lf 20669939732)) (node (lf 1531274456545771540) (lf 8486511196778003169364) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 140204243271902) (lf 882795696984981526) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1261025489527668744) (lf 7114162187) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 69823216705591) (lf 837769591349788726) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 738671711876186120) (lf 6510321741) (lf 6510321741)) (node (lf 3309867) (lf 909823892758544432) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293663) (lf 83569997578264) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926681079912863791333380) (lf 9371846811632964010042) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 7231889363602151653384) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539285) (lf 999906881764573252) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548875) (lf 3506533) (lf 8560289157077627813956) (lf 548875)) (node (lf 123708011454617) (lf 7822257240352062128152) (lf 123708011454617) (lf 123708011454617)) (node (lf 40136939708425) (lf 1035930175722520634) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 8191210127429340741640) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 106507) (lf 981868290710913048) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1035927976698888232) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 9150593976835685220424) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 7010483405318030360596) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1008908580441292858) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 1144050653250650152) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716423) (lf 119853881786458) (lf 16577716423) (lf 16577716423)) (node (lf 3293449) (lf 765702106941571098) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 119855827943514) (lf 1269787) (lf 1269787)) (node (lf 7084410014100092207262) (lf 981884780365316150) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17114587355) (lf 7674521149379438624776) (lf 17114587355) (lf 17114587355)) (node (lf 3522871) (lf 936859784173977674) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 11074289796) (lf 900803495069286424) (lf 11074289796) (lf 11074289796)) (node (lf 114912455614601) (lf 954868679756578880) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076801099) (lf 8781587002582412951560) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647185) (lf 123154362794024) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 105559827677224) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 1117009263874179148) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783927) (lf 8560036929110215540756) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704425477) (lf 1116998269764829248) (lf 5704425477) (lf 5704425477)) (node (lf 136352328261814) (lf 1117002666804314156) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101239449) (lf 9372063005305799114848) (lf 15101239449) (lf 15101239449)) (node (lf 3211543) (lf 7453250305681208459296) (lf 3211543) (lf 3211543))) (node (node (lf 87971266199692) (lf 126452897726564) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115624272048) (lf 981884781439172662) (lf 106115624272048) (lf 106115624272048)) (node (lf 1585320401323032608) (lf 828750301493461000) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178821) (lf 7305703380186586021930) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 127005338427555) (lf 9150539907251877609496) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829979623499) (lf 9150593972437638709312) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 8191020978444014092300) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302663) (lf 116553870049291) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 6711509032) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 139646433263692) (lf 14698586323) (lf 14698586323)) (node (lf 1007675) (lf 7674737328758622568468) (lf 1007675) (lf 1007675))) (node (node (lf 12282175639) (lf 1117002667811340360) (lf 12282175639) (lf 12282175639)) (node (lf 104466155454618) (lf 1117012562409111596) (lf 104466155454618) (lf 104466155454618)) (node (lf 104576584816600607743361050) (lf 5534653800828964536328) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162407) (lf 909818395200405542) (lf 3162407) (lf 3162407))) (node (node (lf 10805829787) (lf 136348770959466) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 864793389747929146) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339076) (lf 1044925282631090184) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3490125) (lf 7305793455477668479024) (lf 3490125) (lf 3490125)))) (node (node (node (lf 22541666230281) (lf 9060319243) (lf 22541666230281) (lf 22541666230281)) (node (lf 1333122667527872520) (lf 9371981900930087698456) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 51132727140421) (lf 1144024264971223112) (lf 51132727140421) (lf 51132727140421)) (node (lf 130857454665904) (lf 1071946880663797772) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 5436088337) (lf 981884783653765174) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 1117012562409111592) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916741) (lf 1035944469373681748) (lf 14295916741) (lf 14295916741)) (node (lf 1148553160883421374) (lf 8560036930209727168534) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88520954929289) (lf 981901276328181844) (lf 88520954929289) (lf 88520954929289)) (node (lf 96114251522628260181950494) (lf 9150422830154240180278) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701915) (lf 7010429355525432049672) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440941) (lf 107764488896580) (lf 3440941) (lf 3440941))) (node (node (lf 10625612834976808763408) (lf 900803493190008856) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 954873085387358340) (lf 102261292892218) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805324288167) (lf 8191120055436793167880) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473755) (lf 936857586492899398) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 8486340027006813945880) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 1035930175990972474) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500754985) (lf 7674728314962298044424) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155211) (lf 83571944275992) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 864793387331960872) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 1117002666804543560) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 747687708029403156) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 1035930178205564986) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 1116992771199516716) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843413) (lf 9150621008329054142554) (lf 1843413) (lf 1843413)) (node (lf 3244301) (lf 891813891624452122) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 119853881704459) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9371810785588483047582) (lf 1116992771199696950) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587343) (lf 6125012661583527231496) (lf 17114587343) (lf 17114587343)) (node (lf 3473723) (lf 828759099599880230) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11074289796) (lf 9371846792941266337816) (lf 11074289796) (lf 11074289796)) (node (lf 14027399365) (lf 1116998268757835840) (lf 14027399365) (lf 14027399365)) (node (lf 13355992209000575549482) (lf 5682263784414951669772) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 385055) (lf 126450682626055) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 109956263641128) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292496) (lf 1035947767908483148) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2039929) (lf 855785094202769428) (lf 2039929) (lf 2039929))) (node (node (lf 14295441557) (lf 109960491532360) (lf 14295441557) (lf 14295441557)) (node (lf 136352328261784) (lf 6711509036) (lf 136352328261784) (lf 136352328261784)) (node (lf 16711950489) (lf 136347495776356) (lf 16711950489) (lf 16711950489)) (node (lf 3326231) (lf 891813892027105312) (lf 3326231) (lf 3326231))) (node (node (lf 10738630796) (lf 136348502524004) (lf 10738630796) (lf 10738630796)) (node (lf 106115221553312) (lf 1008906379203444790) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101206689) (lf 8191075019440519381000) (lf 15101206689) (lf 15101206689)) (node (lf 3260743) (lf 999900283755282474) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 981868288764755992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 1144019866924908608) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773452463) (lf 828750301761896460) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695903) (lf 7113900043) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 139646433067048) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 1144050653250650188) (lf 1728659) (lf 1728659)) (node (lf 69826438225983) (lf 8560226080294565445652) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1253401) (lf 116557292929100) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 126450683117612) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 828739306377019400) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309863) (lf 101166479605802) (lf 3309863) (lf 3309863))) (node (node (lf 10671579287) (lf 837753097467265048) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 900822185156345914) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 7231871349203642138632) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 8560181059691454447664) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79790579942186610048679940) (lf 83565568262151) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 116553870049320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249052440094493458444) (lf 8486457146985404858440) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 974899) (lf 999900281742016524) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 123152416636968) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827027) (lf 1035944469642133588) (lf 1827027) (lf 1827027)) (node (lf 3252619) (lf 891813891356016662) (lf 3252619) (lf 3252619))) (node (node (lf 10268893321) (lf 116557293060180) (lf 10268893321) (lf 10268893321)) (node (lf 140200686117051) (lf 864791190724673590) (lf 140200686117051) (lf 140200686117051)) (node (lf 12913153249393756454942) (lf 8191020976244990836744) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178801) (lf 122058140057694) (lf 3178801) (lf 3178801))) (node (node (lf 10805829785) (lf 1116976278525018136) (lf 10805829785) (lf 10805829785)) (node (lf 98531217785703672605851654) (lf 954865382295502906) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 7674638242969750470664) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 936859785516154954) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335429) (lf 3506539) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 7379562404179991855128) (lf 12013838499) (lf 12013838499)) (node (lf 12101532530700077023300) (lf 9372062984415078187066) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 57731139051561) (lf 7453376393276635529224) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1155085) (lf 2953117707) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1008908577555300392) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1117002666804592712) (lf 16040714443) (lf 16040714443)) (node (lf 8523800631) (lf 936838892379308052) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 1116994971498381370) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 102261695397932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843401) (lf 1035951066443448416) (lf 1843401) (lf 1843401)) (node (lf 3211535) (lf 7305793443383040573466) (lf 3211535) (lf 3211535))) (node (node (lf 14698111123) (lf 123154362826848) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028272) (lf 954863183272247350) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690051153) (lf 7010456377123196321800) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309887) (lf 1044936279760633894) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 56628003282983) (lf 1035911484024651800) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595131529) (lf 8486457142587358347328) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324327) (lf 6272559594774731063308) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 136348770959400) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 109957874253864) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206729) (lf 123152013983820) (lf 15101206729) (lf 15101206729)) (node (lf 25233924200) (lf 999900282278887444) (lf 25233924200) (lf 25233924200))) (node (node (lf 30238650343447) (lf 981894679258415176) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104751532957909034) (lf 1008922871206674476) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52233044189267) (lf 9372063008604333998182) (lf 52233044189267) (lf 52233044189267)) (node (lf 3195163) (lf 7674728328156437577760) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 139647305891940) (lf 4228128799) (lf 4228128799)) (node (lf 6644342851) (lf 1116992771199893558) (lf 6644342851) (lf 6644342851)) (node (lf 7181475939) (lf 792723703497883656) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 7305793452179133595690) (lf 3490121) (lf 3490121)))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 8486511163792654336024) (lf 26940786663433) (lf 26940786663433)) (node (lf 119860593516682) (lf 9372062987713613070400) (lf 119860593516682) (lf 119860593516682)) (node (lf 1958065) (lf 101166076755980) (lf 1958065) (lf 1958065))) (node (node (lf 1140957193) (lf 837769595577647158) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 1035944469373550632) (lf 12550824099) (lf 12550824099)) (node (lf 51132995624981) (lf 981901274113589332) (lf 51132995624981) (lf 51132995624981)) (node (lf 14093884496544365527102) (lf 765702106673135638) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143619751945) (lf 123154362794060) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956091) (lf 1117019159478976556) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321755) (lf 7674476113383164837896) (lf 6510321755) (lf 6510321755)) (node (lf 3457321) (lf 999892586771234858) (lf 3457321) (lf 3457321))) (node (node (lf 14966579351) (lf 981868287690604568) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 900822186766958650) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 8191102041038283653128) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 936853188446388286) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605869320014209030) (lf 819738704125280280) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95668988559498) (lf 136347495268392) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465227) (lf 981894676641169480) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 6124994653782087483412) (lf 811091) (lf 811091))) (node (node (lf 14026940553) (lf 864793392365174842) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091763) (lf 7114358824) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023647) (lf 1144030862041235540) (lf 2023647) (lf 2023647)) (node (lf 3449251) (lf 7305766419586253045782) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 116555346771979) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200686117039) (lf 7822320307239519846454) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862875) (lf 5903633718300100444168) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391797) (lf 1044939578161299518) (lf 3391797) (lf 3391797))) (node (node (lf 123708011454623) (lf 8043600154838469885976) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007486189767) (lf 8265123232001670463546) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 909828288926007304) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408225) (lf 7305793463174249873470) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 8781541999571487998020) (lf 548869)) (node (lf 15100813457) (lf 7084387477402337886232) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 9371927876426256826426) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 7231979435594699227144) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803497552822404) (lf 900803497686532120) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1351106279510458380) (lf 954863182198259752) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989323) (lf 1008916274405441608) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 6125039689778361270292) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 981886982408585274) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 1144040757645852712) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967005383) (lf 9150593986731289870426) (lf 14967005383) (lf 14967005383)) (node (lf 3211529) (lf 8560172038198548529174) (lf 3211529) (lf 3211529))) (node (node (lf 12416458905) (lf 1144030862041055243) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866527) (lf 9150485880549023481910) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862863) (lf 7231799291609604079624) (lf 140202833862863) (lf 140202833862863)) (node (lf 3359031) (lf 1071964474460454980) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 900803493458673688) (lf 12013887651) (lf 12013887651)) (node (lf 110514274869385) (lf 900825485704495168) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 8191264170624869285896) (lf 15638257865) (lf 15638257865))) (node (node (lf 139275) (lf 109960491499560) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 1144016568389681192) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 116554944118860) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 7231871355800711905300) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704425491) (lf 1035933476472012864) (lf 5704425491) (lf 5704425491)) (node (lf 136901614297241) (lf 981894675969933356) (lf 136901614297241) (lf 136901614297241)) (node (lf 2039961) (lf 9150621011627589025888) (lf 2039961) (lf 2039961)) (node (lf 3195157) (lf 909817295420342304) (lf 3195157) (lf 3195157))) (node (node (lf 10805797005) (lf 1117015861950873696) (lf 10805797005) (lf 10805797005)) (node (lf 106115691389089) (lf 8265123229802647207990) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457348640) (lf 8191047997842755108872) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506497) (lf 8560181054193896308774) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 954846690597830680) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560226109437932765320) (lf 8486484164185122619456) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13503584176538181550126) (lf 7305577262904345001996) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302667) (lf 109955994976267) (lf 1302667) (lf 1302667)) (node (lf 12953460911) (lf 116553870311464) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 126450683117644) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 7674728321559367811092) (lf 1040507) (lf 1040507))) (node (node (lf 10268893331) (lf 1035937874518523976) (lf 10268893331) (lf 10268893331)) (node (lf 105015911276699) (lf 1144030862041055276) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961290) (lf 666609718919331852) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211553) (lf 101166211170342) (lf 3211553) (lf 3211553))) (node (node (lf 4228112407) (lf 1144040758250029158) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 9372062982216054931510) (lf 13624713411) (lf 13624713411)) (node (lf 126459072495778) (lf 909817293809729544) (lf 126459072495778) (lf 126459072495778)) (node (lf 3375437) (lf 882806693846089776) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1368199) (lf 83571943604235) (lf 1368199) (lf 1368199)) (node (lf 1333122667527872550) (lf 1143997876692353048) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 51132458688581) (lf 1035937872303718472) (lf 51132458688581) (lf 51132458688581)) (node (lf 1908913) (lf 936838891842437132) (lf 1908913) (lf 1908913))) (node (node (lf 3288473609) (lf 954863185621057590) (lf 3288473609) (lf 3288473609)) (node (lf 20669939732) (lf 119853479051304) (lf 20669939732) (lf 20669939732)) (node (lf 1531270608053633044) (lf 1008922871877861460) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204243271870) (lf 828753600967917590) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88520954929301) (lf 136348502523980) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216705567) (lf 7822257256844736544822) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 6124985639985762959368) (lf 6241820749) (lf 6241820749)) (node (lf 3326251) (lf 936845490522816560) (lf 3326251) (lf 3326251))) (node (node (lf 53328528744465) (lf 1116976278524985368) (lf 53328528744465) (lf 53328528744465)) (node (lf 116561655931074) (lf 954865381221695546) (lf 116561655931074) (lf 116561655931074)) (node (lf 131407277777095) (lf 7305676339897124077576) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 1044942878038360132) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 7674755370644922777670) (lf 286739)) (node (lf 123708011454609) (lf 8043618169236979400728) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874311) (lf 102261695742010) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 8560145008904202862600) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 221195) (lf 1008889888475185176) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 100062672109608) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 9371954905720602493000) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7231844334202947633172) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 102261292744715) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841239) (lf 900819985864507436) (lf 105015642841239) (lf 105015642841239)) (node (lf 14966907031) (lf 1117012562409193562) (lf 14966907031) (lf 14966907031)) (node (lf 3326217) (lf 909817295017689114) (lf 3326217) (lf 3326217))) (node (node (lf 10404224882845061103626) (lf 119853479051275) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9371810785588751548590) (lf 1008906378532192310) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 14967070879) (lf 8191029983444245594120) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 999913477492162640) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 1351842) (lf 8486403077401597247512) (lf 1351842) (lf 1351842)) (node (lf 15638012103) (lf 981890277923455040) (lf 15638012103) (lf 15638012103)) (node (lf 61030076604459) (lf 8560289124092278980616) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253963) (lf 9060515880) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 1035933474257109032) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395921) (lf 1144030862041055308) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023655) (lf 8781397857995132813332) (lf 2023655) (lf 2023655))) (node (node (lf 10182981044251920580612) (lf 1116998270033264704) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1116998273120780440) (lf 1144024264971190316) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711852233) (lf 126450951569508) (lf 16711852233) (lf 16711852233)) (node (lf 3227927) (lf 7231916398394055458848) (lf 3227927) (lf 3227927))) (node (node (lf 10738679956) (lf 126450683117579) (lf 10738679956) (lf 10738679956)) (node (lf 106115624272032) (lf 9150566945342316298294) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101321425) (lf 7231844327605877866504) (lf 15101321425) (lf 15101321425)) (node (lf 3162439) (lf 7453277332776530870314) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 9371900836136794882072) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 1035933474257403968) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114718415) (lf 8559955859918876213260) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433735) (lf 123151745122315) (lf 1433735) (lf 1433735)) (node (lf 450611) (lf 126450682921000) (lf 450611) (lf 450611)) (node (lf 14295916691) (lf 1117019159478976588) (lf 14295916691) (lf 14295916691)) (node (lf 1007709) (lf 8191246162823429537812) (lf 1007709) (lf 1007709))) (node (node (lf 12282159251) (lf 1117002668079775816) (lf 12282159251) (lf 12282159251)) (node (lf 104466155389082) (lf 123152013983788) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066955) (lf 5682227753418909384712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 936839992964677670) (lf 3211559) (lf 3211559))) (node (node (lf 10805829783) (lf 1144050653854679160) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 8486367067296275890234) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542276) (lf 6272640657369000624136) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539277) (lf 7674728336952530599984) (lf 3539277) (lf 3539277)))) (node (node (node (lf 40133852274697) (lf 123154362793995) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 1116976278525526040) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8043735289215570313288) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007735) (lf 6494019602851450667020) (lf 1007735) (lf 1007735))) (node (node (lf 5436219409) (lf 1008906381149601846) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 1144034160575987752) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916693) (lf 116555346903124) (lf 14295916693) (lf 14295916693)) (node (lf 3162371) (lf 7305703369191469744150) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349911) (lf 1008922871206674443) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691405495) (lf 7379562420672666271798) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690034719) (lf 7231790284410349322248) (lf 53332690034719) (lf 53332690034719)) (node (lf 3457325) (lf 108864000524358) (lf 3457325) (lf 3457325))) (node (node (lf 10625756950164884619280) (lf 981868287690637336) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 116561454579844) (lf 1116994970222952506) (lf 116561454579844) (lf 116561454579844)) (node (lf 128108608413863) (lf 828759097586614280) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 999907981276201030) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 1106053) (lf 1106053)) (node (lf 6644129827) (lf 837753100688637976) (lf 6644129827) (lf 6644129827)) (node (lf 44535120437257) (lf 9150620990736868098106) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273269289) (lf 8191237149027105013768) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1269899) (lf 1116976278524854279) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 900822184887795752) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 1144024264971419720) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 792723704303190036) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 102263910383674) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 900822184887795756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745097) (lf 1117012562409242714) (lf 1745097) (lf 1745097)) (node (lf 3293453) (lf 936849887898239002) (lf 3293453) (lf 3293453))) (node (node (lf 12550660251) (lf 1117012563415990362) (lf 12550660251) (lf 12550660251)) (node (lf 9371806279240076607646) (lf 1144014369366573110) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587295) (lf 6272586614173472079880) (lf 17114587295) (lf 17114587295)) (node (lf 3162431) (lf 855785095410728998) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 1351812) (lf 954846689524023320) (lf 1351812) (lf 1351812)) (node (lf 128107132035269) (lf 8043735284817523802176) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355992207350703931434) (lf 5903624713299868942348) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 647199) (lf 126452897726504) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 954873077803057192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632502259728) (lf 119853881704524) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161192) (lf 882806691967041556) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14295408773) (lf 954873081225707592) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 7114162220) (lf 1531963) (lf 1531963)) (node (lf 16711753881) (lf 139646433312868) (lf 16711753881) (lf 16711753881)) (node (lf 3408153) (lf 999900283084193824) (lf 3408153) (lf 3408153))) (node (node (lf 1302559) (lf 136347495727115) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 9150593966940080570422) (lf 1597507) (lf 1597507)) (node (lf 123709957996704) (lf 8560009900915381501960) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293511) (lf 7453340383171314171946) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 9150566928849641881624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439491) (lf 1035933474525855808) (lf 120410416439491) (lf 120410416439491)) (node (lf 1144045712428351662) (lf 747687707492532236) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695919) (lf 136348502523948) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 981901273039798312) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 8265123246295321624660) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529118) (lf 7010456384819777716246) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143619768341) (lf 116557561364556) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244535) (lf 7114358828) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060489179290) (lf 7010393326728413020168) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326247) (lf 882798996459388970) (lf 3326247) (lf 3326247))) (node (node (lf 12819095707) (lf 900803493189976088) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 7822320309438543102010) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 7305658325498614562824) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293521) (lf 882809992917844030) (lf 3293521) (lf 3293521)))) (node (node (node (lf 79791760533807327459983364) (lf 83571943735320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532266470469812234) (lf 6711246888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12249052438445024641036) (lf 954873079279550536) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1007715) (lf 7305793435686459179020) (lf 1007715) (lf 1007715))) (node (node (lf 14026940557) (lf 1116992772206690358) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 1117015860944044072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728711) (lf 9150621005030519259220) (lf 1728711) (lf 1728711)) (node (lf 3318163) (lf 909828289865531414) (lf 3318163) (lf 3318163))) (node (node (lf 12416393367) (lf 116554944118795) (lf 12416393367) (lf 12416393367)) (node (lf 106115691372719) (lf 864791191127326774) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913288357382577569822) (lf 8559955857719852957704) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244337) (lf 127555698196584) (lf 3244337) (lf 3244337))) (node (node (lf 12953329823) (lf 7379517368183718068248) (lf 12953329823) (lf 12953329823)) (node (lf 12027736542807803314182) (lf 8486457139288823463994) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805726941383) (lf 855785093397463048) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 999910180299456586) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 8043645190834743672856) (lf 15235063971) (lf 15235063971)) (node (lf 12101532530700077006856) (lf 900825483691229248) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66527500509225) (lf 7674737322161552801800) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9887652990688889487364) (lf 100064618266664) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 102261292744744) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 1144024264971468872) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 1044925283436396564) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1144016568994218042) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1116994970222805036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040033) (lf 123152416669792) (lf 2040033) (lf 2040033)) (node (lf 3244303) (lf 765702107344224288) (lf 3244303) (lf 3244303))) (node (node (lf 14698373275) (lf 123152013983755) (lf 14698373275) (lf 14698373275)) (node (lf 175926223028256) (lf 8486457137089800208438) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690051105) (lf 7231817306008113594376) (lf 53332690051105) (lf 53332690051105)) (node (lf 3350935) (lf 7305793449980110340134) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 83569997873176) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638077641) (lf 954868681233039424) (lf 15638077641) (lf 15638077641)) (node (lf 69826438324303) (lf 6493920523659648335884) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187975) (lf 139647037456424) (lf 1187975) (lf 1187975)) (node (lf 26941055115281) (lf 1035937872303685672) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027399313) (lf 1035951066443415628) (lf 14027399313) (lf 14027399313)) (node (lf 16712130793) (lf 1071957876316946452) (lf 16712130793) (lf 16712130793))) (node (node (lf 84022336846697872777953286) (lf 1008916276754251848) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909018) (lf 116554944118828) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52233044189211) (lf 1144050653250650218) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244315) (lf 8191237162221244547104) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 126450951569419) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 1144014369366769718) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 101166076723208) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 7674737340853250474026) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 57727649128487) (lf 9150593950447406153752) (lf 57727649128487) (lf 57727649128487)) (node (lf 119860392116362) (lf 954873077803089992) (lf 119860392116362) (lf 119860392116362)) (node (lf 16040927441) (lf 855774098549620748) (lf 16040927441) (lf 16040927441))) (node (node (lf 2214731789) (lf 864791193073483830) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 116555346772008) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 9150566961834990714964) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310388927) (lf 792723704437407766) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1261025489527685140) (lf 123154631229516) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823350956087) (lf 136347495776300) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869909) (lf 8559919828922833928200) (lf 6241869909) (lf 6241869909)) (node (lf 3522857) (lf 1044928583045021738) (lf 3522857) (lf 3522857))) (node (node (lf 14966841503) (lf 1008889885857480728) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 8486403096093294919738) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 8560036922513145774088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 1044939579503476798) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110510650499205) (lf 837753102634795032) (lf 110510650499205) (lf 110510650499205)) (node (lf 102266259726474) (lf 837769590141796392) (lf 102266259726474) (lf 102266259726474)) (node (lf 5436465223) (lf 8486484168583169130568) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 828744804740546580) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 900822189115768890) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 136347495727144) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 9372062998708729348180) (lf 1826967) (lf 1826967)) (node (lf 3514795) (lf 8191210135125922136086) (lf 3514795) (lf 3514795))) (node (node (lf 10268876937) (lf 1117009264881107028) (lf 10268876937) (lf 10268876937)) (node (lf 140200686117023) (lf 8043681236124437119030) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195679) (lf 6124994647185017716744) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424565) (lf 891820489365307460) (lf 3424565) (lf 3424565))) (node (node (lf 10805780625) (lf 819738701776470040) (lf 10805780625) (lf 10805780625)) (node (lf 15503794375) (lf 981886980059775034) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266394310) (lf 936849886690279432) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440993) (lf 7674737351848366751806) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p34512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ba8b8c2ef0ea945be08682ef21b918b63169022a2c34584230516d8bba1c8e05d87230fee20a4323515381ce12148a9516988fa016c1df9168a2d7016c8b4c41107e9459e073848b0bb2454a8afd15f0175459642387d10965458e02d841107f1458601380d8a2bf1c7c88380788e4b1c9405d515d8daa15da8adc6d506d9050602d815b028145663178454a2af0bac12951558b42410a8a9c26308261bd602d86f4a2a31bdc1fc514f8e3602ea85ad0b504894536361832e9063213c4188682a2970d7453f514989e20fa28a3c33906d145160ad80e504ba0a443aa514380b600f420c8076a2830e6c162513f8b4212da85fc6d50c8d1d5602d90eb0fee1d54121800f000a42fa875c05b0e1a1ccc87550e1a1c2092289ec05b02b6050a89dc6d506d51e6e413879aa273439439f471d802a02ec38e86f28ecb1fdc3b247b98f3e1ee289bc21b0459432605d90c9031d410e05d84b720861c6a884d10903d944d618183b0a1af086486b512f82b644ba899c10d027d42ae03390aa8eb70af41d146fd8dfa1d6a898c35d07391e464278790a25f016c07281bb03da04fc38bd0e50e91027e3618334807300e413a809f0eca1fdc38b512d907a1e92895c2a504a51ae635c91298da220ec427884ca24f1e043aec82d0eb943a606080cd21d1449610083ae8dff131c2af86fea1570a948555069a0d2169a891c6950d711fa642787e8a24318ec300483d907e20f288fc72301751f7642787dca23b0b44172509b8c1a303a3c7d09b0f1d446e10483b0a2330b44171511783ae0e5a37dc6fb0da14456306903090b30b541b2833e82db216c42c909e810303e40b68080a227125c06c511189461662887c2190459443603281db060a054a880c2d122011d864238760a0bf012482f510b906e1d42884c749220f20dc384503580be097481a510580ba0502881c15b03d9437602e90dca2030b8c845833ea1ff216c3c750fd820216d410850fba13a1ae20bcc04702f140d601d80748e27212438942c3a1620b0a811c6830da240d441746dba0461b6a877d023213d1c0e3818859211d1d8e4248762a1c343843a850db84120ed23a6c05f21dd1be605d80a10e36211c38846f78f7202ec37c87248de31d343aa86f10dee1c143db90daa1f31c7c05d46f581761c6c38f86f10dea1c143d990dba1b601e287bc3b921eb02ec1fa871f21e720dc3d950f18eaa1fdc3db50ef842a0912876c3bf07f543ae03a8003027d411e0249046a1d3011c04050e78136124406c50e3a1c602ea86fd0df0175439641b872ea1c71cbc870c8370e3d437e39085eb027d437605d871f0dea1cbc0a247798dee1de286dc00707e94366423872aa18b017486250af80ea02ec8578704a1af0ac486ac0670606094a3a0c8270e8142ee85d874ca1a7070409f50d1908e1d32867c06301011cf6424873ca19b211c3d750cb81761c7c37a87b307e5432639e871d90921c72863c6f10e8a07ba862c10d218702ec38f86f50e5e0502860c11102a51cc639888270ea542fe09f8075217b1cac85dc8470e091c9e4248726846f026411b50b98dee1d5285bc85d102f213c40b50b58eaa02ec37b8722846f0ab413f422f845e007411b50b3842a090a858c0bb0eea42be423871aa15b03040618396a1570864129408780c6021a854c01f006608b281fc04b207d429e36c902390b21c0c425c84b0da1068e04b81a287231a54811438f8722034c1c750a581aa0e4a3c6c6490dcd1c06380878ca117422c3c750a38446089434846ff89ca1f8c35d86ff108542860a6831ca13f1a54847507da0fa1e3a84ec83b0efb213c3be509185720e722d4c6d10b524244426509b8e061e8284cc21b009e08c284bc69d0db542560f4839e8f0f216c3c350938b4a1f74848c84f0ff9423e36386da8eff1dfc1cf86fd8dfa1e92846c8592117216c3bd508985ca087e368821f0efd20ce41986828fbf20fc3ef50878d421b9a842c58720e51ce637f8738a107014c1185081874a19b283fc7db0fcf216c3f3507d90b620e283dc0ff059541e637e878b05ed41de1a6834f05ba09f283ac83f0efd41ce16482c701b141c601780310b8d41be11482af04f941b6156827aa0d70aac13e5069907a20fc3ff50678d3a0d7c17a5065803600c41f45063869a0d4404c821b055a09f2830c06301f6020282fc063088a021a82ec09b09320f34230505b958e32b430d8ca68f2f211c3cb417980c603e40bc8082a0b31ed42f5c8270e61178e20285e30bd61a4282bc0cb01a200d282ac5d120a71b44404821f907e214210ec21d043e1a42828c6c3030e14e2827c4a301b141362b685a8a09703e403181830101412607c8063030a10ec041504780c6110c042504580c610f40425043908e1f4222cc09b078e1162820c49300d210841e28404a07f018c07e8439010940f60318493085a101222cc49108b140ee368839d109a213c3d146fb90a21bf43bf884d0df620ec80d50398ac21b2c2268547206f1b443f3903590b6212a819c2af04fd40c635c85cb205f20ec403c84f100d40b6365856120570a14368876f105a214a814c6cb0ac211342a650158bf64052813c55d0a91409634a86c70c0a1824305863b20471ae436c90219072407e42d8858a03b1a6435d501b8d76406633a82e2a02f1b3416a83570679405611082ab04b5) (ReplayFast.packedGroup 6 0x484e8b28076a423162c907c4d10aa548362ea8642a4171aac373504581f6012c8225209873606f48605207838e0bbc09f520589a215e42a95203888202222fbc5f10bee1a42900c3d1079e1a42899c7b907e542ee85d82449fb70bbc899873104853bde77b8fdaa3ff124c20251fd904e1fac2a351fb8c9e1b928fcc425080947de2408802a3eb01940ed80d8a3e71aac2c186e8a37b011c8de51eb872647ac1ca51b7852e0854048805f21f2447c8858765236d464e0b99192a31b01948c651f181ae130a8f7c3a5059547b619c82990e761d848f6800f04f147b619c81c3031d47ae16b8350a3d30124116437386e603628f3c2a703be455a827c1df209d47961dc83f2a3c70a9c165474783de02843898746a3c3159c36851df848a004c1fa4315862a0c3c34851dd8522175c321504f856a413a8edc7290e294766017801b0461475e168833ca3ab4464845833ca3a711bc05051d18876021a8e7c1e303594736171877d23971e8c1ce51c98926130a8e3c6e30cad46268c48704a38b00cc1f551c390061c9438287b900f2470600383f28e2f1c5c88251bf8eae1ee41fb51bd82fa433a8ddd105227206428d7d1af071946e6012822ca36f090c13c82eb066e0e3201cc0e7051e02441418038a36b1de4162433b8676408a8d9c3c5080946c602490cea35f0ad437251ad87720fd28d5c6ab0dc946a63d486d0a34f0ad48d2c4a101b1468e1e2842507d9468637182b50729467e82985cea31f43648695189a1b205028c1c0f701494606872910487971b443d4839e87930f2c1e48690a2ff01d485e90d2a2df1aac2c186e4a2d71584410516790a220042d2515d8202130a8acc4730f9a21428a9c7530bd605128a7c15b21a545163598320a283013c0524317862e1a2418f513f821a051238fc0670e3d42fe24790bea16b017c85a50e180be438236dc6c70db5178e03485e2a203024c8a950ef8522459a876c48522fd1bc603086f08f33017c3cc5097890244fa813c2932281216e049915890b3123c8ae4857853a45ba42ac48721d9214e36390ee909f018c8c4484d80d2460a424c069230105060dd8140908f06ec8a2483f88fe45aa41bc6cd220120ce366885887231b1c1c8482d8d8e425a03cc05b00f101d602d807480f7016c03d407780b601da03ec05b00f918e636486388c6f1b2431b46358d9218d2319c6c90c65152e365854a8a8f1b2c2a3418f811e063a121c05f048509de048827684eb024413a4191811e06420cac08f03290fde03083f687eb01841fa44538126114a1f9c06107e50fee03083fa87f301841fc424780be091a125c05f0495091602f82448493017c124414580ba05120a1c05d028504fe02e813e88a3024c22840a1811a028213cc09104f1115604984548daf1b1c36b433d8d9a0cf22a6c6cb0a991526365854890571b2c81343438d9a0d0a1a0c6cd06810cfe366833e8db31b1c36c46dd8d8e1b72414c16f231d209e41f8832902320fc408478b907e1e2a404c83f10112086427884c8f93213c3e4476b909e1daa394c8370e51200e423914e8ddf211c37747bf908e20823d5c8470f7d1ea63d587a88f0b1eac3c247738f561dca3afc7ab0ebd200640188008fdf200c3f747e390061f8a3e6c8030f991ef640187bc903720b440d47cb905a1f2a3ddc82d0f75202e416880a8de7216c379481590b620523cfc79f10551fe63cf87f88fb31e7c3ec47f78fee20a2409c7f710251fd641387f48e97209c3a5401590920052368c8570da1214642a86d0909b2134368483590a61b42417c8510da11a0e41a86828de720bc34140158de60052377c6ef00294306072805b2181467619c81c305320da28bdc05f22f5434e086805d21a504260dc8108a33703c402290cea257019c895408180c60202837c09920dd41ae04c906aa0db0264836501580ce4052129c06704a5116e04d845a88bf026c22f425b80ce096a12bc06704ad0956033825484b3019c12c427b813209ea13ec09904f909fe04c827e85030264140440580d210120a9c06502a5020e03180828113018c044408580c60212823c0fd208d41260259048a21301940e7816f02a5087610e8234a183442403a4167839e01940b390c08213023c08447098e1220dc3bb82c48edf20b43b75199809a029281ac0e72069465e07980a4a32b011407880a4a267070c02f82ef2265029604a80a4a28f1664859c4d10ab13e6e875879d8fee1e723a8c29d00be070c8a3875121651e6614e81c3067242cc1b687518ea220dc3cc4ef79f360bbc77b51938092418239dc8470e75464601883eea31f019c0e7830902a546360e780d88e43103c87a40bb81761c8441387f50ae940ce04c9032a317018c02480848a8315142a09022a313189c04251878e4202ea8c2c04920950426084818ea30710cc04251818206124c06c515782061cbe24a80d88e3f016c05d805b0e3e20dc3979157027d459686687048e3702ec8b2871aa2ff016c04986f722d145f639e87b08327023c0c950e1a1c202ea8bdc297216545e63d887c190921f028bbc0990546036222ec09b08b9454602d80bb0e36211c3828079000a42d2863c5dd22a11cae863872a8f6702ec38d871f108e20dc38287b300ee001c1f9517581ea45ca230c09b08c11ebe3d788470fa212da8b9c067054a03628b7c1c3011e)) (q (ReplayFast.packedGroup 6 0x46427f9c35f073d3ece7f48e05081a3fca48bc82f11bb41d417148c1812a025c10081ac88cb42ec03c43e987d2119448e88dd11da243480e88c110762084482c6c9122d23062b1855d120a3a24484446587d22374984801900564cfc35286c50c4a245411888a1047e3d1a1f4c8ed11824c2404d809907d2236c2328e89133225a47d989cca68b1a7c2df9022a6870d543c6c6a90f1925061aa86e691d3158c16a836525bd119698488c107d225a44c0802d003200ac4dc83ef04620f847b643e9a612032c05e8095005a00649a1851925ea148c26183e911d225c44a0898b12be157c26383db09c639cc3ed87e70a8e11947f148e9a612148c9a18519005a00641f480cb017a130c97a86cd268e4d24474934512b54d2649e9345898e4d129a3c93912da255c256855d22cd4d162b18095012e269442881e30fc606b409184e4a6874c2435286c50ad24c2406480c70cb2199c372839707594d0635186c4a67f032499ec02b04a5269695885a691d312b41ed8fe291834c2446088e913494cee10683b49f6709c42268fb2a6731f8c27149a591da006404c802b046a3d5413889a491d34ce42cd88e89e3315b478c48c191824ce604a80970366048c80e883b0efa447299bc35523e54cd617293338f0a211435d53218b964c2e405878091e30b3c17248ed812a025c99048e98d9a23c4985911d24961e1447688e8a6631224391532f8fee447a98bd07522314c2698b9308a65b0d941c8532ba65622cc30688b8a657185430d89b0a653087c88c532790761df488c53258b7a172a991c09b012e15f42ab5321841206c2925c56310a220bc3f1924aa62f0ca49798209262e0ca49798209012a025c98e8e890366048c16782e50f0a41d499086cb0da215842ae895ea64324244c586cd105e15944ad531d812a00a400c809726394c7e26384e4a62f02540148019012e237447882d126160b943c29317263b04e40d953178d9a23b6744931711d94c2e04a80971d1b048c0d94e898136025c9854e7b9d0e358c73d82ef04ba3a341d28e88a63711347ac53198d9a4c5e2ae86d0a62b16f41389313889a18da988c4e5261f0b94986c7850fc94c2e2668558a613025404b81b1260f080419845e18bc21a42982c8352607202c2e45301903618d297fc019005608ca91cd2390c694bf604d809709a216342ad52fb8d9a208296fc6cd25bd4be634c92f8a0f341e442f52f985ee1aec380c70110894bde2b68548a5eb026c04b90b282cf4bc40b392f3812a025c0d852f1812a025c0d952ef904e217a976d27309c54bae40388210cee172a974c2ab04420952973d14325cb42f409f52e3854a4b5a970cadb158e0f7455b52df84e2212c87f833c844f089c1148690a5bb1a441148350a5b71fa43fe85a6a5b30244147911ea5af086412a51f9878a47e296ac0ff07560b2a969c489077e4b462ee83faa59f17741fc52cd8126121c40152cb853a072c87c52c98d361b62963c0ff03a60362962c2a3043609ea8d8c0f92361406e1cf87a30f4a1df441e901aa5870124041416d82da20e2960c5bd0b9d2586960893307be2582960c3e107b6250a95fc46508c6391295dd2bb06654af6894901ca577074495c5213a4260fca95cc51f04214ade25086e485f304040798e4a85e70bcc33a82f89d5f0a4414a8eaea56b061c19552b3838204340c752b190022142957c62f0c894ab604c82ad01b1116622c8e48a557041c0868e34a553014405252a7879a116a861c05d21854a9602b8232a5471cf40c751818382460439f818ea543015c01a529f81f20614041529d8b861ac4348529b891a17541fa529981ae031412a801d010949fe24c927ea1c706ec8718142a52f075c1a482ad071941b61a4906ca52b18d4949c35504de0d2a948c6710dad4a3e28a851d07d14a3683a87a4a5170dbc944c2d706954a1e1b2901d2042423a942c23f1f2d4a0e2dd85caa503169c4008862935f49443f386c71095234e1568394903f15ec22d43f1935e234c40f877307e149fe1e68404a4fb202440c527b85ce49e633f85ce87e30234048828887cf0f9c00f83f0a4ef0b3c93ac78505c549ce3f18850a4e315b4937c55d0b4d49b63ee880724d7172433e84e2a4d31334279434186ba0d02933c14d24cb1acc28952638d660c6a930c2cf06be0bda92fc835103618da92ec8150ed1496e2b4909ea4b31e4c83a911ca4af08241d7525586aa0d32929c19f0aa949462b6854aa49f1a5435d524d8ffa1ffc3ee924b907a139433986baa49313342a95247833e49162688554a43b157c90e523f8ca2193c06c923f098216da921c65101b14906896839ea47f081c0fc80d8a47b1dcc144523b8d561ba291cc81b106948de1aa839ea46b06040d752338da219bc35d523190960b4487f8342a45f1634374522d85a20d0a915c21b04f948a60498091243d489e41e8818a44b44a435d46e18dc20d32911c7eb244320f435d49bf892a130406c49af812602444d789bf243f16f431b521d898e153288bc2ad0692445a90dc6ab0dd9486602f87b721e642e487c800b04893c6e049848910053bfe04a80f301b13b6619c836c9daf3b5c0e08efe9daf3b6476b81c91e353b660e381c303963b6277fc1c503863bfa8b2c3f522ca01e282cc05d10aa41640a25217807a039c131841900f1485601e840d07ea) (q (ReplayFast.packedGroup 6 0x3a2c091886b062e0c7409c835505ae14bc47f892127561dfc88e486b8a46033445780bf02aa084474386c3063e01a4033806500c6016443593ab11c63cd47948dad1db63cdc23f82ef01d204f479891a11e720a7c8634e87915e0c7c75085230a323a1a9ddc06900c64f02743c0cd017e0554108806900c6008c00b81391d0e4ef49dd93bf02ae4f066bb840f1ae13a1e0118155002e04e406680bf04224eac49b8e8711494596009800522c93a1e0958e86a77f01a403280631b22103c6c453bd80d2019420d84111e16056c7a153bb80d2018c6db840f1b613a86293831f1d423b0a9dcc6a10d893b0e29393ba915f22bc761832927724eee2918884a7733b0c19488af1d420c7a761c5191d86008c00b93b78a4e04e29d7c53702714e9e20b8f029d873b0c29388af063e148c0348027002e2214773c411082e0fb47f04ec38a4622bc03280631d862214100818a9d8722bc0318027002e149c44583ed1dce2242750c88f1cf712b444448af863e01a4033806500c6008c00b81551cf61b0c457831706de146409c85231d423a7c7568ec3272e10246fd539780c637e2761c41702b23bca756c0691d5a104420b8ec49d5b01a40318d71081235ba745c06500c63a2a750c02302aa005c09c806500c624fc49b88ff0ac604ac3668ea11cfe35aa750c1e3134923ce2ae86da915f146473d8ea11d5a148c0138017063e0fb436188f3114a018c4558ee7115d23ce3128027002e0fb403480631d8623cc9cb823f1bf237ec2048946a72f018c4718ee787be37e2761d39711553ab618f8e7b1d421b0c01380170a460fb475688e3114a08fc31289469d5b01a4751c411082e3f82750ce7b0d863a84033815500ca008c00b8ee702b204e47514ea180ce018c6e84e9f804e005c1f64e7b9cfa148c73d4e7d8d4e0c943624e7b863e39ec43d8e7d0822018c2078017004a08cc6e64e7d80d2018c73e91b91b8939f60aa806900ce019420d80731f4e3b0c7854e7b91c639ec0aa806700ca008c00b8519126e04e40958e9f1cf939ee0aa806700ca018c01180170d4a14643628937114a04e40958e9f1d5a359c131815b1d420eac73d4e9f914a018c00b8025046635941308e9ea74b04ac275521585de227a8e6c2cf23993d3e1dc9214935b019c7a748f391e608fc4d65399a6160b8a9cbc97b047e239a2d5c15b10ee4e9443e431f863e148c2d54e8b9cfe3a2c6b5806500c6454e0ab8d829d17019473f80631b5939fe745815b02ba39fa745ce8b02b23b6a77cd15304953b560118017027116ae28c81550046005c9d085ab1daa04e475d4ed580ca018c6ff889582b23be22d5c1550d864e9c9d78ed511490c7e29188950b561afc361939700ce019401380170a4e1464447889b110a222c34d85630b4a1fec80f908f06aa0c7c43e887711220fb411f83df1f3122562d585270c4a224a2d5c5270b5621ee35286c48d831a9c36245ab802e0094119939711361b0443b93990b5621ec441832510fa1a741678895276e1b5a44ac06900ce18ec30388930c7a225243dc2b9113601a403386630c0e224c34d93b910fa21ec432908e90f7019c032887aa7730d7c4168865873a1e863d488648b57223c3d08883064a21f416785ab105a4ede9da885c8b570b3c1aa83b103c616ac3fe93b58efa0b8a3d0c87700ce01941cc832b0f4221ee1aa835d06420b5c43f47a180d2019c43d839d0f42407c84786dd0d3618ec303889290f70af443d53b3833e06ba9d8c77d05c94eae49f888503d224829d4c06900ce19243035397a72e1b0c2938523275222949d593af0a323b5643b80690046005c455813902563b342098ed4a75f22940348063004e005c70f8e2b081638549d6c51907d94eae29193a09d870c9444f88770d86008c00b815b02b20bbc28c81391d260e9c76153a9a72e1b0c29193a8a74f005c01293a6a753005c01293a1274f08cc9cc53a5847e224a9d1c25f1b794e8605f80d109854e7e1ba83b09d0f019c0318e931d0e09846b1539da61a44729cdc06700ca0e0c16b8320a733019c0318f911e9e09846e45397802e00941198f730d421994362539580ce3d1a9c9c25d1ec14e460348f6ea373005c8dc538f80ce01941bd8316a71b1114044538b8e161ed420883f3000e01da9c4c29121691bc63788244823f047c08a81aea70f01140788082a3a3012c8e85385a0ae10129c1c4a108094e062f792d6a38f031406191c6a6ff1ab4373537d86ea16340d1537ba146094a9bcc5430329456e0e582a122b544fe0e0913ea23f01740e4911ea6ef134c1ea8690a6eb154482e5373852e092a9b8c05509e20fba997c1c7028946ee0e0810d02ae46ea3b3c0f101090afe03085dd04eb024c317821504ea0914997875684eb0afc13a8767265f1e7c32142bf857e4cbc321536fa4821af29b6c11303454dae24e83d508b54da641a881b0c654d9e40d87eca6cb20543bd53639076201c2e453618c924d7e35486e4a6bb1a5c35b535b89964d663598690a6af011c043527b87be49ec273867d0d02173c9aad30b05c949ee3f087e510161e1493d53538b7a17229a8c6730cea4c429a7c6ad06f61ba29a6c4d10aa649fc289534b8c6642dc36b44df8cfa137c2e75199836246640d753498c1e16ec2e48473268f1f344064479906a1f2c23c51918aba15b42a350bb8036) (ReplayFast.packedGroup 6 0x35042d788691fdd35060348023002e350478e488f89da0f042038069004e005c44785af1d22060429683ed1d463f8a748c3c109da3a0e28a8ed49c074ccc88e4d799e76104479e4d7589e23b526b6d0090b6a3cfa6a1c4f110d135060c08138911f101c28a888e92bb19ac7e8488f9d3e3f94434c1811da913b61e08407004e005c8a48d43078213b4434888f00c600948418dc2911f350c4ae486d9c06102c6fc4869880e01a40138017082221a49e191491fcd21a62038027002e4524206841100d2019c4568073111e060478e8f990cd621a2276c3c110da350418f840700d2018c29c81811bf63a8c2764d419ada350c28d8d409adb21b46a1806900c638444aec99d07ba2572436c86d078135a633a82e49ac70bbc7ff486d880e0f0e013801722910f0643683c100d2018c6b88d431a820f0403483c31d9a146c75684071d3d21b61e0806900c635c41e18ecd0836105c756840710da14b474f486d80c601a46b880651d063b3c2d88e9102b63b4475c86c31132145444585830af2226c44691230abe20ec3ee84ea878701a41e08ecf0b5e350c1e083c300c601a46b880671d5219ac6b48eb2878701a47678ed10b5e0c7c43689a687830f0420383c32742358a6b4c25d1159358e2088e9c9a83223c03988ac8787101c1e0840d0822009c00b83c3251e3b221e1c5150b5e4ea21e0c3c10a3e0c7a1e0c0631aea350c1e08521134e0f0c6bb886d8c3226721e1cd4300c635d41e08d6b080e009c00b83c31ae63ab42f0c51b07d90f0e0aa80631d5e061c6b143c180c6009c00b84f509fa0f042d78d73251e3ab21e0c0631ad6101c4d3886d1ae64eec23f840f078617841e085d30c550f0643783c11341178606680bf00c603b40778d631ad20eac10843c380ca018c6b080cd017e071c0dd8d6d26fa358a1e0c063078235040338d6700ca358402c93cd05e235e416685e08783018c0338d67053e0a446bc86611ad10bc687c90f307f600441e183c121ba0bc49e553cd8bba0a7c87c90f307f600441e183c121ba0bc417693cb8d6e1bcc41c4eaf80ca018c6b081bb00ce359c0348d7100b219ac32f8d691af23abc075848d0bba4f241fd800d0022430a9e4c7b521e617ac87c80092209350e2cd8d42a78f102c70a51db8cb238b26a1c4ab1a86101c8ed53bda1e60fea8edc063002e00949d082331b91350e9de8407095600946a1840d210601a49d08f889a874ef4203831f1a86476c25593c727423e029e3d3bd004a420a9e2c5bb0b9145c614e9170a7874f14203831f23b64f0c20693a120154f16203841908260c7c03491db2742400a9e1c069274240429e0c77d05d14efe30c88908c0f181c3428602a77b12ac20393a11d3b46e474e516d819a02fc8b653a99d3e3b1a8ddc1bb1c65350e255840701a202fc6a184c31d75350e2558407063e01a46a1853909e23fc678e86651fcf3f9c20c840d1fe13f9e7f084131fcd3c767f68e7b881a3f8a6a1c4ab080e009c00b851b09da103443683ed1fc521b620393a090d309747e344ed81a202fc03484c31fd912ae255886900d246e47b744b1a1b204fa255c86d082e21a425584b1080e0c7c03480651a8605542768e7b23b63c0c0ad8f3a9cf7033405f806900ce01940138017042206941d383eb1e063e7c7fe88571e3913b66a1815510da105c4348407063e01a403291bb02b23c0c29c84ed1cf546ee4348d4302aa101c18f80691d9e13d429c8e7b804e005c1f584f29a8721b420b8869080e01a40138017004a39ec28d83ed04623dfa4b3c2ef053a438a436c4ad10d2018c0348e2110da12ac258896702aa06040c38d711b62018c03480651b1206ec08380671bae034406780cd21860a7c14b829d052238946f38e091be61b8c1d28599072614ec1a491bb1b41259e034886900c6019c6eb80651b1212ac25880cd017e259c6d88211074e38240e382ef053a215c6d081a7034a356c6b8808d020e43724b3c407063e01a4434806300ca362425689671c46105470891db1ae2055c444496790d2168c256860b00d2018c6a1831f12ce44a689486bc8def1bdc1fd537d874e0842434c4090822103c203806310d23a8470c51db830213c429c51798d524ea28b6c1870421431e8bc84509e731cf40c848698812104425584ad09620c7c06880cd00c6008c7988df91c2e21a479c85990a3613f48638d9f03464e6c32c832f26fa1b9a863c6d300c601946c380671baa016404781c110ae381c3718e1b053e45b279cc0631c2e133479c8559218b0344013845a9e7314ec03180671baa154470983bf08a21f0c87992d30cb2386a434c063081201942088d87080e14e48288155030213f46d78ead0376041c882872d0e6643943e087f70e9221a429d91bb1b3e154470983bf08a121a603180651b0e06ec0338dd501a2033401185990da63ce46cf81a3273607b443483991c0e468470d829f0bba191a79cc08f10ae4314703829f0dc6386a798c4071d413b9e0e090c490d30164177829d10d2438a761d3b510753a86013801707d53a1e06680bf02aa084474548af8142476c09746bf853e0a4470286611bdd0c7e18f8e870d861afc28c840700d2018c0138017115e3b9c6fd48af880e018c0138017082210241f68df890d73a8c6fd46bf9d863a1c35f86c3115e033405f806700ca008c00b81550422)))) (q (q (ReplayFast.packedGroup 6 0x105c25581ef0e92441c3948d55206a3bac6a28f9e9aab01a40328fcd1dde351674f810709b204ba0f6c039024602fc0f681b522824e420f6c0cf017e47bc0f644ab8b3612aa0f6c40700720afc6aa84170836358c6ad810703da0e646a24d6380d2019c3338fa69ab701a403286671e1507b60ae80e5007601a40dd912f03da0bbc3a48ffd0e5204bc26c8e9e9aab21bc15f803900d2019c0328fed1f4a3c240838d4507320e946b1912e9a8b033c05f82ca915f041c8c44871a31240d2437c3c10072048c0da42bf80d2018c01c80651bf6362408382bf1b62055c0dd910521ca1d2443788711c3e22bc06f83c11ab522be2cd806300d201946c481bb02ae07ba438c59b00c601a40328d890376041c0ab910521ca1d2407681ee90df018c03480651b1200e46fd82bf1b6206ec0838157220a43943a484072742387c07681ef0957168425540158122085400a44ef81be028215fc06900c601946c48107080e034405f82bf09de130c70f44efa2da018c03480651b120e9c70481c700ce375c1d58df305220bbc07784ef21ba215c0468da1034e356a277c06300d211f48628e1c857f061c2da82bf04120cd215fc4070d8614ac74f8d6e835700fc06f88ae8073101c0d593a10071079e26584f2807300e4798806900c6079c6fd8df9081237fa0f3cf31007235bc6b981ab057e15a4203806900ce0194031805903021b0c6aa85391afa13bc6b885130d5e1aac6bb81e71c4a38446eb8e1f091e0a7c07685a110de26741ee84b483cf3cc401c8d731ade06043618407057e15a40348065035614e427785130d5e1aac6bb8d551ae235f4305806700c6122c74081e7081216846ea8e1b0bba26820f3c06700c601646ed8d451c5a17744d08893138621c40f393cc9aef034406786569ae301a40318daf1b6610246d84d6f80d2018c6ae8e111c3e10547114d5d9b2238642048e2a9aab0afc2b4806500723cc46b981810356101c03486c320a213bc80b48698812376a20ecd5d0812356213acdf1081237d20d5c0391e620afc034806500c601642cd841d04ea21a47088db11b1235c42da81c91c3e06ac24084151ab6388c04680e308de199c6f98291096921a6032806310d2361c6d781c90b6a364470a8ec91c3121a603188690b6a102c6b38db690d3102c1dc84090916018c02c8d731d0236cc71581c9035635743338df50d7e1ee41fd85dd23b51afe046829101c21c9213ac41d00723cc415f806900c606fc13a8dfb1bf2122c4368409077237fc43486bf0782355235fc06300b2023406f86bf0e4921a603180691bf6122c3dc83fb0bba197c7024275883a00e479882bf00d2018c4348e1104ea388c0f18d678ad2359a13ac06300d2105470f81bf019e01a40318059004a19a432d90c51be609f47128e1d0522379c24785d704e921a628a82bf0ad2078c798803900c621a46b7840b1ace35da753c06900ce1abc3024e8180ca018c6c384091b19364620793c692eb101c4ba4d7380c63ab46b94d678cca16da6a0c06500c6361c204840b1b1a19946c8441d8072019c0318dd11a82359a01cc06900ce3a0420e8417083200e47d286651f4d223e17788468073107420c84171d0201a4012888f1d4e00e410a8eb10cca420c7c44eb1819e01a4012827d1f813a9e0348ecd0cca3b42447c41d082e3cc40348ff08073107420c84171d02101c0348065030200e478590111cee3d0c0ad806910ee09744474039883a105c74080690cce199401c8fd29cf31aac44d4e778b6a4e8201cc0cf017e01a400b80250cca1964862827d014a403c8098fbf007239e220ece811e6201a420e90030836401403480671f3e033c05f8017004a199c32c90c51f9a09f4052900720023ef473b8215007318bc01c441d880e4e840348f311d023f84762818100ce3e7c0328f030b6a3cec0ad841d04c221da20ecf311d0201a40328f030b6a3cec0ad84a71fc23b140c09005083a1b0c3dd88991d1f210435e4e83a20a15d43fc87349d033b2c208840d1e620afc20380d1017e01a47408e83030214842618f1c9d03122c033806500b23b1c7408ea7274207242da866b07823a3c7588e4502b6023479e4e83882210347988407004a3a0c8418f809d07034405f8e829d97104c208840d1e62101c06880bf00d23f9c765900b03023a0e74184c2a13b4a3c26150178a261acc1984d7d80ca018c0df81c91af912d639287d90969402613890169fff01a4032868b0d0a144a7eac78505d13f4684e82e49e7b039c12e82911d67200c8618705000601d2748c215216938861748d75a61617426a1c2970e99223e3348fd489db0fac6ea43c388d211421e0c01723050afe27683c100d2018c44782bf0b5e380471081810cca38bc20583c2857f223c1e080631d220afc7148e01081206041e1cd751c2d0afe1e084ed111e3a446a1840700c616c47598409057e06042968e9f1bf10afe15f806700c635d46ea42bf88fe019403183c31c32361c6d781bb057d3b2623f8063057f3b246f282970cb243143338e1b1c260afc6f84ec9819e009413e4eb3911e018c1e084ed1a8237fa757c19f05ae0d324bac96112aa0f744ba4d4380c6103c2058e151a8637fa754c6ad27353a4644784ed1d220f0274ec55f263d3a4603180691bf635060c08e82911f13b41e0888f0a2a103420b83d700d2) (ReplayFast.packedGroup 6 0x2272458c22f011a024c732489d812602340488f4d119a22c46bb889c919b371c12e8f64918f16fc92f481d9196024c04688d1245220743e6847707c20f744668517118d3686344834a918702340488289118536262798d8382460ba26bec2090b6d35e60cf886692cb086412948cb92c6023404888cb12ca35de144925d245135ce16b83189ae30dec9bf4d6f8c224a0a6b6c2a504b11ece3d98001001a484a6b3c2ff04ad358e10c82569abf200c00683f2848f45941234d5d8d620c746adc68d0c0935660ad91709aab039c3784d458d1e0c726a0d0bd00ed26b61d392ba8077057401d920892eb012488746f1a2ca1bc24b0c4a303be1b8c2cc48af842a4dca44ac58d248922461f092c0911310440f6486f87c20f7c55a486d99ee0f8466748698e62050a433c4cd0aa91eee34883c90e93171401a472b86a20e5a393c5e727051c5e110906a8bc303e49c644ef893615442cc44ab8232443220ec6af0bfd0bc60ed839485db1a1434590a3054a095215fd139032909d614980ef2085042e87983f280731a5c2dd93630d6d005600a810b080e00e413a840d0826019475086651e0d09d600a810b080e3a846a04039880e042c00a8ea100ca3a0420684111e09005608580691e6209d4206841105da005401c8d790b6235b40e482f08073042c13a840d0822104c79882ed2016019c7d0803902b21d243338fce802b0afc0858275081a10442098f3105da402c3618039002a048c203872685db101c73b840701a202fc2618015007209d40ac88670216104c2068f3100ce166c2d782ed037603941788fa30e921caa178c59b007209d40ac810b0826103400a810709161ca428a87350a3e222c3fc88990aea12ac35e42ed80ce016479f8f2b1e820724245866b1e7a3cba13acf31002a00e415f810b080e018c38b81570bc209d425385b50b5e36d46d7840b1ace13ba13ac06302163cc401c82bf002a1c5c0ab85e11ae216c413a8e17081238a213ac03902160afc00a8f310e2e055c2f08d711ade09d43598209229909d6085848b039200e438b81571e6221a46b782bf002a17842cd806300b2199c13a82910e0e107404680e10d7e1fe42ba86cb0cb2042c7988869039200e4083848b057e005438b81570bc243741768d710b623ffc0318d910f7601a40338059112a18242ee82f113851eee20380630d8635742538e7709de102c6d745e18246101c2f0872783ce14e22f0c40700c61b0c28c831f1aba15a42538fff1d4e178238bcf31002a0afc0858039080e1c5c3dd87270a711eee09181e68e4f101c03186c32742357238bc0150e2e147c44c4717802a3cc49df8039020e042c28a888b0d7a20ec3ee8717081211fc389859b00c622342bc8e1703923a0a38bc015277e1af442087bb0a2a222c437841e8e27157c26384e28bc3019c03184ef0bc217646ed8e771b551786095897a89df018c7158e771b6d12ae41d855f098e22221e0c6d720421aea01fc03f0e8d04be95885ac802b00542038027002e178200ac891057e00e4085840701a202fc4578015098605540c3812f0782041c2d7852d12ea06ec03380631baa37c470b829101d6122c86143c180c636bc20586651b6d07be0dd886c825f0f0404680631ab2102c3328d5e802b042c44882bf030e35c40aa803903de018c70a8043077206ec434810700b212ac3898727002a37ac6e4812f07b613bc84c841c89571cb488241ef8216224403188af04ea0afc0c38d7101d606ec0aa8039095607bc0dd81070e2d25761759296915f224433486671add225671684091c3521a6033806310d23752395c1bb020e1cac394895d2019224644884070a424e82448c10b00720afc0c38155112246e420984111f2210444d68411115e40d43338f669123101c20680691d4235e2444c7dd09c521be1ed888890db03ac861474d8d1e0c8215fc03902460afc74580630216101c032874d1b06104473b88948e9b00e415f81591e62018c01c8123057e3a2c0858407272e102473b8dfe857f018c15f84070e9a37fc08584091d4237e23a6c2bf0e9a21bc39a87b90216018c6fc83b910da019c6e880690cbe3ecc24692d090df101c06880bf10e2018c15f803900ca360c0838dad0376441215fc10b08220afc8dc8f72857f00e415f810b081a01a4033874d1fce3e6481a866b1f8d1d36203886e857f01a415f8f311fcd0afe79882be8e53072488242bf821610340338f9908223f8c38290d1019e01a403180250cbe19ac7d98fc70bba0a5412e874d04fa3ec2085c40701a202fc03482bf02161ca47988ea31fda21c62da84c28e533cc4394486f81a202fc013801721391ca608582bf00d2101c3948e7703d91ca608580390246101c39481e720a11ca608582bf00721ca4361818710de056444c860b10e2145444548718d7a20ec2038961111222442b3926c90df01a403293a71e111ca62038e7683db07b420b8419202107b6801841b2009042e08581ec8e0f02fc00b80a483db01a48dc8f24821700e415f803b080e01a4033806502ba21bc0f68729016a06ec0de8ef51dd63c247778417083612ac81a825d1e063c2c38287070d8643443938e9f09b204bc007810b04864be44d3852d11311ca615f803902ba01a403380650e523e947848fd30e93041c4384729857e00e40ae80e50076101c034806700ca)) (q (ReplayFast.packedGroup 6 0x487a911d30f09d548864058890a41b0b5c945836f0d4e0c9438b8318a257007489552098ace47be3649050a3b7171489551d39f8e181c8e987172515474e3588fc70bfe181c1ea825108b6031424891a9859619b20d0c1a1070e155434386e8a34316ec88ac6972229424636887a90f0a0b8c33f82cd1cc618cc137863b069619b41aa9090a31318ec83e5181a6160ba28b2c61b15c545260f4812ea2831ea43ad5139a0b22eda7decfbd20393b0e1678ec30d7544be35d883b100e1df496084e105d1405e69f9017178543b638b8d72a1c70d541a5509d8d421b9284cc63b26d1425e9cc85cea11711dc9a385cea10741645c5507d857219b2835d3991121416616782e2a0a320bc40488909fcf3f9c1744fd59faa1b42826c8351036410e2df863d0c6540d693b86d0a04f23c45e250178d8e404e1679088a01f0b5c1b7834ca01b080c09c5007802a238a800c80d101e1e143f1900105cd4016306935c9e1b4d447864da1872a3682801c4d124c9376e34a8ddaa0031a042744db5895a36d27fec4df09c53fc6248845a9fcf1e0c3c287e30da219e4274403987c200e27edc3831fa71ab43744eeb8c4a3baa7e8d27309d53f3e256812e9f9b0b5c94e4fc7879a126422d4fc58c7a4b227e1cda10dd13f060c6854a9f7f1b242de90530b953ef61678ec29f671b242de93689f4f1abc3484fa58c3e184c57d4fa39d961aea7d0c80925813e7e35586909f3300544a8494d802a2532490c01512413a061af8e809f13075c1c94f7b80623d7600f81389e9b29c40958f4c9eb304ac17246ff82561bfa7a6d3510dfd3cfe34e835f0db107d60fa80d89e5f0e0c7974f318d5e1822797c6ad0dd93cb684591d69e570d748918f27a0fa475a792c7e31019013e4258e630fce013a78ed03724393c4634a92231d913c3e84686d89e1b1aec41d8f0b8efa1f746fa4f099a7e345c3638f029e0f20ec35e4f05a4e613a2781d0371d913bd63618dac9ddf094c3034eeb8d4617fa76cd07505d13b461e980310d4a144c9bb82d702a53b362df8e629d974f0441d4ec9898e4642763c6ab23f5135626a86909d8b1a848fd4ebf898e487483f84e29d7b1a2c289414f89aa053c9324eb18a6e433a756c61b20611fee3f387fa874346a41d04ea7a45a422c88c416d82da1aea750c35d18213a7e91087a49d371f943c288f09d073f4480e4e81a482407273bceb51d7e1b5475e4e6da0ea0b92733c1cd01b1399602e90e29cc71b2492f4e5f86460c5a72dc35d106d396636388211076448a72bd22726b9394e34a90309c5b20ec35b4e298876062a70ed30d05d1385e00a89369c2b10fc21486069c131a8437442c381de0b0a6f8c6c91be137d6272868105c937ce36692309be316f492f4deb8d8e379e34a92249bb71b249124dc98d3a4a1a01cc60d007100fe06f803e9b8f03a49c54db587ba4d226d9c0ef058936ae02f92ca9b23072482c4d8985323b626b3c48d2419267e14e8fda932b03a48764889894e222235fc05f0d7d25f62098d9092df07149bc4953891a4b3a4a5c0e323a524160869180919f157492848cd81da425a465c0eb204d231e244885a90b3072c42c485580c22152458c55d209922761118d66909f015c89b45e1830a1782277c1d909dd21361af882c8f9f077c8d0477181f62132176c5e505d91d9e3668904808b01143b34769814e1da406280a511aa007c22f4769814e235422e40a7903a180c052403b8076029c458447588ba116c26683c709e5029e01d808d0122029c062881d08b600cc00f84748a9b117422d803307a6494c14040a7814e00ec0468091045e396223ac2351cb1029e3b888cb0126023404887170c06029c253865b0cca124423a845b0f8e0f342a64603803a007c13e80d708b5029e38b8771014e1da406b82af08b60f3430147698e2e09f4019845b093a1264301c7690d92024c04886670c0e180a3b4c6c901260244336884f0c07231c1f840b38dca1bac34383490aa9029e05380330c06116c06b827e814f1c5c01d80a7016602c4046827d046a035c15782a308b60f347338e631cda354472b8e5b0822177412e86f08c071da438b803b011e0234019821b0452116c24e84991cce398c7368d511cd2394c72b8411069217743758e5f07e21b54301862712a51536303881507e206a62df8636834f1774378403b8ed206a401d80f701e616dc07a87710126023404881a71f8a3f0c79685a1119e35dc4cf41a781861dc438b827d04362272027c67d0a9900ee052804f012602447ac80a5009a013c022801d0e2e09f415682a3011e024c7878f651b8e3a6c7a68f7b034e097401d8f2683531da446680c501ee117422d8033003e0f1c1e98555103a06a427982350f9d233695480a5003a007c02788cd08be116c06b849104fa1f3a46ac19f1187155434783508f9f232c04780910f9e3c347ae8f5b034e16dc78f85a1133e0f844b747cf811e024c046809108ee3c443e387cf033e43fc3b988d111851dc64658093011a024446a89b305121dc43e6847707c20f744be85171295234604780912459233600f804d24d2117a40ec0c3018a09f4019845a8ed3232c0478093011a02442b4881d11aa26cc144876d0ed21dc483a87e70f9a152c23b899507ae0f844be84cd1b11207604680910d921b4491e881c913b024c0468e6501e2) (q (ReplayFast.packedGroup 6 0xf5482e86c9013611249dd85bd1f9a167c9e383551f0e3b429e3d077034a438e19883ae9f9b0b5c7e690e2a7872ebc625835f1a35438e8718ed09fe71a041679191178d167e2cf855d189a34b45db835f059e1a74918905910be1dec847853d0de5167e5d78d071896346c167869d06be48c43d2885f1fe6167c8474ed1a77e15746968ed11a4d4efe68a8ed11a3530f66878d391a4230f469853bb9a1e157469053b18e2e0d2a928d3a90d121824928871705620d3a9d4c351069a4e9e156827ca4bf4ce4093925f08ba12446be8ec908be0f1c1e993a69a1334242ae85651975497e99c845d1d8e4ce422f83c707a600cc22e849101aa035c093809b275216dc27981a504fa497a9d4d33908be0f1c1e98127274f13cc09186c91ad24ea42ae8565274e32ea9d4cd09274f1a547d14d09998a158468453a1895a16929cdc55d0aca30ba9cbd38b272315742b28cb2a71732f42b08d00a6f31864554535d82464ec29a9c355069d35a6417907509e6048c6b49224a69341a435d534785ae4d6a99ccd79024d49de4179231a0ea202417392310b9d497630d8a84a09b1b24693904d1a59495662c86c9209a3172736d225105e19d4736415f83d2057a8c0d18125811eee35787baa4630f5c09184f2a43b4c8417451d38a362992821cd2d2086349a740c35f203a3a0441c859f203e20b267acd230aca3332029c05700a613ca101d09f031a4952093c127040632ac9238cdd0ac2117c1ea83d30d9633bc67a8cfb1dde40d45d04cf58406049c655924719ba1584365882f107a401467a93611bd633f28b5c2bd20753e0e6718d6f15b13b4631e9043216e4b22101d24708ba080c06a845f20ba3b4278ecce10ac232ba777c2d70d4e1a4272bd07520b136865cc855d1735080e1018f1d024e491c82e844908ba117c06b849d0066007c1ea83c704fa4a2c6d08cdf19fe33c465685611f663efc31e860b1dde33da6d0c4911afa124494580c5014a08d47c18699059e127494580d708923e1c3648e571b42416c2b089169f072e945c58b99173615b47c78f831cd311bc73450539f7e2e7272bc6c90d6e20ec3be8da122d6420a6d0ccd919c2395c66d4c3d8ada3d5a101c203024e491c90e8c3d186e4aec22e8c2d01ae031424e85610a9a46a261ed21d248e049c61e8cff19be4174224845d08be32b406b80d5093a0f542b08df11f6609bc31e8cf70a9a17fc8e98da0987b48749238c3d024e4aec82e844908ba117c06b849d00660f4c1ea90530d2a395c91885b703c61aec41d8845102e1ea490f839f04de0d547e69276a463336c8488ca8a0a73384657856120a54876923812719e633c466c8ca7212315846f5505585ae0d4a7bfc35f239930f6923812720ba112422e845f01ae124424e803307a60f547bf8c37188630e42b68f57187a3f0e7e68f878d5e49427bfcf7f1f0e337c67f8ce90ada15747ab8cf70a9a10727c3c6c91f0e3f0c829c6c91096205480dc54d21213f0e2b0855d19493e1e6518cd719c21a547c0c56524493dfe3648cd919e633c467186950aba489272bd0430c1a395a7abd043216e208a7a6c2bd23993c769238ec89e134ce44064ec986ea1bac7e1849d0ca248c42304127824e080e9238ec708b9049e093851f040523562af856719651da682993528407491c22e8491024e16dc22f801f00621da422488d51e9a1b1c101935d0272157c0d9818d1e392356923812708ba12442db8ec903c6035c22f803304fa3c242af8567197235f46178e81203623545c64f09a48e1da4093845d092216dc22f801f0062112478486c9040604e40d9818d241221446fa87ef0256487451c4f09a48e1da4093845d092216dc76486c908be007c018844910a21fbc10181390366063490e8deb1a1d3b2695886c90df649726edcf871efe3e047ab9055081e0a6c94d8d67031f1fdc3db4127a48e063c093456b87b64bb20c7c45f08ba417406a8ed0824f491c6588449024e4d1c3639349098e3c2466092d11a3d049e2249247024e1b24658818f1bb64de42b58ec920a2330a9bcd2091971376e6588ddaa6e73f341ca927786961a24928c2530c11063e0c78cb11bd5049e224845d01ae117c019827d0d9232c419b9251251649dc9b99379024e49729bcc6c920a233129b9c6c920a232ea93bd2771a713b462938ed0a6d30f841ef8c689b6b34346828cb71a2636d46405363825613929aecd170d2a16dc1018a5502563e8a7a6cd191a7e157c2db82031e994d26363931f1bce345a9a3d31f1a3234dc66993338d963c4626392d09e133c44784531f8abe158c68252d187c24bb2967c3df09c54b2e1298604a577124422e52b18abe159c65d528990121e92943c18d04de0d4246ac3552511208e31e869b0dad15be26392ec8ad71b2481b418f9a1e157c46a4127898e1b247d98df1105e212c14d883d0fbe1f9c80284e50a8e4874093856b0ade191c0c7873d104549de95e8bbea4e7137c811525188ba035c22f803304fa035465886c901361124928884b0fce48740c6925fa3d641da92ecd3924123352928ccbb24123442658c55f0ace158c65852418abe158c684523d82563c32918c03304f9409e68c90270d96087a6fac82f20ea1f7c6fa522d831a0d3a781cb4d1d922d4a46ac6c91a423c0c687454d8c163efa059c8d50a9a1274059522784de) (ReplayFast.packedGroup 6 0x1b244d281e90a3228a25b7cfdb16de1b24428882f0f9a41d4a3384ad07ba51a62268472a8cf41645b84b6f8b7a1b246108c1f16de0b3c41792870d1e48c23dec5231fb6149c3de5465a7f232daa31d03517094cce2b18b730d96158c41790752666518682c8b7aa0a3158c828945fa6d215ba828d2090ac6307c5b9c3df0add1ef62b184d91eba1ef48288b7318fa34345298cb3095a1b24a2f50518ac61b2c82893cd28c2504c256914914c55186516944d17054f3651d944d172141462b18c33184a504c62847bd8f7a41446408a5524f704ac93d50518ac61b2482893cca8bf158c8a453cd947251745c64b73943e4f345b9945d8256404a3dec5630d96131c96886cb0ac6214441787e320ea5074a2c441f901a1ef420f545b9462450456053f181f20222943c44d0d96212c6f8928728ad489e22683e10e263afc3f0818d1036489c1a84f5d833e4fc4a2a92530ab24ea42c8859305be116c7ae80f2a8b341644fc54578fce20542a55455803a00bca1d5453835e51460d8804d809a04e2a27d23527715136167930ea89704ac91140b3833e02cc2ab54498d922142810c6bb20421b62a23c0d50985511631d8569213945060f491410da1510e24d845ca883134c348543f83d22692a1ec3db0add50ee09c91969e17320466e8a55095a04ac785509387b612b48498712a8731fac3ef8712a7e3067c9f854378a6e0caaa1ad197286701440d9530f82564c3c74e543198de2914a17c4ad2291152e22690290a9619f4a16c5690c6618ec84e542b86060d2a469c35111a60d329f8c68f09ae4ea400e93f0a46b061c91a4fdb85ae0e0c9b98ec91fb6421c83785091f3d50a62628558a84f04ac17453bf86ea4efaa12c39520ed508e36386c91a7d3c2e2b185a51e161ff2a10c49b08b5507ea0b9406a83b04ac74e540f9d9606348148a41203305349b947ad85ae0d341aa9019211d1bbe77592bd281d0f9637787ad07c9506e1ff841ca83315a43744fc18ad23f0266bc1e9074532c66588cd6a82f15a4a0ac6ab2671504e263844d07b612b4271847328231f2c3f0540f9bd62ec2a06ccfb195a497c67f540ba06e501aa04c12b1465501e263882aa32f06bc8cb81b2a28b05348a25031919e33fc76590311d9150162639028a8034dcca008ec8a8071b2c3648d04a8031ab41c182d71fb64dfc83785090d21335e66b85650aba328a66bcca50ac2335a9ffc67325d94ff662f856518e13bae3648eeaa7f748cc3c282e30cf619d491252f7898e4bda9fcc58d248d4fde36586c919b94fd634c8697173d4fce2b1855f1a0d4fc609c93e0a7df19d436c53ed857a0e72458cd07098e33a23d3c39f0f461e9c3be880120b22ebc5e388b1176d409e0639026910b005444253eb812e00849ef53e98ac613aa75fc55f1d7d4f8e9ea834aa7b34f8c9ec53e7812e00ac9d447fb889a12b43fd53e58936127484e47fb8aba16943fd854aa7c7033c13e53e181e60d340e881aea7bf0d341a7809927a94f7604b8099069d4f6e05e80c704224bca9ecd3d5006a4f5e0cd93a8a7ab0b7416f8034a7a7159484453d1a0ee0d3c06180a7042206c29dfc34f069a026434493be81e706bc0d980f304214f3e36586c91a2d4f3636586c9189148ce4229232a79715942ae8b8ca78f0a8c13e53bf86ea41dc1a782af0dcd4dce16b83830d5a4ec41904f2f85ae3cbc1c186ad26a70d2c8378690a6730dd437452bb90961f9c8145295878e116a92fc44d119d495628d8a56a45b16fc31e929525914646137922ca1db08141d8504da5161c5c3598d7290cb219436c5031831a09bc027502781a6077c83b48cf8aba1b2442587e7106a206c2b688cf2322063433e86730c6e1b6c80dc26f26a53e3e5d38561171d3bbe3b687a5073a0e8c1aa81e3069606d4137809d050d3b6676c876c9dd71b1c3658d189d1b20bc41a90750ede0b9c144809d1d193b2e16b838306993b2616b8383069515be365856e9d8f20843d183a29d8b158c2ae8cdc9cdb4a2c1b790ec9cd31a5434c8bc49bb713cc091866f8cde39b26dad1231ad340c441d867f2769167e33a9398824f026c09393391d8e167a4d7cecb0d79167e99c845f078e0edc00f803308ba127424880c501ae41742cf8127014a08d413e8d69135e3b246da85191bb536d628c8d28935f117c1ea83d308ba406c7f989af1d8a3f6c68b8bc30d9640d24d7c45d08be0f4c1ea901b1fe600cc06b827d018a007c05283c7076e127424880d520ba026c2248ddb1dd63bbc1ca84f320ee048c297818d204e26bc6da4ddb9fe6345c69a8cd11a7e1b2c6ed856d1cd23e3a80dcd051a5233043658eef0ac23f3681a8bb49ad3167c99c812708be0f1c1e984f302463f347f98d690cdf19bc7d14ff38aca157465b4fcd9a0a330436585611cd93f0e98592829f0f4f0442e459f824e1464093809b2672167c763d2bb0b6e117422f80d701aa00cc1e983c71afa13cc0d2827d275241dc8f5868923f5167e99c845d1d8e167a768d059175d30f661e85610aba330a61ecd070aca32e22cfd33924be049c22f83d3078e13cc09a803308ba035c13e83d5093a124406a905d013611242cf8c3d1da24a2c9e383551f0e4efc2de86c9105e212c82687e71fe648c2768c03326e61b2441a881b2036495261ec0331f8630f22cfc3d3078e13cc09a803304fa))))) (q (q (q (ReplayFast.packedGroup 6 0x32962b08f10940b1ef405985190d9232c441a880b140a47bc96083df0a46318a502cca50a464b041ee8c7091231b246588835105e202c83a8a05112241645c74c2787fe181a611c2d7276235ca5b7d24119d52cde01793d695932b2c2b08ae4940b41645cd49f9813645823ded24709a2067c352928705be162c9fc858f228e149c56444c98422514a059c4c9241a149c4fc80b31776298c16792dd0a3234349878cee816727e42648527241a02cc36492dd0a32456450286c9166e497c3de8ca6966f2ea4529945d19b1281641787df1a22299ca0e851919e527e6264920d01664b747758a0513f23fcc293920d105e41d43ef8b3716de14646114b6fa83a2dba611d059174127e684185bd0a4e1464425882f0fce1f7c613856d24be3d74263941d25ee063461189f8984f334c6134f0b859e3d62669d07511ba0ba4167812b13f9309e72b8b989847208442e869d105a408c1aa8c22940b02cc96e8eeb0992483428c8527165620bc83a87df184e395c502941d1749309e52c942719c12d5e2629230966f41645d64b2b8ac6157467045d1831a06ba20fc61d00e6107c2e84ac988b6007c28c943a94f74a0484749058b7620c236ed301216e1b72264c0b325ba3bac2649391120a29ec564856d1656497c5ab8821109621743f3884d17760b5c415826f15fa0af48164b2b8ada50fc2938a3a9593333469b8523192e504ca178cf30a36299a53dd3911966148c63e84ad0a4e3c2a482cc5118aa30cc92f8c44899302cc96e8eeb15921574613884b106a1f9c40584c9120a497c2918b37165629ec585c3dd16152cde291856d19a6146459b4cd38a4615749999093280e0634850945a966f31dc1ee8adf161718742e849058aba212c3f386d10f0a1dcc5858b37120a0b5c4158ad104de4a42585c56d0aba20d440588210ffa148c7df92c10a4e16944d2841503d2289a264cac90aba02cc96e8eeb106a202c66984c90a46327c1ee85d10c3a2c2a264cac90166157496e8eeb106a202c66992090a4614642648c7a99a7334c29192c10a3231b41ef8cae984f02cc96e8ac90aba3bac9cd856d10421ff4828925f0a464e8461350518a4614648288c2ca737148c28c905118854a4615e8284985f0c9c3624c23859a0d32564d2dd01663bac5648565106a202c611852319020f742e8861d15d5308e96e80b31dd6308c56485230a32149c2b28eeb106a202c4489430959332dc2918c6121063efc30e8ac898474e6c6178c490a4620d4611880b099120ae2b6855d06960d441aa818d0db619cc4154ec7948e07a476351918ada20848c8885d2521428635282d7064e428438b8350a32315b42ae8821109621743f388150dba4bdc31a835523214f462b1812b1fa94b6e96d9406a79b201c9dbc3d70b9d36862b18da0a6d32134846d08d20b103ce0d780f301a6074483b486190c24c062de863490c3206440d907510c24fbc1724ed99db20a2296ec19f0d4a491c268858b0ab24a1c22d82df003e465c28c93b6a50f4b749d447698d921da291bc773101d45662b1855d19b143264038821264a3b12785ca531a1a1b248a44cc9a0b24c2c9924a2ba7324c923fdc6cb0d9234323e3c0f90369177e41a85bd260112a611f85de88e7421c2518e0885f701a48d240b39fb61a8429180b3277e0dd499c818d033e421c2b4863b0a4e146465882fb08e612a463b93f7145512a62398f0b212612a49b48c9288e7332465b945f19550bee65886c905f611cc3e38ca70ff633623e3ca2b0f7b4f3465944738d92319463e945710950bee36482fb0f7a3d7425683dd08e640d45cc4473889a515c3e384729ebb40d45c547bd98de317c2268fb285f71b2417d83df09521ef4515c4ad22cd1ef681a8b8c895350e4a0342fb8d9212a41f082fb145615360958fe68953502c63042fb87c2113475f40b39fb602cc17d8cc91776159481a86cb27f2343217dc0b30f7a0bec9fc939085f73f6c28c86c9206a2e72059c2fb01664fe47f940b385f615742b287bd1fb616f4254854d2106067c05985910b263d7474484cd0ab23f1c23a845b0a62048c01983d527a24ea41aa86e3059a494417287810efa202c3d19095147a183c9414f5d833e3f6c5c58f5d059e513c171860b2641420e28c8cb08a9b4fe461744a985f615742b287bd0a463f6c9fe8c1f18c224d4a3084cd1af2067c3be85590b261e8c2988a2727a207a491b42fb8f7a148c7ed82fb0952153486490830cee19eca3283dd212d420e7ed9082a1933f6c2a693f918911536365854d210720bc83a8905095a45245b790590a622e825b7d0591401241682c8b928a9b40d45bb44a9a8c61b2c9fc8c8085f71ef47ed86c905f6153425488e187ba3e84417454d8d9220bc83a880928ce13261ee92c085f7148c3de82fb0b7a1b247ed882f20ea23840cf84c90a9a513a264c19f105e13242668d790ab2164422d803327520b3491848e1a0b22dfa264cf5d18dd0bee3648fdb16de0bec25484ad07ba11348ac44a98d9220bc83a84a928b214c484144a990421e8c0f489a50ad248dc70442fb96de1b247ed8337109620bc3c3881520ea48a4a30844d250e515c6f88fb3059a0634137863b05360d3c84e83550ad240e433984c928d6055448282fb10421ff42d289a501da12a40f290c885f7017c17d88e0a8d73ecc31d909d0ad2) (ReplayFast.packedGroup 6 0x1a3416e82d7177a1a74410885d0dae343c26388cf0c5a464236bcbbd0d3a34d40cf92530ab215a441186d71a6218ec7e392508c7f02cc0508d2102be34e469a83e387b2058e687925f1995028605080b302c60f8c264c56719850f8e05980a11a52058c8f78cc2814302cc0b1815f2846158c26480a116c22d7c2de83e30d1e1a2434682d7162a18fc5a684c70b521fac781844d167118fe0598b5f11b62d840cf92530ab215a4813858b08923d5c5ae863f20ee0d3c15787171f8e182231fc8db11ae0d541b8882d01b2217410287c9167206c41f0809d08ed0f8e0598b5f16c2158ca1183d9169a131c2b683e3031a4bdc3f587ed0fde1f7c40d8863283a48b44fa8b5d0b522c541b783230d62308a2d4c2cf0d3a209a1f1d00f069a2c541aa82cf0d3a4bbc41643d9833e4ea40cf8033248e1344084c58b08b61562050c16302be028405982cd0ac6508c48b40a18992058c2b180b302be508c05386db0142345c2b68821109621743f392f7031a403c1a68bc306aa20b2050c0b30db6508c19b8109251609bc36e80a0821316f405986db0ac6508c19b86d1109620d436e87850fce202c050826f10562ebc167869d24e60b9a050c563106a202c96083e307b20f7c42588150fce1b443c287730b7a37c431a8289050a18fc07080a10e221c6439d87ab0fb21144259856d25ee16a408482e88db7158ca118d1b0da220bc3b987850fbe5074539820120b22f1c945836f064609bc1d982b90509029e0cf83512752515410081b1014e42ca264c0b302be058c2b194230da21e1426482d721924a02264c0b302be508c0b1856310961f9c36887851042217426486db1a7e345c82c856d25ee2f0c0c687ac8db702cc0af942302c6158c42588150fce1b443c2882110ba132436d922d0dba414c65c8ccf23224bdc4158fbf0d6218ec0c687170c16180411493a88dbb158c8f746db8ac62242264c0b302c6158c0cf817b06a21b6c1378b5f1be21124859417b833e057c34782d705be494c2ac92f50b16163ca1280c30992116c00f9197014a05ec0d846db8166057ca1181630ac61b443b9819f06a209bc36d8c5b25222c2236dc19f06a24ea4114801d0e2e09bc1a682ad06aa4f9c059815f2846058c2b1882f0fbe224492391970ad2409c09186dd284a18ec31e88c307c21b6c33984e89187333c7df86b30c161802448d1ef19a9113e3b587a282c702cc0af8ce9168a058c2278ba3201e067ca068cde889f33fca1182cf089e3fcc66f444f859e067c227834f04de0b04746444f86aa0b040cf869d059e3a3436d826f0ad2230a0b1c0b319f633a40af8cff284631042278cdf0aba15b4a24903502c61fbc5d1943f05ae1acc526882b029a1c5c1a48320889f02cc0af942319fe33a40cf816305831594656416399f620844258fbf206a217440a860b17460b5c1a893a9245a09bc38b822919ee4c04358912082bf057c0b1889119c6347c36493f91a02157c26386ab05822ecc1c18ecb1d9240640c6826f14b642dc33886fe8583347c364855f2069058e448815f02c64efc0c6819f0ff60b042278f5d02c5113e8ac86ab267215a4227869928162ea2227d15924490b060af8163277e067c8ac87fb105e41d47ae90591739058e448815f2062058c9fc915882c72cfc67786c9187625dc4b99449105e208439c8801107a1e8c9fc8cd91a0e2e7476593731d92063409d826f009e11342279019148e3b1c0f49149212a0b0415d85a702c61af40e5841b0e35341e67788b18d9240d2448c15f016634846788d350ac61b2444893bf031a067c6879037283d22460598d350d9234842b188510fc64fe4687941d14ca40645ac8d350ac64fe468784c711221b245de82cf268a1e34698489198a61b241aa903b057a2bfa0afc15f1a0e22c49fc88911f9a4c7c9fd4fcda7f6157c89786970f1a340a448cd0727f2057ca01838311224c7c7e6489187064fe40af88909a0f057c67385bd11624fe4683878d222a3392683c383112122c69fc815f28061aac0598ce91a0e22c49f99083016634a42de882f20ea44e47658ec9031a09bc85bd44910961fbc40a8549216e18d2841c15f016633a49fc93f328060e0c10f91389e0f03bc259415f9e0e057c818c56327f51cde346841c82bf490405993f9279e3c1c2b1815f098e20bc42890750fbe1fbc39b91ef283a503c8184737a83a416453790191785057e05993f9279e158c8418c4b1da2208480c93730e6e295c09d812b02bd420e9fc8999132e1aac84193bea4830e0c05993f9279e3c1c2b1882f20ea4904940d059178549061c193f9279e43262b1882f20ea414e8f790309da3087c7685031a0b22e52747c80b1d1d3c1e9fc8f0720613d7635593390b2a0dd437393bf032e025c7548a049e0f414c9fb93fb1eba43247835053a7ee0e0c8298ba11d8a4af2829ccb1257a414c30d8a86a2c33d6435e50b78ad218ec3765031a7f24fdc0598cfb2062337a850d3bf06ea420e99c81970dce165450250318aba20bc83a9059174640c42268caca0a3183430d8af2a05f35bc68a4ff38aba245a7aec55d0c1a1e3466d4f59a05e4c92669c6a30c4a1b12502c65120e643b406c47bd9e4a4b02059c0b3140a334c50280b3197a1ef468085610a4650f46434cd38a32338a502c0b3140a1ef46608cd30a32339a669d4031a0a)) (q (ReplayFast.packedGroup 6 0x1a3c38c82cd0b7a1b2493b8c3d01660aec0b282d7176e1a3c16686c90b7a1c6493b87a71a5a1a749188819134e26a40cf92530ab215a42c580f3089211d49a590430c7620aa3d3c0b327f230f238cc0a10576059416b8fbd173648245c742bb8e320aec0b282d70f4e1fac4b9855d13073ef45d6497382ca1e9c16688d7a4ea48ca3f5c2d7059a1a3c0cf92530ab2126c23a8123266a4fe473447a78e320aec0b2868f01661faca1187a7057602cc38c816505ae1a3c0cf92530ab2162c23a8123202e159466847eb857602cc0b287190d1e1fac9e787a78f4e345a3f5c2bb01661c640b282d705ba1a3c0cf92530ab24efc2c8847519a204d409b8565065e08d46a4859c8e33059416b82bb0142057c73487190ac63b0c5d0471985ae18b67de8deb17890aee0b282d7059a1a3c38c82bb0fd618b2467d35525811b762b686dc8fd716f436487eb24ed230e34a8ead14e918b615d871902ca0b5c16686c91f7a368448b42bb8e32059416b82cd0d1e067c92385590b160aec23a8123033e156422492470ad24fe41a7c5bd24620b9c7de881910be1e0490f880b04de4c941a7861906aa427c28b8b8885770594923856927f20aec3168718912341cc1da462d833e1a3c2ac84490d920b5c16f862d040206bc09182d7059a3ef417387850da221862b18565171518b6a2981e30d9226942b18fbd174a1a5435d883b1072205c80f921f2036427a15dc71902ca05ec15d86c90d1e0b3416b862d0f4f15742ce462d8b7a1b2493b8fbd0aca2e3215dc15f02ca05ec38c82d7057618b20bdc0f302f51c6638c80a102ca0b5c166868f016616f43649231105e15743d38bae90570b5c16f82dd0d1a1a2409b8035080249442ff8347034a199c1d847198142059434682cd0d1e02cc6bc819f0ab24fe42c58475024611242b485bd0d9248c41738819105e1e043198565101618ec992860b09f6107466a8f57199d03ce28d93db05ae35e40cf93f90b1e03cca1281370186084405281b082cb059438c83d928062244461816505d61c64265882b0b7a0f64a01859d119e1a5443048cf9d5a2b22461c719105605941ec940309963ef47c7859c90570594059871907b2500c41548919a0a132c2ce85611981218e36485612575167e2cf85ca90c33e3c36d8d089057132c61e859c90471abc34887498b861d22388cd790b1a1c4238cc1650e3202840af8d2b0d2a36d430d8af48e330594050815f07b21c642de86951d5a2b643d6d12f1bd51c665b793fa8e2313340cf92870d661c422a4c19f0699080e30d8af883cb080c35d416583ca157436586fb02c9080e41d88390fd2407c10185488ddf16f475646dd9072210c80f8801213e169c1aa81e321c505b634a816c83cb079438c84cb0dba0f640b286ef1a321a546da861b15d51bbe0f2871909960f640b285bd0dde0dbc94586b326a61c5c3f6860b0c32186c3d68c2715711fb674785ca8ddf1c641ec81e509961b7437781648f5b183457446ef9f7a4f2c377471982ca1c640f287ad0d2a4d6c2dc84cb1f461aec091883b279a13ca3d6c1e509961c643599287033e1b6c7758d090b3907960b281e507b21a546f58ec50ac616f47568ad68e33059438c86d30e220aec26587ad0fd73ef49e542bba7f6158c15d4711833e1c44923471982ca079426587190f591f267de8bb08e33159438c8fbd17191eb62ce8ddb0cee19ec1eb90968e774e649604165814205942ae86cb09961676417841f901241d417482e3024619fc9db84f282cb028405981650a36132c1ec93cf1a2e495436e873b032e1e9c5d7928b0d6608bc576822704fa035c2cc87ad09e6145c1eb91d119061874039841f1f7e16746e547ada7ce048c09b82e927b21e0494e880b205d1e9e2de84cb059e48c461e882e8e77132c36e8d1b1a2e16f49e7900f069a4a1c5d783550d261abc1678d150f4e3f1236ec3750d564d4c9054165814202cc36e86c70e76132c3599287033e345c625925503d2059409184f307ae4b044058c3d106905968c082e90f021e0c40587390a2e4c940b2841919051e9e42e885f16ae20c239dc6dd0da61b1c05080b30e76067c6258baf24aa4f0c768936903d216743d3473b8142132c28d86d301660d341a888d327c24a1c1aa826f204e048c3578d791a2a345c31e88608dbb1b7405080b30f5a146c19a873a8f5b08bc05080b3065a146c26593e109e6145c0cf91d119062bb452b80731b7d1b7605080b3026a0cd436e873b814202cc26586b3250e308c0cf83831a351c666bc819f0b1a1c462c788d28dbb02cc0508135066a08bc36e834d27520d441aa822909963e7c5b08c5d178e3d3458646dd834a067c7908c4b03d2295a36dd373099613fc79742bb8aba36847408c3683cb02840af81e50576158c1ec8eeb0db60dbc36e8d19105e1f7ca0e904d064629c236ec5631f7e186c577922715a91b6e77585630db640d45e246db8ac618fe7df8eeb0c3640d454942bb8142057c67e863f16560aea31fc15f19fa16f40f280a1033e403c5d286991d5a2b8a0f2c0a102be0794316cb2b27f50aee8b28fbe83cb02840af9031033e0d44137834d06aa310c4c38b47130633f40f281eb8aca32ba0f2c6c91f7e37c442583cb2076183440a81eb03ca0aec99893008143057c0599423014234e46908cf11a6a158c31f868f059a) (q (ReplayFast.packedGroup 6 0x2bb600a88a495930acc12a4a718d2a40821e0c695078126d602f8f3c930f19cc271498397a60d945bc48e19ff61b547ee41eb8ac607aa46bcfcb04ba3e72467d2670a711ece03087b2918b015409c48c386be0d745b6483182a2499208bc78b10bd045608a81170d21207ea1b86c48fdb031406a821083eb07fc0fa47eb83a20e4a2edc5db1f2a09846f747c9a2320d7479647ad915a18544d047a7914618544934719a64e448a388d08d1e7d1bbe26b85548bb7097c1318dd086e7176c379437186e20dca31fd2b11e3918ce26288308c5b35d41714591802a2312233c0a1099a067c9d4803308cd029e053853d8a2a0282233cd79103e15621ecc0c301820e521c3c33506390b7e7aa8f790c5e3dc20b1c5bd0c65029e1c380a705ae119a053c387070a029c1ec8163130e260c2af862c814f0284053868f05be1c621c2c0a104120e14344853c87b302841c3820902c618fc34782cd0d120b7c16b853d0e320f642de86c90b22157c2638fbd23de408c34a8b9687b31a24104853d05ae0f6231fc38702c6119c1c280a70d920f642c8855f1bce029c1c283d90b22157c31f45918d921f2434a912f2449119e59b80a104124a2c1b783b1075e0b1c164832304fa007409c80a503690f661ec86950dde3ef454343d99f7a2e921c2c0a111da08241c2837506960ec4163866904fa35f40129084870f119c1ec82d7059a058c2c8898311ae157c1c3446788ce0f6416b81630b224fec7de855f0ace2e322c8c0a10d1e1e843f5446787b20b5c34781630142119c2c887eb0f4d16462de87a1119d119e47093fa87b3058c38884670f5a0f642c88deb0abe159c65b45918b224fea3d6ccfd07b20e1c6f5446782c6119c4da81630e22119c1ec87ed0d2a1eb23f6ccbb256247ba233c5bd0e22058c1ec8a7108ce230c5a344678b7a058c35a80a108ce4fec3f6856120b5119e2de8ce10d2a37ac35d8fa30fda20ec41e81230c16186440388171dde31bc96082b9097a19b4651863b08ce18ca538c3d9188630dc8488c2c8f4f3ef45cc471182c61e9ca00838527f24f9c38889b58abe4fea388c0a11f7a23ac38847a7a802058c3d389879f7a2e823d3d40102c64fe42de88cf0f4e23862b08fbd17151e9e0b193f90b7a233c9fb87a6919f1fb47de860d1732336c3f7c3830f191e9e95e9449105e20d45c587ef107a206c2269005243e2e7c13793611f820d42388c5830d5603ca36bc6db01411a0e3588600870f32ac2b08cdc82c70284388868f059a0b7c36b838702c61c643418cd11a2e0f8438992750fc91a0e3d3851d0d060d3e1f0834e8f4f41ac65c4719833e1564862871882c70284104897f19f632b42de871907c6337c226851d18f20f74467908b0246058a38cc8ed0412067c929857f0af6514c91a88908a7b0dd41d8865d0dcd0e1e16b82df0d121a3c1c394230fd60f8c47087a70e3216f434183e1172a335429e8c3491c340d45d1438781420b742c1916f23e6196c1c385b70a42081c47047a799a2345c5e183e10f4d25ce2c1936091c31ef40a9851d0a2625348d2482b86561b123f5c2d705be1a3c050819f24a615642bf857b0136509422d80c3003e466480691968f7b006409c92f08f4f416498687128f4315f4929471181421b5c36d83e30e224f3c3d08cd11e22345a3d0c0a10dae1b6c1f187110142147405086db0e32489c5b98c6a8e3347bc65c47118dae02846568cfb0db60f8c364851d11c231e236dc579248d1b5e28f80a08d071ef4389453d8d3a40d482c9369059e1e1429e8682832f065c81345919a32157c67e45878f421b621f1c3e30abe158465643e399be159c65c4385870e065c1a6434f87be31aa0afc3e102bd0b761c286510dcd05ee2c386ea82bf0f7c63040f3a47e1b92059c535065502860af80f3014202cc69082dd069e1a3c16682d717661a6499a812309e632f42b08d01033e05ec0d781b3040a4aa21a7c15f01e602841ec938a85bb057c07980a102cb338c2b38cbc82bf03cc05080b31a4205940af80f30142347c36480b31a424af436d8bb282bf03cc05080b31a42057c0b2cdeb1a45028607980a102ca15742b18d0d05ba33ba0b2c0f3014202cc69a81651bd634da0b2c0a101e6059416e87fb016634d436d92bd17750b7605980f3014234d43f583d882cb02cc07980a11a6a057c6778d370d2a0b745dd82d7069e34342638164869f0b5c1ec42dd816603cc0508fbd1a6907962b28563194d02860f282dd014203cc1a7939105ae0b34347819f248e4fe42ac858b08ea048c1f1869526690f8e7418bbe869f07942b2856301e6329a16ec0f307b24e440f242bb8d921bea0f2d3fb014105962b681e482c702740da40a181e602cc0b28d3905761a3c166868d05ba0b5c0b180f3016634e4050819f24a61b5c2ac858b10ba4d7423a42bb81e602cc0b283e31a71059607980b3136a26e40b286ab2141059607980b301421b2462981652776474c28b8c95285e332a0b2c0f301660284266819f0e22494c2ac82cd0b2211d409193d3199503ce059816505ae0aec0798d291f7a2ed2079c0f30e320aec0b282d7059a1a3c1a785bd0d921e9a1a7c82b01e61c640b282d7059a1a3c0cf92530ab215a42c5844908ea048c1a7482ba7f203cc38c85bd0d920aec0b282d7059a1a3c3d3cfbd1f1e49da079c0b302ca) (ReplayFast.packedGroup 6 0x952794c49125293bf600d8efc867f0b5419f4f01852a42c46d94efd80620faa774c28f05893b6e07e92029ac308841558252823b358412c811d01a6054a767c04702713b0607c82109d5748641fa8d69801a004c85a418f8baa0fec0c786428d6f0acc12c459f8d6e19c42cf46b79ad21ada259c47d09651fc62e184010c0906462ba81910e7a1fc20fdc1fb06f20eca745c78522313a161918201076539e602b8cd491af163490745db80d6176c46b4d558522355272fc69d20f220b26d6c05b22bd35868518256935717bc8fc472f81fa018c0ef872e9347026415580d892f712141df83f2828b07240a2495986464e3a469c3552831220e07380788dc320042b485a689fb008c00b852f275d0dce3448687033e1b84929432f865e220c18f84fd06e5220e19785690d4a0dce34986b30d5e1aac4a689c30a2e0dca36ec6a512590cbe36e8023002e1ad44698959110624843598517065e04e474349598dba26ac469c8d30f5a00544bd8d611b5a268c29289589b5b22342b68e789ac31acc34987ad0d7621143d486b50dba033405f806700ca018c0aa81e9212a08441d1832f1b5a3ca476d825d2429269e471852510f925ee4bd88d293471aac4d1497b8d0e15a44bd48d391a61b744d389ab8a4a24824d3c6b311a61aac34986bb1072407c00a89a70a4a238a4d3c84d134714944a848d38d661b744698015017e033410886b50046005c1978e8b0272268c28b93aa934713f479b48d391a61b74441816d06be1acc43e48d38d6a1b74359832f11a63a1c73c48d38d56005c011813902461a4c3d686dd0d7620ec3be86850d1203344d388d31345269e498889b13361aec0f4855d20d1268e88e891e89cb019c0328e5e821f043c08384e493430b4419f499d85aa0bd24c6c18d10652556206900a926701a403380651e023ba42ee8efc8dbb1b7449986a50a2e2532499c6dd0d661aac00a851711c625443d689330aca25524acc56d1275255636392bc927f158c9a449058aca255236ec6ab0d5e1acc352869309fa1b744e1837391ee0b3c3d689cf12fe01a40338023002e25342928899027204ac4828373248e265a1b9c12b0d8e15b4a0e84c71d563b3c1b987da920b23dc4e780cf019a01a40338919072e44741b2877b1d4a3b0480f85dd25911b763d686b3002a1b7447188e70a4a158c91e887c8dbb1a4c3d686bb1076005435286ab0d5e1acc167893f133a256436586dd0a4a24dc263890512851b7641d87dd0dba2614a0e889a8dbb157436e49598d261aec41d87dd002a25ac49d85630a4a223409584eb131a0f844ac499d89fa1a1c4bdd0c50aa524fe35d883b0efa00544bd89470a4a3c2c449490b8d5601a403284d10b1a144a08bcf3f022e419a456c06700ca1a34342831c8f5b22b43d689a7002a148c49f48ef80ca018c74282611ac11eb647789a10d2e1eb4716880711de26846b7899c91df23bc30d899c91df01a40338015127e189c30391790c7626ac4d19123072220ec1aa8817203623bc996890b0d5e019c03486070c761814346899d069609bc980501b80d2019c03290198d623b1c3468320a02f089c13e500d8bf62b226d9c2951b6536260e18d88980f1b1c6034c1b8d8e306a2a0c6cb0a81401615090be92cf017c4b34ffb81264cc27f9c05d21bd3f7602e93c89f9b177496990f104913f2e20b803d00ed3f163a9870b00ea00141224dc782b6371c20885eb0282004400192129f83023c7734fa38b0616da7cfc561105d195635486550dcd1bae33186ea9f2b16242db4f8f8202444a7c3c64f24853d7615492c69eaf0dfc1be80d8841f083c1d84f4d8096021a183c3070d213cf634792629e5f0b441ae877e9e3b192c20e4f11812e026406380c923d64faa787c55f0ace256a0ffc0c103fe37c22b7c55f0add3c0e2fc86909ddf08240da4ed1898e13a2765c1df07253b269fe85630ace318a763c6b10c09133e26684cf034504d6978813527b53b160e681a285b70b6c0d14bc7978e3172761c6b328813ab61ae8f0f223111ae23586369d1f09c41424e8d8af2491273fce7f1b5a454c6b547bb89961eea741c27122323a069b2863498371b343648c1a980f1b2c3668c0697d32fa45fe856117d52fa62ae856517d139a61ae8c2689930d749f642c189920b0467444c98ac61322662cfd71fca1b547f44b4d969a19b20f5c1eb19d6159c6624df1834606c266ac09b19a930b62b1856518591bbe05e80c9059506760ce86ee9bdf0a8c13f4ddb89a24d626e8d1470aad252e06b894a9b9709c419e4da18182511a696cb6f23c5252e06282ca808301044a54d2ba01e0cc2684c1d50232054a683c1d7034533561e380349977441465bc00910051dfe3bf82e2995f0ac412a4c4b8d3a49825e3cc1d06ae2f1a621c35d073d309e9f6928d2231308e8ff93830cd9042626b819d0212154c2aa845b033a415a5e2c1990aa9234e0cf935b11a52ede00a8ba311492ec65618af7095a2b4a3e4c2710f912ebe7c386d8975b1ac459b86909307230c4c14a9595262a9c1ab8ab295032a548a58a80974736fc9c98f46971b0d745bcc2d125bd2dce620835d17f12dbe06180c1072523864708ff889ab1acc26a4b3785b22cda5b0c05123052d5e1808690828f051c0c54b4d8186031432b4b3785b600d2595c49509852a561af83651529)))) (q (q (ReplayFast.packedGroup 6 0xac4dc89bd122239f41c9892506ba09546e9425b831e064c6e280c9003200ac11a825b0bb209546dc425b803200ac04c82352516032405e825511720b2c9d18db8831f064c6e2845104b617644e2818f0192032c32b425b8192032c32b80c90056096c04d8dd901320f0a228c0c90056096c04d809908a211546ec83c3878637842ea89c088ab17644e2818f8bb2026c01680190132148c28c894907da102c6f28e131c360a5c24283bf0c5e063a228c4510bb226c44e2852309d91146064802b04b6114422a89c489db252430e88b888ab00b400c85230a3225241f6840b1ba91146064802b04b611440b38d7e88a30324015825b0da611546ee86e30132373c04b8d951ba60ce40e0810d0136376422884ed080e25ec95187b089db00b400c84ed0c1e102c4dc93ad1ba913b64a788e50a4e1464443944d1271114604d8dd9077e121404b8d95005a00640ca84510e7d115604b8d950382026c6ec83bf090a00b400c85430aee1fcc228d0f307e6101c20584ec8787373c3178de0832703240638099012e378c0c983c30d121ac439543c388a211541e1813b1d7a064c064802b0c161814846860b0c0a064c6f191910d8a378c22884550c1626e44e88999117a18744a7915913521f0e2b68e0088a3026c04b85571bc6064c6d4809b012e182c2ac86870d161a3c302919122b21b144dc88bd0c3a253a1e1c5d31b8a114427f83c308a91d061df8485081611a486383f487873a2429d809b1b160efc24280951a9a00b400c83fb0f620fbc3e083c31b0d11566f18dc50196031c01680190b32243428a851d0b5e0fb44be894e88a3064c6f1809b0132025c30584511b2e37a46c08ded0a861d02228c4510c16378c0c98741018e026c01484551c4e1f0c0a9852713a215b429089a88f87026c1828dfc88ab182c6f181931b8a11543a0c0c9018e026c0148099012e1d0439581530a4e1a3c2ad89988e83026c04b86b1060a0c4c763868b0ab61b144cc4455877e12142e980c9018e026401580970d5e0fec3db90b908aa1cac34692ca8e43174c1fd445585d60c4c4578d950a863772228cdc51b1e026c6c583bf012e35ec2458543012a35342e9874108aa1144234872122be361a3a0c48b277a1f0a390c09b1b1602546a6802d003211a46c383eb0a5e0fba0c9cde30ba6371404d8095011600b400c8099012e381447e81671aae240476b88551af635346c08d8f1b16150c14c848b077e1c846c6819308a211a46c3843507d5064e2a183390f8a1d040c9472180c2038c390496fa1e60fd2480c8fd02ce355c06580c70136025c4868e891202353c8a38099013637a404a8d53005a006429983ed0b5e25bc6f24d4f921a3a2404d8095005a006404b83391a9e368c6d4853307da16bc6cf896f92fa3ce2480c90d0196031c04d8097228e3a2404d802d0032026404b853307da15642d7868f12fa0d4c480490d8196031c28f859890ab182c47e81671aae174c04c809710aa369c6f68339121a026c71383bf090a0fea42ac5d3013600b400c8099012e122c42a8da31bd20ce44b783fb07f20ee420393ad1c2525be04b809b1b4624363d8873d256521562e98095012e21543d8873d1b0a24346a78339021a25ba6c2c8550f6a1fd42f5848b038e026404b8d97021a150c89f917d06ca15da486c5d310aa43cc24581c700c2022c04b8299121a43e407080e31b32369499f86630c0d355e2e9809b012e382c6ce8d571b0a24347064d578136382c04a8d57005a00646d485330a560fb42d7897d1c0e3ce623489349b53026c06580c7012e451a486c1c1021a150c42a8f390f6123f6351860b0d8a025c04c90550c1639f406380bd003200ac19382332356435448888a1110223f430e89010a66243410881e91b51435600c802b0466026404b90d4a357006401582331b8146969ee83e89c0b378c4e88019013200ac04b8e0520aa24741198dc121ab364c19c8dba9c0b006401588f927ba247411983651b81378e3c6860b21aa4ee44e6809b0132378c6fe86490c5e38128bec099012e365c6f6885522fa25ba86ac60b0c92032401590d50c0d464606480c70132025c181872aa2f326e48b2c6111179457e016801912d20fbc2268e89133145660168019097a4a3c2234dc5803200ac1198dc4a2a700cc01882e0a297186c2cf51498b1a46aa2c3c35d0b0e310a89cc28b246e173a897c37506f60fa2890c807276a19fc2e650fb8d3243ec82c51158cfe0b8a878c19f201d438e0098244a1bf1c1403a50c98b764c12862c21b1cf142fe7c3916ea16f16548fd50b3825629aa7cec64d1f1d3c060778f0086870b44138834289531a7c2544efb9f3a3bec1778fdea1631b3481d50a185624dea848c3d30a9e11824a0c63b128138b69368e2c8c131a4430490a32121425e00e91c4a1230ac4846c30d04a5422e9dc9083a106421627d8606a1070ac4181937a9ebb128c7ae499d8d56165c374470186ca1a6430a899d0e02448a4cec23f13393d466e68f5104ba3da2774c0e704c63ba283cc5a103e136d634a8db4a0ef42748f39086867b0d9416a833ca0d302641578f8ea0af3f642ec8f96a0a70a7412441a7891a069a826cf771ec2097c7a350439eae1ba281bc3dd0b9140be00f8084a04f4cf406c502184c601f27e2c25d1f89402e12c82550616428a79bc2210bd2) (ReplayFast.packedGroup 6 0x214c1fa87b721e6204c3fb87d50c42188c6b386471e0e12dc2b288211096217440a922921f20d842b9909e90a70a5407785d5081e11fc030800d07f21edc87988130fee1f5487c86230c8e3c1c25b83610ae6159442943d98baa103c23f877721e60fe208dc1771c8104660db89151c6e44240b7811b023238d40e281c31c9a390c1d389ad01860f641c6858327c124560dc8e3502ee3422488ce3923263902486c08902e63902484d259134124060c4905e91fb4fb494682e2914f1b2445348f99d42314a472cc3b06ba2fd2461cbbf18aa0d5c60948c191822dd41b28bcc91830d7c1ae8b6a917b140427b86908a1b141c28690a29173260c5e348b381ca440a457c5250669229e36586cd1805221e4438ed308d2392a443c46f08c6392232bc99d0cad21ee2c7905c90ab0ff478e47f3803e10123e9c48f10051f161dd845388c612cc31787d30f82114a259c46309651ef636a8c6c8ecf0a7c13091508e870a6c957473f9eee1cae7a382611b7d02ce05986c488ab166422a80d88c63062476d40dd9ea203743188f5101ba36f2318c25f1b71176e3538c2e8b5310442048e188a8b03ec0c4808889db012c04243c381f602220c0c4cb1f4d008697a81810a36008404593fa86b3158449a42178d961b344844181830202840c092f5042e09de13b895f0aba256a13bc5610aca262a10bc767004207b430d9329122107b699488a0831f0b449874181804206040c7861f0c3222ca0c7c021128a186c45341818c1600640c080bd219e0ffc8ac4181a6560082045cf0f12da15844ab4029866a0c6a010c02906b207b401089991d121ef2010c35903da06044d480c7017a025404b86cb0aba008410881ad02463f52010c359004214ec0c089a90196031c04b92f301164f741d3837513a2166478c408b86b206044d4891d05a24bc409182e70f0a4c62010d2f306b206040f68021123a26a42ae86cb042e022c15c88db106a1dbc747408b86b2031c05e81ed030208440f180210a76022c06580190056236c1f482770b3235c41bd83ad209622f4806822d01ba063a13bc359030207b401083e913521574365934f13a215b44d2421786b22732010c6cb0a7626a406580c70042026c04a802d0032026404b83370e7e4f9c9ef93db25e623e4166835506ea0ea41d389d10b3215b44168e5f1f923fdc73a8fb510be4acc14185450b521d0c10b86310eca09da0f6c51b06b206040458981078627340168029003200ac0f68525270907b64b489a903da4bf44cc41ed8ac6504c0f643c386b206041e184558196031c04d80971ba10f0e4e689a913a226044cc856d098e40e44b44359811600b4014801900560d64291938486b3060405e8019018e0d642938211012a025c0d680290a3204e21acc02d0042006404b860b1cfa4d0498483c327bd060628f818111b623b41ac802d003225cc788435992d2273448e827106b226642268973123a24bc06480c7013602644e8839306ba3eda1acc0971d1907b61ff894e830345e44e2416784e211520acc1591d6904d6305841303d9022e045816703021a9c30586c5005200641938359027214ac09a4359818e02f404a8097257206b20c0c16706b213b40c0832a89db025404b92b503590d6e0ac8ea486b3182c43d41678c1639f41f480c70192182c73e8099012e4f741ba872b0d1213b206ec26104c63d12045c08b11da0374050891c81bb059c45e89cd04c61f12045c60b02ce022c01080c7019602f40649027117a0b2c19685da811724bc45e89cd02ce098c130805b019202f404d80950116026401580970fe6415448e82cb11b609c47c98faf1f5a39bc7d58255082612141df80dd06b60d642e990f48fe722f44e6816704c6098406480c70132025c8f58193123a032405e80990596236c1388f9306063ea23e2c8db0f633a3c98b876c8e8343cc4bd473f85ae4f9a2a0c5d91c4913b636283c3874e4bca0c7c095013236ec6a882831b79059e0c783c302cd114606480c709d9059e22889b922ca059a276c3e90719059e4e288f9019603240638021017a026c04a8099012e182c81386070c7619244e889cd0d3a16f42c3872b234a0d4c4978167123a13b44618f3f05aa46f442e8ef71fb23c4c73888070a821d042e745878d12356a276c8f913a21a7406480c7012a025c1cb891d234a24bc8e785868787063c1e18451817a006475880848787063c1e1845088ab18f47dd4451817a006404c802b012e433c4e6845108aa24bc8078323123a08c446d82711ea9115606480c70132025c1cc91ea88a3273445e8099012e415448e8451125e4bfc37788db057a09c47a94451812e026482a891d017a006486788db05a23a1415c8e8f0eda41d4173812311810f0e30583c31372114445e86110f1a2712228c60b078645e44e2860b06f602f400c80850c92110406480bd23510f0e05e80192772096e0c490ce8327026404b83c2831f026404b818f04b6064c1e1c38320a9064e0c781931b8a0f0c2ec80c9003200ac12a82331b710f0e0648019013200ac04b860b138a245473e892904aa22e411991191b2636ec6dc877d0672097c8e5425b831e064c06480c70c16096c1e189c51392245473e839312520d748d543c384b6063c0c98dc50c1617641e18611117a0324063802b1cfa0e4c12a88a121aa374a1e1c0c9018e)) (q (ReplayFast.packedGroup 6 0x1be0ad8e3703a2390c0e98e4d0daa123c720863b00ba362407380e900de38fc725866b1c9e486c6d98ea1104a43cc1fc806d158a10a47234d8983a2390c15081d31c9a1b5424781cd1c6a023c0db80d3230e1c943cd879f0c8e174c12c92e905d6362471e4ea183a2390c15081d31c9a1b5424786471b67034c2e985d504aa22746d98e46996f0bac3d9c0d31359135e0db82a1091a3f747328091001a38f41fd85d325d111660f08e4f1a960394069821927024b5c72385d30bd239442468f4f254a39120f0cd4b01ca390c0db80d3019a031c0f08e51196e38e4720821912ca4b8c750830b05fe0bac2e985f31c8e1a4420987b31c9a076471a92ab229e4b9c39a85eb1c8a1ee438583c900ee135c003883f07ea392c24284589d23453c71a4cb79a96039472181b701a638fc149839b04c626b417591b521d507866a580e51c8606dc0698e9103c238d40ec8e4d0daa32dc71f8ea505d626b265bcd4b01ca078471a81d91c9a123c7488e43036e034c06680c700b638e4720821912ca1ecc97182eb06160bfc72385f50d2204841e48e4522864b9c65b87049d634b8c71c4ea581ca0e6c1318f9b06d53a8606985fb25ad1ece07281b70826122c3d98dc705420a4c7258e510e3f198c71f41e19d22352c0f08e47091a1c7c26ac2191c7107860f1813b031a0784286810d1d22352c38f84830912392c7248e39079a06dc06980cd0042352c4b282eb25ce391402b904119aa2cdc2fa84d48e3f043404781b701a61c7a748c29b05420a5471e8e431c7e38e41c0d0ab07024b126f4c05b053e175c85a8803000a437a2b9c06900420364956828d05620a9c71e8e3b1c7e08546f482450eae1e7c4a291dc896f0a7c130847b093e124c24c86471c9a392c724841b01d2204c2b984b69d0b42ac71c4e75804239c47218e751333266471e4e7185260a847384e75851e0a6c738ce3f1ca2040c24b91729c530bac035806108fe03a47388705220e43348688e7502ee38cc1238e3b06064ba47218e291c79091e20982610bb2091a738c41101d20554810807d1c7e098471c8e3b043239c273ac47f1a96174c8b14e7181d20a940aa847f04aa174c7a78e45254a38e2714c1c71b15096e7198e0d1c6e371407d82a505d609542e98e5f219e02140aa840704b638a422084311c8a392c72383b908fe0fd4737c7b50bd6050a12dc0fb04b5397e0248e389c4f38e472083092155389607f918c9c37127404d82b501b2075c71a808f1dce38661488e0a9c2710b4817903c9c1b06148d88e389c17198471f4e07a4021012702c407083210141e28e449bdb19847274de9804217642eb8e47234e39426f2ce51090603bc2e9828d0a0638cc02e81c71bba38ec1558e3d25b21fdc32386d51bc713ec7264ddd838e01741778dd921f24374885800f04953766004800b1df137560488215271238e412e918b1a953746728892f891a12244978e4683e7369c0f94dcf8736200c3a28309116638ca6e2c1bb037a36f671983131c85214e0818e4b08fe12044298e469b7342f489e4db3844a22f26d4c3a50f9d369e0aa815b1b4b054c7194da3890245526cfce4121ae38e2398c0110026441439882449b3b1ed43db85eb217244146ccc00f0489365e3358e4a99771f543e890e51975365621985ef253210126c9c06301f603626c7c4110b5e392a6c6c1bd0526200a6c5c091053243e20b7c16f1c810f261e492a09b0f019c03a8e39006e086401e8035079239126c2c1c71b0339041848e329aff03bc2048d7e8e83354c076806108fa024c6bd8e3f1aae1d0487c81bf037625a47264d7f8faa12ca6bdc4451acf15147204d5b8cc239426abc28d051e0a4414a8e3d1c763cdc7284d538812391402584071aa3256c0434d4f844a088c45e4d4d888602226a3c3ab1c8130be0748078980703bc25b4bc7882210246a590491c8927464808e3b043203bc41290f30fee123403089c10ba64ba496b8e3d05624b6472181c71c66095c4e4c3091c812706208848d07f126f68958084936301ec1308e3b135b259471c49a9893642424cccd6109db0c0c7204427877e0eec7238e45084e13b24c5c0911d21260e17589819c7a4a5c71a496989fe38ca4afc25f04ba393c71c8d4b1202411c725490184ea393c4ab8d4b120239024adc1891c81255e077829f04ba10440d3494981d606fc49446218cbe393a07cc0f91c7a350c3ab879f0c8618bc9ba8e4881f3127c0ef8063255a03e471b81bb0c412516317892f9f8e3922494c5d704be24a4048808f1c7a38d41a4823692530a4485a8213042a4e9c71e47678bae11943b349259f8e391a48ace3310a7143c72644658002002c2324813812611f48a846218a1e38ca178c47f05e22094879862107e90bc624d809b00ce06dc14a80ef08fe191c369862107ea43cc3ea84b70b36508427780311c6a070c0dc81c11c8638dc71982b106260364178820b02a518861db942087b30464720427588fe018420783d90c4236cc131825f1a96390471d8e39230a435c71b8e43037a204c94d83b7001a0efc13a8e490b425084726481387b218846d98e3904c6352c72091851c6e097c71d90d71c8606f4077829508fe018487990f90122188e38b8e3c8c431884131825f1a96390471d8e39230a435c71b839b1c8518862ea840f052a03bc23f80611a8e) (q (ReplayFast.packedGroup 6 0x38dc076847f00e238ec02f81b70182371c6a584391c86075c71a808f088218c47e090f921e60fe420387d28c63110403d8e4b049238dc21c8e4303be39342d0847f01da01c471d82911c7e18c420387af07f118c603d8e4b049238dc23f80ed1b8e359c6a544418872390c03d8e4b049238dc23f80ed1b8e352c0388e3b018203342ec85dd1c9e39443a084451c921f4c70d443980f6392c1248e3708fe03b46e38d4b00e238ec060829d1bba176472784451049092603d8e4b08fe01c471d8e0d039a07446a58e351c8603a442b407b849238fc03d8d4b0882359a124c6311c9e01ec6a58e0d1c6e01c471d81b704be0a44075899f080e10b421c8e471c8a17641dc8eab237e09224cfc07b1a960304412d18b1c711f4e0aa808889ab122c26a8e468c6301ec6a590471c71135e0b98088844b18c4720407b844a390c0e881db03ae38dc71992ab00f610de2f5814080f701ec72782251c86077c7268cb703b638cc0eb92ab03a238dc072843709ae391c26a8e35011e01c471d805f036e1f4c8c344d5891e121c72884d51c911f4e0388e3b05223a8226bc2251c86075c71a808f03be39340ed8e33196e01ec72780711c7606dc24589b51d4110de20384371c8a00f46a08728844b01ec72782251d4113561e68726844b089471981cf1c6e03940ea8e35011e0774726807b1c9e01c471d825d00e238ec14e805f036e197c4658e510fa61dd2112c07b1c9e0894037865f1ca108960388e3b00f6393c112825d1d4108960388e3b00f6393c0db917101ce3a8203dc0711c76098426a80e51c6e073c0e681d11c6638d472182ef09ae08944cf87330bd6001485c870b00f6174c82944d789aa039c71f806f0cc6394226ac4d500e238ec13081b709ae391c2ec84131d560d4e14e8e43196e0d4c3cbd0bd00f9135e0388e3b04c2135c72684d5036e1e5c7248093104a32dc7218dab221635646f4c5031c65356614e82ef0486003c86e4cb783a2076c71b815b1c6520963cb8e49012601c471d826109ae393426a81b7019a031c6f48e51104a450c03a8e451c7200dc00283c520821abc27b85d30be21a4485a938927aa0a5c71f92c51c7920960388e3b00be06dc38292cd05221c7a3b3c261053e1d9a3cbc3cd01aa116a26ac0711c76098406a80ad09ae3934245848709aa391a26bc0711c7606dc0ee81df03a638cc26b8e42849302e40388e3b0bb2122c1248e4d03ba077c71982ef1c85135e6ac8e3689ab4a9c7244459883611621c0c0eb01ce0dae71b8e0d1a950d4e0db81db03ae0e04719429b852a0b1203dc07500f603a420c84131c9639148208e46844b073c0e68e3321a638d20a4c1d103b6075c71b8e911c6501c60698071135905163318e4a80e327240a480c100e2391c412829a80e308940a280d31a9e095412d86b10bea38fc7208e51052a383471b82eb00e206dc18182ff1c861a441cd88cb0eea1e5c1b586d50a0e393214dc22505d6383471b81451ca238cc26a825b1c7e03ac26b84ed1c85088e6a785ef04a905260a28e511c66352c037829b0445051671980710182034c26a825302920bac4128d4b02b638dc0e681d3255639341a98144904b05544124459890236b21a9c7350f72135412a900d0ba617a47238e4f0916104c1fc42239c6e074472181d31c9a073471a807101a6088c12a82530292174c1758e5121a61ccc3fb9004844738dc0e88e43039a38d403880d501a603340638223044238f41a9833903ea275214dcd4b00e2056c14d8e5109aa05221c0d2ab22090a6e6a5815b01ca06dc4978cb71cbe00040018ff31c720a5414d84591c7e0e0471e4e5f82b601c465b80e5036e397c03a800925c9397e037805b00e206dc0728cb722fe42bc71a82a103ae390a3d9c1d9035908960698253018200748678525010901c60388e3301a6390471c830912c901c606987b305d6397c6a5807100de056c0398e511c6e38e40e681d304324b5c9558e4d201a174c72381450916089272fce6f1cbd3a863358e3e9cdf093c8f48e389cbf034c0f04999891a3942038c0d300e2078696b8e3880e307847278d4b00b606dc2e985e90bde3944723848d00e238cc0ed81d503ba073c7218e351c9a38dc15086d5011e0394391407183c2393c2f48e510bde391c2468d4b0f66391c72885d3036e0bac0a187350f720fe41fd8071001a00447f982a10536266472141e19a96034c1318e391c8238fc4b28309060638cc0f08d97a5aa38da0a4c0d304aa17a4727900d1c8e094c17585d3036e03040a488251a96104c6cb8e4d091627247198e6f07f1365e0ee81df03a638cc0f08e36904b397c867414981a6094c0a48e331c9e0bac12a85d3036e050c39a85eb0f721c2c4ad8d4b082601ec00383f6844b1cd43dc83f880df08940378e36844b089472780d302b638cc72088251c760c2412c82530bda13e48514825925e056c71985031c8e03940db805b03b6390c15081d51c6a023c87c910b21e620944a983fb00e6438a412c5dd1b1101be49782251c9e073c0e681d11c6638d4721806f1c76215c07380e91b2e38fa112ce41125e182c31d80d3104a38ec0378e330612094c12c82250a0610726d9cde31c8d20962eb8261053e06dc4128e33039e38dc0728767082636262818e46904b0a7c0ad8e3703a607447268e4305de09243ab879f2009) (ReplayFast.packedGroup 6 0x3a4725806f1c6639041d580b102aa43f2058c3811c7e0a9471d82a71c8609841548e510bae02a405841cd80de036c0748e4b00420e0471f81cd1ca2212406c8e4709220d841df8e488e3f0a94441450d856214341118e468bef353c12a45e79c721c8496b450d89120efc86687210562078221cc1a31c690d86209929a857f01bc03389a31c7a1c343bc87050f7e016c01080d922e60acc1588e3f1ca2390c1c0826309123c6c14d83610e8507ce08181cc832b38dc6a5819503e61c7a0cac27b00de0654154915684f71c6c0158019005a026c0108e491c9e121472385e708564e120f9c99f02b602b405b871b00de019c0348e3b1c8e211c447825d090a00541758e431c9201f43e786e30e160e6465b83970e964aac71a833703e6166c15f41959c6e352c71f899f08f601bc06c85f71c7635047218d59087226fc1758e370736352c4cf80b708f601bc2cc850d0d6614ec26892ab1c6a44f4851872d0e661cf43ce8195233a0cdc13d8e3c9ab3352c4cf89ac9a8338dc6a585f71c76267c3718d411ab214362778e49090a391c2fd850d04a9356603786e3133e4aac71a82bf066e13b41cb4d4180de26fa2fbc99f00de211c44782eb1c861b8c3e78397066e17dc9558e35137e0afe05b89610a760afc0a045f78dc611ec03780d9068e32dc72484851c8e141c2fb91c6996f3bbc277499f85660ad471d888f1c8525a69af911692bf17744af8967a43235a41fd488389da094a43dc0fd09f6392c2408e4c90d317ec6e84825869238f23e9c15b1c6d1dc63b880788f2f09741a98771800a090a3b3c4ff1c991cd6037825f04c238fc6c98d4a8e37006c01782311c7117f62fa85fd0d21195e2088d531a9515d66c88e328ab717cc7814119839604641828e42896f175c14f8261048a1d5c3ec879f096d1106241848d0912392c7238e490136212221cc6d31c6e06ec17580bd1c7e0acc037806b02b6041472083031c8639c47528e4f0bd2078212dc15b0376000c8604011838e441c02e80e91b1638f438290cd027600240088803053a0a4c71d8e3f04b6352c97485d30bf620fc723425b8442096c6b042ed838e056c2128db901d201dc208841b1c8e393c17688bc884b071c02e80e90002001c001813f1c721cd487292e30f72174c41f8e470bf639441e7c483054243e21b5c57903450d4e12e88828483391c12085d5088a393a120ce47077211fc203823d87ea43cc3ea88cc83bb391472383b908fe018404d840701d201bc24d823d1ca2090471b81dd00c603ec6c9917322ee0a9c71d8e3d1c8617740de896f1b15077604d849b047a39441208e371c8e39146a581dd0ba61774124ceb11c75077623f80e903b90906723847f1c8a03a40378e0d01fe352c8b985b11c7617747a781551a8e084211ec49b094e01bc1548d930cc2111a0eecf4f02b625a20edc4a100de0aa46c9801900421dc472741d59c92417429d8574839b0aa488941b782e243f20a5c40921ed034e037828d052a364c71f40b185de21a4829407b84be06da037c06f1c9a0924038c4fb1c8d01be0378d4b0162101c060807102aa034a038c06f1a9602c420380c100e22434719407180f6392c240806f1a96383471b80b1080e03a41248e4700e238ec0a581d71c860a7417781d50ba649fc72480931cc9052e0378d4b0162101c0388e3b02960a440dbcd671c7d052e71a807b1c9612040748fc080df02c4203807b1c9603a41248e4700e238ec06a84170836391472791f909f6174c2f385031c9a394471984d500de0a7c6ee8fc11c86075c71a40b180f6392c05884811c9a0924723847d10f63922058c07b1c9606dc0a58e37039a352c0588e4303b6075c0ef8e33255639340ee91050e6a1f6446641dd8492391c06081550862034e9618e38816301ec72580e901a602c40a58e3700e238ec02f81b7053a075471981dd1b4639320eac0711c7601ec72580e9053a3772058c07b1c9603a40388e3b011e02c471a81d503ae38cc6ee8e42839b052c71b807b1c9603a40388e3b039a023c00080091c6a07540eb8e331c86056c6a09206839b01ec72580e901a601c471d81b7039a393c130835322a107360388e3b039a394470c81cd1ca201ec72580e901a601c471d81b722a2097470541cd80f6392c07482491c8e01c471d805f036e01bc14f90f9220e3f2c03b8e45006e0f1421283ea829701ec72580e901a601c471d81b71c1a073c0e681d11a9638cc71a92ab1c86023c14e82ef22a23fcc12e826100de052671f8d5b1c9d03a607480ed06d5034e2e982491c8e034c6a584311c1a38dc1248e4700f6392c0388e3b01aa0304202927f003e0f141e78e490106024c95f8155029638cc4b38e4303ae077c71a855b1c9a150c63040d38ba60924723807b1c9601c471d805f036e03540a480d3080a49fc1e28e4901264afc38d414980e238ec14e8241047a390c65b87970291034e2e982491c8e01c471d81b701aa034c21784231c9e39141308767007a39446d6808f1c6a075c32b424980e238ec1248e3303b6390c14e81b703aa38d4047807b1c96073c71b80ed03ba393402f84391a9610446d14439849238cc2208175087118c620491e4888301ec72582491c66075471a808f036e01c471d805f039e38dc07681db1c860a740ee8e4d080e368a21cc0c10111092603d8e4b0492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xacc0f040d39c7206e40258e4f00f639440ed8e3f01a603f472580c30702383471b804925ae38ec02f829104be09043eb877903aa38cc0dd843124fe021c724815508fa32ea120c1b90096393c03d8e5103b638fc06980fd1c960e0425081dd08621012112c03503bb0f141e68e451c92105425941b9837238f471c8049226d06e603d8e5103b638fc0258e4f0bf638ec12f82910ba6034c1c08e0d1c6e350c885877703aa38cc0dd887b1315034e03d8e5103b638fc250804b1c9e00847068e3700c601bc06c828d05660abc15a8e3b1c7a390c12f821501a6174c1228173a2161ddc46540d39c1a38dc03d8e51056a390c0de82af1c7a02440ed8e3f0096393c1598e3b04be017c146838101a6392c46587770eea442c401917b09020bbc48a407b8096393c03d85d51c8e175c71d85d302e6030c2fb41738096393c03d85d30baa391c2eb8e3b086203e604292990fe5034e07e8e1280f701ec1128e4a80f701ec723804b1c9e09d471f8d6700f6391c0258e4f04ea38fc20780e91c1a38dc21d8e450e5a09048798e4d0faa07742598e4880f701ec0698e3f01f201ec2498e4b01a6383471b849f1c9a168424c85b716a2347465f8d250b7a221c89c40f987fa359a069c07b092605ca03dc04b1c9e03e403d8e3f04be38ec4ba8e3880f703e40258e4f0042034c7068e3700c601bc07d91771b2645cc71e82a71c76024410a89111c86017c03d8e33037a10b41778e4b049603a488583ce81f3012c727802100de03e471d81b91c7e03ec8b941b9844a05ce025918881f3012c727802101a6383471b80f91c9a06fc0b98e43037238fc1c08301119506e607c8e4d02e6390c36a848f0096393c01080d300c601bc07d91771c7a350c3ab879f0c8d05ce247804b1c9e00847068e3700de252471f82a71b2503e60258e4f0042034c7068e3702e602dc0de81b91c8603e471a41738096393c01080d31c1a38dc0b98e3f07020c044658e43125e24a2180c05f0096393c01080630e361ddc3ba910b1e36091472482131c720f34024803482e7012c727802101a6018c03780fb22ee364c71e82a71a86390c3a9879b0fea0c041778e411c6605cc21c43019a861d4c3cd874f0f8203ec38d806f068e0da43cc830106d90da66a1874f0ec608541ae894504f10d1e38d806f0ea20da4180ce35066e068c29d85511c921224213885a83ab383471b871b1196390c720817322190626148847f081e176460187d521e6442c8ef404b809639440c48e4708661c9c00f8d508097012c7238189844a1ca4725404b844a392c241863b1af638fc6ab80e91c1a38dc0258e33037610cc72083011c7606240488093011e38f47248e3524fe174c6ec8ddd1c8613ec17589688313378c1128e4b01d2120c0258e3300ba35ec71f8d571c1a38dc0dd87250ff2390421985a1096a07541128e4b257e06247a643018bde365444e8d4f07a23b0c12b404b8096392c22180fd1219012e7068e370e3601bc02581bf037a06e47268e431c6a143c2888e470e82392424d855108c2068c1a3937680971d9c2818481009638fc8228e450e6203a4723840907721ebc1f941f1893a0aa46c9404b8e3601bc0258e471c8210cc0b984d702a6021c062850b0602007c2f1404b83e23914025843d1c8205cc04347319c1a38dc2d0876683e311fc7068e3701d210241dc84ff1c9a16847208e0d1c6e1c6c0b9910d1c860fcc1cd87b50e9607c2394c95b0e511cb623f840923591ca62228e0d1c6e1d047248089010e031400f845a8caf383471b847f094639346a985a1180507367238e3b1c720a4403080e908f62404728849d094639247268093077e195c865871b00de06fc0e48e371c6638346a5897b0f6e1ee485c870f00fa1dc40aa81cc89ab06fc71b42a38392072c6de427b81d20ac415582b31c8638f472881c701220f3a12dce4104b638fc14c80910e4203941758309054638cc7258e6502060a94037847b088245cc13d8e5084b70a6413780910e423714072806700b61c6c15c825b04c639047278e390612373c10c8e3308f61ca4398807709aa391402b872c8e6311ec033871b006e00f4722872d99aa26ac72484851c8d1ca61cd872889ab101c20684d51b651ca6385874b1165096e3908dc505d638fc1c0871b09da390c1cd87291c820c2418582ff1c66361c12d92e48e53390c71e80971c6a415419c88a08e43056c6c045059ada03fc71b81031c960bb672082a385d60c2418182ff1c660bb472141cd85d6054a0b7c0931c91050e0bb815309f214145ab40ad9c860e6489d40ab81ca38dc0748e4b00de0a8c0db40a982de38cc01083811c7e03a4725806f00d602c44248e47082602b405480ab028639348ab849500ce38ec39a85d90e6236741fa414382de38cc01083811c7e03a4725806f00d602c44248e47082602b40548143039a0fe403385d91c75050e20987b50f7217ac38781430e520bac00189b085470e0471f80e51a8e38da0b7c0e51c6e0e0471f80e91c9601bc0aa8d4721f902c66a583811c7e0aa415282a31ca238ec71e85d704c2350c3ab87b90162391c20989528163352c1c08e3f054a38ec13082a91ca2175c1518e3d1a861d4c3fa879b054e390c0728e37016205bc21cc71b00de054c28782eb1c9a1b548ad88590f320cdc29d84388163039471b83811c7e) (ReplayFast.packedGroup 6 0x1e60258d4b0702101c048805b0e3618bc7248f291c8a00f403c87050e1a1de44658e411c6e20a471981c71006123449240d39c7200b40698e4f01ae0734854845a839b086403d804b1a96098c01682ab1c7a0acc728828d01ae0324033871b1c9218bc15f92171c8a015c01a83c51c8e104c56040d381a6391c2f791ff07a238e46b18ec3113a39020e2cf291c91062671c82192549034e06981891ac638e20c4c04b1a9600b41558e3d0562390c06b825b10e238da0a2cd851b59034e01682b31ca20aac71e80910562390c146807b0bca09340a28e491e5239141dc80d2828b394471e8091077e034e2e9848d0702012c6a5805b0e3601bc71c8e41254a391420683f521e6050c87c81c71c6500b6033807b0702012c6a5805b00de051472590e71c92024c0168e4701a612141df82630c4238e47208e5125ae435c4b28309052a174c7218e33038e1bda016c1451c96019c037849301b200b40108e4f0bde10ac8ff40d3828a392c033806f01a6393424a80d9004205ce3328e4e81a70514725807b0096352c38d806f01a6104c3108e5102e60a8c0df81c91c6e38cc0b8815282e70a541df848501260e040258d4b00b643e487985e681a7121404981451c96019c03d83810096352c0698e4f0c42394414a81730dea174c0f041738096352c38d806f0546072c0e48e431c6614340a9870502aa01f2069c07b0096352c037802101b2125c72885d5052a44040698e40828b019c03781451c9e008406c81e11c9e01ec25382b902e6391c2fd866c82e7174c23d804b1a96106c03d838100de09d472884a3093a393472491690f6e43cc3dc87790faa1c3c60188cd2042166c71b815504220e647748622828b01ec0258d4b00de088c723847f03c2174c2f485ed0bca394414a8e391c82274486b89650612191c72182ff1c661b5434881c71c9a2654724849b0a9e27e208cc04b1a9602b401b910f1c7103960258d4b0e0a43344e040d382320724719407b80f638fa058c2ed1c6d02b62088c2e8157369c71b40a98912105c3e2407b80f6199c727407b80f6174c124807b004201bc2eb85d91ca2391c15482fa80f7012c6a5807b00ce38ec13088b70096352c03d806900ce38ec13080650c16161c05486b1063a02ac0328e33019e012c6a5817310ed02ae358806900ce182c2c38065063a181c723804b1a9638a40a240a99c8201ec054806900ce182c30380cf00de36a41d29361072902a60258d4b00ce38ec13080691c8e01940548e330c161c6c0378e4320360a740e380e922e211fc0aa8da71c82392c71b83ab21f901ee010804b1a961c6c037807b015609840698e3b1c7239048b982a521560864185830921ae11ec17f80a90792391420c80ad1c8e3d3c3908d96815b39147218e51093e126424983fd1c9a1bb444387bc815701ec72880210c16012c0378189015a38ec30380ab22ee036471e80b1054e02446a18e43221613ec4978dab1c9902b60c4807b1ca20084305806f22e611ec2018e470e6e07147258491092a39d47248e4d1d0a012c6a583bf06c21ed43cd809308260a9417582a30dea03940548e37062602b483d41c58096352c20980210e3638e485582190d620f24722872d007a1ee43878c2e8313062412441b9a14609520c4c07b1ca200840258d4b00de0a7c055917701b238f40588d4321a21c140c48e47091a03a20c4c04b1a9638140258d4b00f200f472283c508461012055c29f0042012c6a5806f01ae11ec05580e91c8e212424f84991c963934724841b102612dc0e281cb042a38d47218e3d06924b1471c40e988261bc2055c04b1a9602ac054407b8042012c6a5806f03e60aa472580d901d211ec250849d0946391c7248e4d22d2024c3db90f3217201ec0698e3925c638ec6d58d431c8638f49628349068a418a069c04b1a960984124407b80de00840f98e4b0096352c24e8e490942391c8b487b90e1e1edc85c90f30126128c726847b083603a4154865300f638ec2fc80d31c4e01dc7198e4102e74b543e940d38096352c38d8003007a391471c90ab04320f2417583110ae901ee0258d4b0e3601bc1308dab048e01f472182eb1b4e0e541d48e36809701bc031804b1c9e008403d8e51037206240698e3f0552192c06c40d3831206e42e980d31c8e01ec728804b1c9e0084031806f02e6392c24b903f01b2391415982af08160ee471d8e3d04be46fc6a14173831206e42e980d31c8e01ec728804b1c9e0084031806f08fe103c0b982b301b2127432b8e490faa0efc4b741898372174c0698e4700f639440258e4f0042018c38d80c301f603f471f8e4b08fe103c0c48e3b0bf238e4720804912ca086417f80350ab60f241db83d31c8a0fd472490f31afd06260698e470096393c07e8e4b081e11fc07d8e3f01b6031406181b90ba600847068e370e6a0a440ea81888373034c723804b1c9e00847068e37037238ec2ec81cd0186031406d80fb01fa1cd471f8e4b03120a4423f840f03ab1cc48dd8eaa839b034c723804b1c9e06e471d85d900f639440108e0d1c6e018c03781731c7e07cc15481f11c960364724847f081e128c1df823d1c9905ce71d80d300f639440258e4f0042018c037825f02e6036424b81cd1c9505ce0258e4f04be034c72385d900f639447068e37055e0ad471e8e4302e6350a0dcc07b1ca2)) (q (ReplayFast.packedGroup 6 0x2a66c48013219a009c00381031c96012c6a5841108fe254c1fc8e510bb237b203dc013219a009c00381031c96030c0258d4b0a0a174c9bd850b1c8e214c8b140138fa20036013800701fe38dc0818e4b0096352c28184ff1c8e393420888cc800f362471f80371c760a440258d4b04ba001c38290cd21a2003403d80c9048a004c1fb407b800e1c14866800d1c7e00dc71d82910096352c013825d21a21c6c725810508fe0fcc009824305d64424720400d800e1c1471f80371c760a440258d4b0822392c06484ff001a3932003c71b00de001c08d8152800f38fc01b8e3b05d61d9c148804b1a960974013848b005a06fc71b82f9178e02b43cb800722661d5a016c02701b6012c6a5805b12ce03247258411005900de38d806f023627240a9402da3860004056400d8916433401380db0096352c02d83f907f6104400682f909aa200a013c02d004e391c01b80b6805b03a472580a9004e391c034807b005a38ec148804b1a9609741c0871b00de050c71e81191c8a00f420b810b1b5a119438280930016174c8688e4924fe090c24c82eb255a390c1778e330a4a054a08cc1431c7a02640748e4b0152009c723806900f600b471d82910096352c1c0805b00de0f1408c90f90126392424c92ad01b2390c1578e511bca009c72380931c9212640168e3b23f20fc42eb8e4e8233050c71e809901d2392c0138e4700d201ec0378119028a101495680d91c860abc6f24145804e391c06b81431c7a13dc2809016828703a472580a9004e391c03d802d1c760a440258d4b04ba0e0402d806f012208544c592d921f2174c3b287f7220e042c72283c5023249fc9c184051c92394406b862f1e0209e4322839906ba46dc72141198096352c03d802d1c7609740748e4b220e042c72280270846391a085c03d082e30ba074c0a9004e391c034807b005a38ec148804b1a9609741c0805b00de124c0748621004203641578e3d0122042c87c898b220e174c90b90411c89042e07480271c8e01a4249806f0c42008406c82b5021503a60b980e91c92024c72880271c8e124c054807b005a38ec148804b1a9609741c0805b00de175c2b98e4302163fec78d90e106be1dd414d410b9c86071c0e5891481d3009c72380e9085249fa074c5d3005a009c723807b1ca203a472180a91c760a441c08ddd1bd103a60138e47092602a4034804b1a9601ec0168e3b04ba0e0403792ad0ae638f4727842b24fe174c6ea80d38a0602de27d8e3303923932054c0271c8e01a4037892f1ca202a47268481090e392c724842921ce193493f40a9804e01c201bcd89004f00dc05b8026806f1c6c037802701a60bac01b8e3302a613fc0b884d51c9900de01380d3006e390c0258d4b00f600b471d825d052202a472580c907021bc403781c90376393471b8e411b1e061c9be40e585d61c6c0378155027a3692069c0a91c96012c6a5807b070200b471d829104ba032407486211ca21bc42068e451f9a0712064c5dd01a5009e013806501ca12142458e4901923932072c0a91c9601ec0168e3b0522012c6a5825d0702259c4af80d38bb2188472840c98152392c24a804b1a9601bc87380c9080e363c26140c98152392c03d802d1c760a440258d4b04ba0e040d38e510c420abc2ec8e3d1a861d5c86887b90e0a0fdc0038352804f02a4725807b005a38ec148804b1a9609741c08e331c82009c2e980c91ca21884010841301d2122c72681950b66034c721904f074e45b2069c25d05de414c3a990d10bd61c14997800306a5032603d802d1c760a441c080c8804f01ec0168e3b05220e040138e51019312344af40279c6602a4725807b005a38ec148804b1a9609740378621092e176420983f11aaa44048778e491c9a06542d980271c7a350c8688705242e391421a84c2804f41a40139420815300b471d804b1a9601ec12e829108fe0e0420886f10bb2393c4ab86591ca101e602d91c2806f071c71982eb07b100b603d83810096352c02d802d051a0acc15582b11ca238f4721809100f2392c24180a91c8e104471c821913a200dc2e986470c861b543178e4d1c924a94178814b1c8900de03d802d0566394403c8e4b0152391c13a8e4f006e3904361862a815300dc03c8e4b005a0aac71e82b31ca2035c03d83810096352c06489ab0bde391493f80a91c91032601682b300f601e483e4037805a0acc728807b00f2392c24182ab1c7a02441588e43051a032403383811c72086406980e51c8e10bc7278de30096352c02d871b0396116440180370fa20892072c40709060e040258d4b01ca174c6b18145043200dc11940e581ca0462069c04b1a9601ec1318e4f085e391c0c48e450096352c03d8e4104c6393c01682b31ca2101c71c80791c96120c02d83b901a6358c1848e33021609ea069c04b1a96016c38d806f0ba6179441f814321e609ec7194079805a01ec0258d4b01a601e4131843f1c9d01e614682b31ca20aac71e82b11c8601e420380d70702012c6a5806f039a0754382877500fa232c16281551c6e0e6487e41d581220e040258d4b00b601bc3b087ab0f7e200c6c686450396070c71b86d306ce393471a85b30b3209e4277853b0026231c72441cd851a0acc72882ab1c7a0ac472180790096352c2468489091e391c7248e4d085610847278e45242e1c148f693751c69) (q (ReplayFast.packedGroup 6 0x264c34980f28027165c4184007800e39aa008c2d705b5003e138833c801b0d54538400b8406348a004c68d0d0a0c62003cf6905063d7a002d183003e3fc2001c0ed23ed000600082eb001600f471d4001801638ec0038e330096352c0028e3702b6000401380db001238fc0828295051e0a4c0018e511c7a390c72386210442104c810906d0e0a463c71a4009801638ec0048e431c72086438f4009804e040c725800b1c7600240038e330096352c0028e3702b6000405c80b501b60a842128e5100ea1c1400884b0801738e400082971c7a009c061922a8013000401380c5018602f40048e3b05220a7c39a81488013001471b8001004e02f40258d4b00de367c72182931ce238fc72582ed1d09001601380ff1c7e00041498e4305220012001c0010526390c1478e3d052a39441488e3b09da4052000c0270002003472380090006004c17c4009805a38fc0258d4b04ba002471d40038002012c0168027020a002c7248e37001a391c0038e331a96016c71d80030e0a436486884bf24fe174c6cc81408017001c719804b0912121c00540039c6e016c71d80071c66012c6a5815b005a009c0828e3f001e00040068e4701b601d401b80031c8a41042e984371f89016e007803c801300040048e38805b00040138103005a392a007c00105d6003c71d802d000e38cc013804b1a96392c17c81031c6e211c71f400f801e38e2016c00d1c8e004e2408de2801f009c061800d1c8e08644348254801b001c7198027009611fc246848b1c960be4005ce51032a3932004c219004e030c0258d4b04aa002471f82631c9e4e042f489991c8d002601380c300de040c2208e4b1ca211fc2fd8e468003003400080059b3e38ea000ce390012001c7198027017e012c6a5871b0002056c71b82f900161c140858e45000a1d5c85c87b9001e02440498e3d218a3922007c04b1a96009c0038e3302b638dc17c80db223e393427d8e470822470405640058012009c0038e330096352c000815b1c6e0be400587050216391402b80050fa203fc71f800d1c820e9c0aa80db048a090c2e982eb01ca45340168e4f1c8e24a40ee842327063942002c04b1a96042c7228027017e02f438d8213000a00d405683c51c8d002e006804b1a96001c71980011c82056c71b83a70012009c06d805b21a2002c40180e50382090c8bd8e35042641b471e400b8122023c0058e3d1c6a257412140018012009c06d800f1c7e004c1cc87090012009c06d804b1a9601d4038800100ed004e0078e3f001200340038e33004e030c0258d4b00de004c03b81c1039206ec71a8e4d1c6e0be4038870521a2034c72389571ca21f3c37182eb072645ec4124071804e001c71981bb1c6e0be40e48e4d01b6012c6a5807d178e01c203bc00f1c7e001c719804b136a352a009c0071c66009c06d804b1a96024404780af1c7a38d44ae8754801f002400680071c66009c06d804b1a9603fc71b81bb0eaa390417583a5001e02440478980801f001c719802701fe38dc0dd80db0096352c02d8eb2801300340038e33004e036c06280c3017a012c6a5805b04ba1cd471f8e4f1c72390408180ff074a392c71b815b037600244018705001e000c8614009800e38cc01380ff1c6e06ec0258d4b02b6024404789830011003e01380db018a02fc05e804b1a961c6c7e580771c8a104402b8e4723461b0c8fc83c50a360ccc59b87ba801b001c719802701b603140258d4b00b6390c0e3800d1c7e040c07f8e4b1c6e056c0558e3b05de45c41308e4f002638e2006c00d0096352c007825d00f238e410c8e3a801f009c06d804b1a96016c0038e331c86071c05490f9221643940558e3b05de01ec007932e8157003401ec027018626b201bc04b1a9600f401b40a9801a390c0038e33004e030c05f871b0122024c000800b1c7a392471c821b1cf2391403c80370e0a434403d89651c7501ee177824280f3009c061804b1a9609741298e3a806f009c06d804b1a961c6c037810b00ea0be4055400d9c86003471d8037012639240488e3d103a009a01bc0071c66071c01380db0186012c6a5805b100643e4382874521e601ec01b80791c7e391490b8e4f1c724e0496b8e470ba61cb203dc0071c66071c013804b1a96392c17c81031c6e38fc1cd88b280f3009c05f80bd0e36390417f830b1c7208641e44037804e012c6a580ff0161003617580071c66390c0e3802701b603140258d4b00b600348b8826104ba38e47278e3f0206392c009c009100643e47f987052216000c0078fcb00ee092c72284110ba647e47234009804e040c72580071c66036c0258d4b0122002471e813f109e17ac722870b1f9500360258d4b004e001c719815b1c6e055411c83171c86071c06d871b00de1acc42b8ddd064238d42e9868f05ae068c102800d09f64d342918334801b012c6a5802701fe38fc12e82f9000e036c7239265082201e42a8816e800f009c06d804b1a96016c38d806f000e040c07f8e4b1c6e004c86680a9001a369c3908e411c760c142818e431c8e06f414e84111abd003601b8e3b00f602a40098027000e03fc71b80db0096352c02d8e41060a390c0de829d100602440068e3c8153009c4298006801b012c6a58e39004e001c0818e4b01b6213c7228fcb0e1e1f64006407b800e009c0258d4b015238ec28286af00f5) (ReplayFast.packedGroup 6 0x27c0f187ad271e0d8c473901d10862004355890b12d615742d385690dd20ea405f43638f5a158c04f81e300ce018c19791b917461cac1d486bd0dd21b8442142f580d2019c380836513221abc812423b85aa08ec1b182f484bb01a40328513248e1abc43f8701112508ce2928017004604e438381b4845b019c0318e951aca097474b40bf80ce018c012c017004a08d45d1409f846608b404f8025002e0d9c0338063017e033c165823101b90e6e1aa854886cf005445283670a4622ea1b4c9510c4e271a1b3c2330d6a0cd4116c525046608b419382ef929a0054452914b128508b600a8367019e02fc00b802506d2238c4528591045a0b2c15e806700ca3b7c8e682ef1e890e463658f9e86d308cc29b832c84670e6c11983690722222a1b4c52506d108ce1cd836904660d9c28e8525065e1eb4034806700ca22641dc8569076e1a5434c8697113621f44498317115a1b8c79843b78ac61aec41c901f076e226c485888d0d9648921dcc56300d201941c0851310fa134480e888d10761b2c41043b780ce01940b6884d06aa0c5c43e439b82aa0da40118017072204e428e8e868723145c1b4438180d2019c032821124c90da61cd8369024608cc4a68023002e0e4470b838102710e461b38233129a005428a851b27560e421cdc233129a0d9c0f1801507230e447de88e28723019c0328317115a0d5400a806900ce0e7c9b787a50c1620f476386bb0d2e251a1c0cf0d0ac614843d6436d89e223121b4c06500c6062c73f88848467148c1198527110908ce1b480670d8200541b68069002e0094312894704660e4c330838086db13f42998e8686d30d9c06780cd06d20db41c88395073618941db835f1f310ede00a8067128e4a14452439b86da401a1c9c06700c62eda1c8c369072214d418f85690cb242721c8c36d110a0e4474385191da90e461b486590a560db444286a100ca018c01180170dca16c409c8e7e86db18a41b4c523019e03349dc839506ce4ee40348067002a238c4a8835f06da1b143519057128d0d9e4908369124e189c8dc836700ce018c39f88a286d30d9c034806706d246e41c0cf6f1e8e17747bc436980ca0d9c033836906aa0c5c1c088de86d318ec1b3806900ce01941c088df062e08441c983690dc649921b4c369072224c21c9c5d30f4e0da21c0c367114608fc8dc939486db019c0328efa86d3248449683670c521b7436243679242148c457436180aa50ca09fc37527ba04fa105c20b07690d4e1a983611a62187464d43618c2e184464a435395862bfc3078b0484930924715895520210d2664992df16510d1e5ea861917d9092644482491c450d163618f60824304848cb433d87162672057c0af1eae482a121d27d02c5060e2d98b2a81f3060c07c80fd0806148426140fb9a3e09c460440f98bf603e4336824301f60a942fa8185067a0ebc165433d861a22f2185c0971ccd060e022818302fa06d2183c6e5072d0046008834b03450c0624182950c8d0bee36386cd183905660ac8df681f310cc6ca85ef006603e4061825485f3319c65483df198d017602e805f1dd90bc659b830685db1b9c7ae86e885b7449c13642d98d121a3430042c58c1e16ec81b42bf8ad240e215ac6ab078a096c20242af86ba0aba159c7fd0f4607a484a88d30b4d0abe1cf912d22450aae155861b0c3e3092155d37915590a8e07e8d4c853b4e7474e429b86aa0c6a14bd01f25910a4e293882a82831a340a0428f85a228aa146c56902d909ee3c8898d1d1909e660681db189d09d62c688950d561ba40eb807684d70d740b642639182230a12dc595256d094e34686890c020c3437341db83d2076a126c62710a9092e2b192ce8493103c2d442478c361c62084c02f021105be214816e848b11fc31840278b36009a01bc6af006d090e07d89bc836f073c0db4241812a45d211ec6af0fe107ee19181fa844b1aac85b42238ac2152a027c6cb009d0886325845a8213006c084421b8ac6424a10cc55f282506862c981a0842b18647d2416f892605ba109c051078e0faa108c6871a89080e0e586d50e4507ce4358fec83e304dc098874883c30ac412c41dd8aca0f8471641db988644b492741d58d4a163444a8e0909564d320e6c78b05e907262dd85c107c9071e0d19452838b19246b841c18c2a08fc13541a79ade4a243ad4195864a495a0c4c1230ba105ce2b3856a82e33ca4924416f8b6a45720a5d1532401052628c8b24815b015427880ac828b067c9d441438d4e39f4192934f1ae20dec31284ff06360c5c16c8ac882830c6c18e82b1037102a605486e8827f0dd4054933882371d641344119902212a2081c8350da2202c3c281028217201c3be8103a22a172a074c5270a462822072c5632449034e8a58a968013002430040c9a0e60ec205cc32d016f149c19540b582da2542058c2d10c5902be7ab899d1f0d02a61d783ad1eba1b9a03ec07d01522b32056cf7b07d902ae1418f5481534b8403e83db157901f643792e080f7261c35d40798646449203bd1af0dd101d6562861b192d01c62bf8bc480df00f417440498092021a02dc1df0f19012e1ea845e805b0dd42394027805a009c8b7403da616173201bc5c3080217fa013c027005b1a5468c86951a221a5457786750c3628aa013c6490d2e340c34b86991756160c8f9838b1322)))) (q (q (ReplayFast.packedGroup 6 0x317c2af80252651033603386a100f631bc6398c77025213140668c750c924d84312908b0f1903365eb8c21089a15840128527145203342c18c7103d220d44258ecd0796206c3f38339044504e663a93610ad22c942a39367262904a615f844d0ac20336066909c817f0b5434f882723fa2064a16407b80ce159c03d83e1025202fc640813918fe1e341aa8b27027a138c34092de827b48843f04139817e32041f08567157218443b4412997b201b45f0407b98fa131c03d93610ad240e4649407b98fa131c2b38c91192616fc03d82bf213901ee22680252131019e03d806718bd03762de8025104e1e4c068862f23ad0346012882710324c041388b2280cf31842af8c6517aa31ac068878d06aa31a4033867525be2c8a033c0670c362ad2068cc6b0abe3194633860d0d2e019a05acc77089a18ec0b1881910124a0a04fc61b0c1a2afa03dc025013e31f46378c8302be159c417883d0fbe01ea04fc09f0ac202d405f8c77089a16f473182711649033631d8fb2817f009465240b58ac2027c0128c73192a131c649844d10c640e42b4936119221a5c2df833b1d99027e5ee8bd917ae0f842b7406d889a15841f084c70e261f843ed881b0fce058ca22854680cf1ae4012c6c90d8e009464f406598f20d3c64a402580ca4fe401240658d961b2464040638b1a382202cc6a1178a01da012c6cd0d922f82011cec50369005e1278682802b005428f8024802b00942918025063e15a48dc809f00ce018c0118017065e019473e86c50652005457688850a323ffc49b80dd027204ac1d58d6500b23a52032c065004a46e40118017002a14642938139126e22140958e9880cb1b0c012c06505de0094036889f0a2e22ac454809f0ace37ac78688bf0256256443b406d9f7a019645d8025804a253403280cd02aa00940338063066246e41c980698cce1cfa032c025019a01b400a809f00d2019426592650ad202fc1aa837b016902fe0668015004a1acc05f88ff0d9a01b428a87ad01a2242c49d855d244a1a5c3c6894681a300540128951048e250a036c01502aa385c35980bf11fe14e403691f312a21a54067c12b1c0501b600a809f06aa0dec4a8869502da15a403686ff127503360668025013e01a40338065002a3ef4471832309ca2564108926706aa0a344a840cd804a221205fc09f00ce019416b836f0641009628b802480b3098403480671d2623bc30285aa804b14743d6809f0466078c0128059017e3aa41ba941511ce23dc2b4893f0d2e1e3447a40bf813e078c3d680d1019a02fc2b48599033e403c47388f7019e23ea05fc1e30f5a491c09488e711ee23ec47586950ada24fa02cc059004a027c119820103c614743d680bf1132222c44d8699282e24fa05fc059004a08cc0f1851d0f5a027c05f8699203a210c400813d127e15a492394150dfe266a09ec09f130a0dd41b340bf813e08040f1897f139e158c1ba86ab121602fc37489971a5615a40c692da80b3009404f82330402078c28e87ad00b204f44bf85630392491c4cb822d876e49c20e4c7ad0ad2169c3fe81c18efa416209ec51d046640744218801027a1a740f187ad0ad224fc0e0413d8a3a1eb411981e3013e08040128059203a210c400927110761f740348065248e25ac2b1822d098a4d8a02cc69d1132222c49f85690ada491c4464025813e08cc10081e30a3a1eb42038363004a0164445889b019e15a42b6813d134e2234268825c819f1a5449f4059804a0d8c11981e30a3a1eb402c8985249e210c40080cf038324142d340cf80b208cc1b18985027a033c47340598a3a1eb401283630466078c034806500b2070434a893f0ad215b409e82f511d504a604f806900ce019409441c18f5a158c0f188fb027a169c095924c827b027c034806700ca15a4094c3810d6649941d3874c80db01a4032900280b314743d68563004a0d8c11981e30d32407449f883b108220e442187dd0eba1e1c40085ad0902033c48f86cd05aa08ec092805900d9049609e81cb25f1016643984a7080e01a40318059098e3a7438986f3024a04a41eb844706d20ef42e081c9095e1c72036c873090215a4034806500b2266c2bb84d10fea144c8c386af00da03bc0e089c6819f14743d6856900d201942b680cf06ca241c17ac4d1045b0cbc28940cf8a3a1eb42b68569019e03341b182eb072e0094119806900ce018c538863b045a241c9228fff034a3cc4489823f12660d6c6e9422d8a3a1eb4012856d203a20e43c38569019e03341b182eb072e1a64119806305aa0bdc1168159034a3ffc92282f4845b08cc1759307013d009604f8233040200941d5897f1132008c00b8139237204ac116402586c6027c119806700ca018c1dc88f7062e0ea401243b99232273c06780cd00ce018c1758365072e3e5c6fb823f04c2270c3138fde86c708cc28e87ad06c625fc1df80bf813e080444c856303c61aac4858997017e0ea41dc86e8877f0d8c28e87ad12fe158c04f8233040222640f183a70d56242c3748997077315a42d383b78ffa1f74a0e4363813e08cc0f1851d06c60e9c1db87ad0ac6033403480630046005c355890b0dd2068c2b4893f0b4e19cc3fe87ff249a1f7441e812309c61af40d983d70c16460c22343b78f5a240c366890b06ce25ac400855d10a10d9e355890b0dd225ac2b4926e86c7) (ReplayFast.packedGroup 6 0x36e30f80da829b0aac538835d01420f446f5855f0ac62ff2099c0f9001a1ad43058133119e1a2c76341338be222f207cc00d0d621ad4010860b006e14e40a6822104a20f942ff84f7080603e417b85fd05fe07d4099818a8443003435a8539029a4d84358860b05b20c84110866d014234b2110c00d0d6a14e43058607029a1ac416c832126c247240508b6e81b71864580400d8a42036c31d8973001a15a42bc83c1079d003629086b5066a036c31d86b1076617ec1f5851309a63cf4006822087d7036c29086b5066a0ecc27c83d38622156a1d9c5210c761ac4305823d044229c41aa8349862e0c642818586844325cc11083b281b7182c1f3852112e61ad4010833507b209441ea807d1fd20d242c0858509f613fc2d885af00ee3f847798f330cda3f8c06d848d1b26371c6fc43498c160f6435883d306260c341a483e58d1617d428943d387ce0f5403e8cc507660efc1e98ad487b31ac430382d90a060c721eac61b0c3e28b463283d318e50f3e1e783b287a7159c91e43d191ca18645eb43cf877e18fc91e42218a2a0efc91e8221240a18fa1e6c64b07930ff430343c59a46186464743bf98f6186467943b394ce186451a42a9a69e128c6b8400986ee094400483b2819f33cc53380cf1825002635882a7055200221ded119251a44c21dcc57b0aa635f422b8ff0876f158c91e43938d8e429a1c2c6c70d9234da1c0c6c9181d0da61bc8076869322f420e433999161594634425383222e1c5f1803919420d9434e802506d232341c0834919060ce4129884a8703009463c856326510da628a819118f22e1c1b483738ace31aa1b8c3711f7a493c41d802517022dec2b2882086e300e47de8b8883233ef401c8b89170606445b143678e061dea19fc56718c90ce61b2901f21fe20b42b48339067d0d262b688f286730634433424797b615945ea4191848e2a0a086c10d032100e601c851901a5089e113828081bb198484e40d381ba0e140698338861716f43c9879510121dbc40d85cf051211a431b40d381ba0e1406940f3a0b22e0a069c0dd01e6034c185834900723ef40128b8116c62dfc26682d1170a16f45bd856524ed034e06e80d301e735c481980dd1ae21944327837b0cba19641d881f701e607241178021000e2322069c30b01a615742b08c6281a70d2418580d306ce1a64012922486cf14ec0128b0f06e6212c5c28b7b102a4c521acc1010341034e069834997ba0c2c6438b2905a200946498c6504e215946f98349031a0d543c68c910d2e3b342df8449089a408ca148c7c81bb037429e803881bb037419cc30b191a2f8c01282532651037618580a10672037450489ed145a44648d0877b145e43fc3c6835523ae09c4518433b8c2a324218fc3550d5648ba06ec30b06ce00e41b880a101ba09d664682538aca31aa0b1c271260103767de80dd0996167c88c91a1083e182c3c087851032202c422816309e60f5c35d86710b9d058e2658359026204dc18f827511ae452412984490c76058c64c431f86e60cec129c64904a60c7a1b9cb810aba2dfa06ecbdb0aba468406e8bd886e30c2c1b38c870aca31921acce8906b224f21b3c30b06ce0da6012903486cf00e41b384cb004a16721b3c025184a2e0c64386ad06b50d8e402881526010bb61d482ec83670dec228823a8047008c0d9435b90420aca1a7cfa10f250cee644855d18fd0ce628d80388617145401c420f8b1201641078222832f0dd49ee819703910166164805882f70b24057c225015d0166054822302f500e601c8c73014e016201cc0390142016200ac015061504fe00a813e85db005417642f1802a0bc20f8c01503e10cbe00a8748863f005441140c9802a0322057c015015d0c5600a90e685ef00545d642f5802a1152177c01520850afe00a9076851b00547ce4261802a4f8a12ec015217d08ee00a8f56846700547c74223802a3e1a0fac01503e9084600a837083bb005459b41c9802a28120d0c0151121057e00a917681e7005477f40d9802a413a054c01520e501de00a80d8806b005401a40398a3e148402c80a9263a03cc4b980771466289c01c8a2e80ef01dc0af8c830256131c01280651e09057e03b923c81e700542be8373034203ca054cc9502be48f4054415f8abe04e463e412987c2289a03bc55f0ace3182033ce8b101d016603b806700b21634094405980ee019c35084d10b1a452446b8e0926c201649b58315269901de00a807700ce1344355858d25fa08949b0934f033a2f14821934d040a054c0bb889080ef019c0af84d10d56163446b8bc51f8e233c03b415f8272019a09ec0150d5a1ba41c580f282730054991857d09a21aac03880f28253149c2688e0906fe4d3c350819d11ae054c7e3851281bb2f7c068c649229103362b383e103ba19c43398f090b9102fe88c80b5a61635ba054c521145901ee2938a2c80cf005403386a1019a01ec6348c61126a2f5462f8c65016a02a45bd40b58abe131c05a8c670c4a4ee4194944d144d02d616885bd004a02fc34f80d10c76421c1aa80dc80f7019c066807b18de2f5c6398c77025239f46b8860b0c4a02d463a4129802a1a8455b893916fa04a42628225015e030c9bd813918ea19249b08625210904e63088cc8825311342b08025017e04e2054c32506f602a205fc5bf017d03360668c6117aa)) (q (ReplayFast.packedGroup 6 0x17fa06dcec9105d03660548077019f0d54876407f801a182c00881c507fe145c7bd8023003642ec084814f088e166406290ce80472314767844680230034358802300fe0b5c1b7928b0022020626084bb0e2e0c840a8815f223501fe011800d002208bc03f8017898212ec305802103fa01dc054828d06ee094415b82d9002e0a0203fceef035e460c002801b240a341c33483b080c31a5403f4051804205340288021029a12e4358860b01f202a41468251056e18042e2828080a312e401080c88023008c2538011001a071435a80210a7210a40a6805101f201840a88cb11dd602042b48deb22ce002a040c60b20321ac41f2865b0bfd0186268858f10610146128864d1c2900de27f8d7c804700340e280230042147403a8695249e20e46be8209203e15a42c08585211e00d61aa80c88047004435a8539006a182c00681c5006e02841ff844723360144011911103a61eca011d19b0c1619b416490cf0036008a028c0110d6a14e401a860b006e02841ff84472336053c0114037806a182c00680110d6a008429c83ff09a2111c8cd803709fe162c2c780a90cda05c43e380d8806f134492986b500221344358853907fe144c01a860b088e466c00681c50ba6306c90781b50102007c301845b08f6192c1e68313061200da025c5630ace2b2a01bc6b5006e012c0f58e7711c21384236905a8097489434a8057247a04ca01bcfe51ce63f847f48fb11fae3f8c04680610532038c101403580220f9c28e80a1006e00d400681c50096166406081d303b24aa40d6404b802242ec01a80c52552008a01bc01107ce0ffc30586b1006a0034025802123a200dc11e86071d8e0fbc326868b00a220c40548077040a041201bc01107ce0ffc358860b001a00d40258037098a07147758cb107ae033c34a92ed00ad033e775807e806f1ac401b80210c1620c405480da806b00441f3860b001a1ac421180cf05ae0dbc9458717006a41bc76340cf802213441f384230c16003401080cf09fe162c2c780a902e2062c11e8d5d07de0e9c02881b483170c3406d4171a0320eb417f80da819f182c00681c51836004426883e708460f5c11786b10a26483c1e3845b0c960f341268313061216e40b8805703d64ffc11786bb1076201c0b885cf019d05c67ba816f9ed61b547bc40118022079a00bc5c5002d0046008800d0a2e071403a816f0a2a12542b480211b424574054816d06aa0ec20b7c515002205c428b80111dfa2d840508022802305bc28b8efd212e00340e28075249e20e480f8695031618ec32686d904fa4a2c0118355286a4aa40608010831700343058efd212e19b416482c7255209f4945802282df182c0068517038a01d434a86b1249e20e480f816f0ad213ec84783c106aa18ec336873705924aa427f831b075606d20b7d249078e084c266860b0d6205bc7e3845b0a26192c189860682df4924266800d0c1608bc0e280750d6235e422d8fc70c96144c30383090d2a1b1c927883b0efa2384912816f08e239720b7d119068d005e1278017206608aa0a6c37906ee03e2099c9e90c36299a07fc38b071203e2014c4cd0d2100360148517001903e625c84bf00ed036e2ad866c8097192c1fe80db009617fa06dc64b07fa1292014c00d0a4a00a203fccb12449015e571861b19e500d630586010cda17149e3834a80530034305805700fe00d406d800d0c160ffc014830d0e6e1e3431d8569078207ac9fd4029801a0ffc03f803501b61ac430580290bfe03e435886b5066a0c6c4b084d10ab503e6284855a805300d4010807f04a200a430585f30cda003427f85c307fe036c35886b5066a0c6c0ef8d930482111c07c914907064dc485d802281f302847654029801a01fc12880350d621ad401084bf00ee05440ef802880ff00d430586b1001a1ad41ff858709fe0e1a01ac00d0c1600d402bc4b90c96252c3364035801a0ffc3588057006a00de34783110a2500d602b80db014200d435a833504a24d842ad84f924c61fac5b78f89233100d602b824f04a200341ff814f0d6200843058037083a00d434583e5106201dc25f807f0cda111c7128241118a06d202bc00d01b60ffc0a793610c16161c35a83350d62008430586071d8e0c6418e863b0c9a0cbc1aa91f514e201fc25f844700ae1cac57c8ae3076e27a206dc51d0019034e559861b18a9005630c8a9e801b003426586b1002a18ec3248075078215a406985fb07a6144a069c00d002a18ec32480750d6a146c19a8a7106aa1ac43058348802b003415586b10d6a145428d801500ea1e3406991490706187c30c88a715e227849c8835a802b182c00680370d6a008419a80db04a203e439b81dd0806132c305813709e60d8402881b502de005407f866c81f31ad419a86b101f215a40b684ff053503e6006860b006e145406d824f0996008407c814f006a04dc27980510142008c0da92490fda116a07cc5f51179036e30583d8801b036c2b4800d0c7619241e08074801b036c2b4800d0d6a03e403a80d32292187c30c8af115b62b3410d8ae681f3036c006856902da0aac13580a107a20d1c2b38dea81cb1a2c28385fe81b74d8403a86c7001a03e4099863b05ae039203ac0db00e90396155869514e20d741e880e5153a186c604413381f218ec9b0800d0d6a04cc2fd88cf09a205341e29031077d) (q (ReplayFast.packedGroup 6 0xec20a8c495092e0c1a093c6990d2e2ee200ac1270aad002e0058517002904ce060837f03ee46641d881d90265053e11280af018208140d041338cba486a005c0150a3a002a086c8d5194e158466c410597ea159c5f6400b8016028408281330219041636686c9213604120a6c6e3041d043600492250ce61a6434b93f5021a4b445dc41478182133a09ac1e502c9002e00a8517001625cc005936127f61634658412f972e159c5d240d3999a159c679400b802a1474005405790c22e3c2b38b9a801702849fd8009025e0e3c069800b00121ad4117832d14e205b431d816e8017002c2b18056825f008400480a1024a4fec6588011002a002430586af07fe134409780d726f60f32097c0090d6a008430580a900ee193430382b1075a4c1c0644125818603040628205072e0322069c00904c604bc30d80d3024a0d5c549412f80122a0430d8262824b2a9c30d8c12821b002492e8b90820b1b343648c1481c7504423b4015802a0032040c4cb083d0056040801500120dc206dc13512fa384420a8e1e802b0054040c5150101005605080e30d321aec41d8791002901d6604856517d9005630c861f14ee2bf400a80db04e201d49a191d681c7186407140f58ef61e1c8334081810200e430c80090c9225cc8a48cb10ff64af45ce8bbb17662e4410c8ba881c70024545861f1705033e10480a0810301d404080e3249e20ec3be80a707aa033c56d8f0b13c1038e927883b0f2200240c8861f0c3200540678adb15fa29dc4f082d506ca372497c883311d229c496f81250a7e123c086408180ea020406dc0090322187c30c8015019e2bf453b836504e23c9c92740cf80122a0c30c8a8a81031484050406191ae4dac8a44051871219449bf4037854a402a011c5671479005e31d937e80130024006851d0142005c00480da802f033c31d80170012020407a80370d5a01440718023028e18546278c0d03d21b3403085650796234c4d2405181ea00dc306861b20a20fc445a8aa113c62abc58186cd03d2014456785df1f660f2c08289a5025e09cc138844b03960b0a0a3ca9f15f61b3434b8f8100c1041636689a511a60e82067c009001a005c30580cf097a19b48b78def057200dc60d8d2d028e01840a68615189e3034697810516a9053654f8aad15f62bf453b835d02cd051e306861b159e2a845578b0314f204161ae9131207609c43d18fb90ed611c414340cf8012005c30581050cda0ae406780f5006e4dfc1aa8147004601842b2814c828f183430d8051154242c455740f5828e038c01180f50c2a09e207aca9f03b62ab2067c60b020a19b400b80cf26fe0a9c83d82cb01ea06c40da8113229207fa0a6c14d0c2a313c8588c0c829b2a7c8588aac819f182c082866d0572005c0048037019e1a540a78615189e0534606414f8d2a2a7c556814d9d3e44c2082c0170012003401084a7029a03fc082414d8012129c00b937f020b00dc040814701c6008c030924f0aca210c40085ad03d204120a3c60d0c36414455089e303b62aba099c05103ca008a082cc4f0c2a2ab200bc009001a1474050801680ff006c0524037806e01fa00bc009002e036e28e800c802f005c1bd80da813f1b341c04017802e036c010809e81b7002406d807f00c2008c2b28dea8047008c57840e393c2185453040db806e033e0288dea813f193c19e80af015243b2042cf3d0371005e6b88009001a020428b801681030024292800c80ff2c0430a8d3280c3331c30a8acc80a3183430d90510aca2b3a00bcc1b00a21ad40f5924f10761df400b85650ac6416a028cdeb0016015c099812b249500de306861b160d008e30a8d1c802f414488c8c08802307dc0cc9198801b085404f821506762af2004c0210c16003400883230046005c26084bb041a002403b8379075d005e011800d00220c8c0108017092e198c32681fb0466068200bc0170c161ac4006802300220c8c35a802100a20ddc1bc814d006e17fc34582010342125446740378042124c01b4015802a2a5a01bc35900ed008e0088521001a0144305801106460ddc1bc80230c9619b41d480c506de005c35a80372332100c06286b10bfe1a2c467858b1a0e006c0898085028d01460068079002100de292801080470084054820b00ed005e28d8011801a1ac4008801705ae0dbc945808125160dbc16b86b10e2e00dc19040178022003400b800d002235f42c2800d002235f42b481c500460d5428e816d00e9008e1048d7d004216040644017802e0de4334911a802f130425d802100ee02a41178377002e0ec2008c0a10c161ac400680110246071402883790046129c6d0806103ee0ec4331807f19620ffc0a885ff0c0e0f942b48deb00ae002c92685a480ff3dec084819928a1008e008800d038a306c091802300ea1a5403086bb107620f43ee80db0c3e186403e8af127d22b6a030c00d00a203040088021099607c40fb8137014a06c40ec883108020bda011c60b0022014487483ff0a2e111c85d802280a300340e28c1b0022008403f805100ea038c7bd80611fe213442a992110ad22cac05480cf02d9038e006807f00a2004435880210c16132c0f8813701c602a48ae83b1076a0bf494e82f080ff1ad403f85390022003435880210c16132c0f8813701c602a4336864d00ee060417b90ed061a08f2071c64b0806) (ReplayFast.packedGroup 6 0x33e0678ccf0db60e4468a40ef8a2a033e0098bc103ba22c469d4013819e305c009820106460ed415c8b5d0f6234ea009c013019e305c16880ef19ee1b3409d8d270ac6422209dc013019e305c88e87830e7208a468a801314d61acc2bc8b050a3a326c9a68073027508a600980cf182e03bc14e8cf681df004c0778228850304cc07d4229819e305c16886cd03ba4222077c0cf182e0b446988d3b145614a40064013824642cc67b89c50996145c27980ef1a7a0dec6b882b5002603ea077d0b319ee145c64d80ef1a4e08a468a855d019e305c366856d22ce12b4667422981de349c09190b319ee033c60b86cd24d20f5c66781dd0452027428b8c9b095a11e2114c0ef03ba333c09190b319ee349c0da81e3019e305c36685171f9e326a077d0b30a2a33da067c6b3251609bc16b836f25d203bc19180cf07622d7415c8281050a08a43b6934720ea33dc85982e886a70d7413143498192081403b434784de40b21a1cf2d22390cf62b1833b82560acc197c77d0fba0b943409362864309c4740911c863b0af43d8431b801236d218cd29320550c5e19586a706690c4e64381e918490c463f98086861f10f47a6430b8a46022404380c10036054a183c0a104fd0bde03c81b285e337f470085431b350b0e161840b083236c216cc9f504e228620e9c0c301820e320e8c1d103a63822163ca811529098e15e826285873cec2098dae857f4ddc7f842bb818647c20f0c1e10d6e421a14bc663057d09e61638f6c84ef0dcc63c425b8d8e1b2c688424fa64a09c4402825b21fe18ec13c91d6849300e461542198c521b12042c6a7010a0c5a0f6c9d907c2276a0f2d37708bd07766938565199d07262b38248832f086433b86791e12173a0c4c24f03ba2cf20bbc27106160d0a0b8c567187103be1b78d7281bf037c3a340e781de039c6ff416da23a06244d0407f853201fc0d14079845e01e20b0d283052e20120afc3e109d1053601c8c6c81630f7405841299476291c1ed8a2c824f05840944113877605c207dc64f039103360da81131a0d01e60b6800b019a0aa46b8934f032e0dec03c814d2066049c22e80fb02be0cf40e4415f914e09dc8a581ec81f7229c07d93912251049e00881c91d124c72066c14d02da049c05083e900161ad40a783310a360332093c16d02be002c0a680a10ca209fc324864f013e049c0bb845d057505de050864907d2193c35a8011044607240548205238e1b7c1da833111ae13447e38176819b452c0f28a2b01990aee07d93910d71057e35a816d00160534050815f114e0fa40a783310a3632c489440fb969e32f46808d1f01f64c6a0afd14902d905360b6916f11da053447682091afa13040af41e5859e0b4453f40cd95ea2b440668ade82db05b40f282338012167a0f2c1e5046633d49fd423383ca333428a8cf30ace4fea0f2c16d00121b1c34a912310761df435c81e5223208ca0f2c51503c908ce050807483cb0024891883b0efa396408690f1223204120b6c00b02da07941198db5058508ce0b6914b03cb08cc891883b0efa0aec891883b0efa1a5436381e520b22eca16acd7520b10b2e2b3882082db05b42cf8233a1f62efa0b6c2330d6a14b4198925702da436a163cdbf081a3dba0b6c35502da15a43348d7c846736d4891883b0efa396482c82328587167c58042bba0b22e42155d15326ed0a6e6ed84d1061e144a0a0c0d721490486345814080ff01fc090429984124662090c209024237c2146c3232675057e25d815e850f4ba4a154281a78e0e941a5427986aa4dfa139ca57089a29020bbc1770a2509ae6658d0f089a34d2131c285089e4fb2130c6530791096e1b1932484a3189c336424f8aca158c5984181a5be25040c0424d86fa1952124c3e12191019610a8064848723e469c421b843634d2120c6cd0d92306211ed033046e1b9a11dca1906ae280a119cb9d0ace2e42115c56717e5088636386cb1a3504a651481291459086e608827116b1086641a8fd125da202c26f41cd8d3a1b640e6885e842b085467883db07be332a10ac3dd07be32b20acc1591de1083e2c285810151057e11d815e8417082c6eb85d51bc108361f381f28417175c2a042039ede10447b941ff84864c9206dc0db049107ce0f981ff1cf637fa07ec0fd011107fe75184091bf107f63ac826c83cf3bd46db413d8b0604f20d9c1e7036507ee366882e83673ef40fd8b931f7a07ec5da81b30a362e8400580cd177507ee0d985211f7a06cc15d851b00ad06460c885670ac633020fac00b0b3d07c633e84e883cf14840d941e58aca1ae20efce8904ed07762b38b3283b715945f341cb81422fca0d9c00b03663ef45478b771402072c58941b39f7a06cc005916113fd06ce7de800b0365072e35e88450f5221043ae82bd0eb609b40ae89ae836706cc35e883b10822114403877d0eba1ea40e5932516220af43ad82e902ba09b20e5c59f151506ce8b08b74833302249c393570f8d0646655856519cd039635780e482df0dd40d9400d801a0d4a076c0ed02dd0426355825a806300c4084418b8072325a0c0c6c9247105c623e8452800706fc001416f837e41e20b3c6cd265105969ee826080ab01541f7416187be0f7451b412184123bbc08981b0822b1a4408a812080230304008404b80962b642b28ac6827704ec0b0415f8dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x1af20fbc1f700f200ea1a4c8d1121d07de01d892b0016248c992927d2451023609580d8807700ec28f808c809f1584027408d91b2272c4db808d012235da01dc03b1396028448d88d10f2a206c91489b68077070c01d417983ee0d220a5c37706d103c60a58404810705e404180f103610d6632480f883ef07dc1d84353a26a0ed21a8c9ff14ce0cfe36390348627088c843430ba6164f12173c34300cd0b6e0448087018a1fca077c56707c203ba169c12b1c390b0e88e81aa8537074487e41098212381a139c785222907c633d81c883ab44640d5414f87ba467a074c079162901b615e807303d209b437e875a80cf284c03381ab00c6286c36380e904e6282a033c2810a4607c45058a17142603a414083dd0ed2159c2958a0c80c7285c03380631429019e509828114161464506806d01a2283a031c063141e0a045098a0b00da146450640638ba60a04440806306aa148c4f581d5029e098c503806714250a1e9f2845a81d3284c13182810c3a03a2140ca1903ea284a067c5bb20b21844990406780ce4fb2037c2e900de033c3c141f1946201ec4f6829b050200e451a863d145e18940f88e7d13ee0b3c46e8793001e0a1a0f8c039146a27b41318a1d03e20a1a14dc07b0b7a27b47418287814e2822140ca3303ea01ea139c5650205098e4ec826304e607b42b2852b13bd09ce0f689db0ace2762131c9e703ea27820f6c1ed13c221e443a89d3014e279402189d483db19bc4f381ed0a56098a0f6c9e113b607b47f342638142059c4ea42539f864162122c2c3048905d60ba830a82bf159c0af41218d0a0482128c56128d1054606a81508307148c01c41018202060a116c55f1da1077e0ef804a843f1acc14d419585fe0a1a0a8c0d702a1049605e8124831706540c589d6832b149c079418b81e6147c0ca8aa90316087c1aa80f3157607a401c8ac506ba2a5c7578ab90a322aec1168ab6832b062c10f835501e6009429389d7032a483428c8a97156e012c168812b2111062e128818b1576159455a4251950603cc29389d701e60094a2e8252843f03cc10f852713ad087e0798253043e062c55d80f30256158c1318ab904a216342b48ac504e62a5c9068aa903d24d4453d4273a23a4d441b34263825603cc14e941d152e1f9490687a9212a2aa2128d247248a094454b42538a322ada10fca83031603cc28c8ab7009604ac01290128317147c079cac11586002c01c807b158a16f4729407b8502009410f80f300f63094140826280f709cc5c18b2903160e64140802510421e8c41d82c1192a2af43ad8253062601ea129c2731706062c1408025104220ec1608c95105e41d429a825314590b06004912284a7094ca138c7284e709cc140c253067e31ca139c18b06be2ca4012916b1579094e13982530a3206cc64a425384a62f741408c95054314ac050428184a62f7416b80090316448c41e825317ba31941c8846718f909ce139852b00f23252139cc65004a321c2b286d10f0a03cc131c25317ba062c012920d1bce3252129c02526520cdc0c58253067e14646394253992a094c00487188407080c6df41c38a32012a070c37b050235c2021c5bd05a209c488c8ea70e761e043bd80430ede206c87f82891d1e18d431b91d701c211a4150848903861be2128c18d1211058e0b189411b9507f616d82e283572a740d58c0b181207f45b4861b21f506ae29181aa83fb06ac0fe8523181507f61198c0882170af408581fc835706ac6058bdb1812149c508927b0a320362127c3dd0c3a0b520d5c1ab181109167a18f41081a36da07cc0f904a108ae2b2859c845309cc5374201a0b22e7a0f8c27106a507ae2df8e8282e31a6c432416b82d605c20e5d06502a505fe11f817e81b32cf40f58c3901b201e467440d983d630e406c8b9b1cfa48343128bf319ca44649858f8281b3338c56c80d918e218746648ce681b3036467586c703d630e402586291cfa40d45cd40d999ce0364674800b03960b445158ce281b3339c0f58c390d4203643058ce319922e6c1928e6d049e2fca06cc1eb1872339c4b88e7d17360b3c82c877b015e089487f80c30182072c06c8dca83d7339c0e5831d15b1076e9418191901e1e14171867b0205062657b8c4d1a522d4c18e8c0a826b0964354937a808304d402040f5859e03d4478417f845e3d1a0b8c11106d904ee0bf9356826b1c54879824480cf4a246b7405780ce4a0a01fc2bd107621143b5877d007e0a2a025c18900ae05c402580a103220c7409d40fb85ae067c757835106aa09bc131405780f204d465881db0c1600841608e7d0022015c16780a1027607c41aa836503d603ec84341f1832206240eec27123a9076e0508191051e04ea0d5d14b153905c66168171186104ee09d822b17d504ee2b181da807f0b8c17482d3057a1ea43af93ed0eb609b40ae81bd0356158c01f4013802604ec0508c168027077400981f11a29004e1aa813b182e004c62c85491d5e1a3c5e087a106be34f20eec1f11a2a077409d8c170026316410086c91a7508061e586d103c61e146c193b283e307743658ccf1a621b44417878510120b8c33f85cf10da0f742948c9a83bb333c09d8c170ac21b6c68a413b960a2d740098c59063a34ea077c2e720021e0c2e780cf8fc607c2009c0131782395c66780ef19ee159c06781fb182d) (ReplayFast.packedGroup 6 0x44e1688029164641ac0a440f381ce00e403d80a70b7a00a40128b6317aa2f9434e82cf20b241ac3bd8bd70de614ac26282470b39039e014920d064a39f43538cd30cb2199c332818b045e0ed41d685e106ee08dc7bc83451ee62e8c7aa80e7037232bc186868b212e3db40898f711f8e26a410f81e4805300a4079807a81930abc0f180c881e7452c07940c986ba05b2038c515011500a603880291906009428a8c790abe3f54290940880e302845f180291906059c2b08c6a80531b5c5f1816704ea2cb45f1816722321df43d1877b21fe0b4401c8ca100e200a40794071965a253c1048277099a01c41dc8c9d01920d546e54135816e022c28f8cf0816f022c6788173027a04d405b417382e6101c09e80d915b6022c67889790d560ca45238073015e33bc1648ca701b612b49cf8bf5167e08bc11e82711b7603f47ad41738116060c678413d811633c49dc81350c4a2e7456d808b19e205cc6764135811633c4293808b19e204d40a181e0826b291c56d8cef0d9203640259141167d022e04582f6813f027c410408b8116012c0af883b014220840fa809e81170bdc0af883b027204f40458193042e208206dc6a101b64ce42d880a0821306149f840db8212148c27d8101007207449f88233026a036a0e8c5230072042408084fb065214c40c2820c821342749a783e91c120e9c9dc85e1021207441114109a13a38241d393b90cbe08ec35080c50432060c28c83e7021207ca11dc78d074e334a084c10909f610149a791528123024472e42338a320f9a116c1b126da06d2066c0cd0361082e82c911916c9023e105808e84531b246fa4221a0b24a343ad41e183c231040f7cc3b187e06cc0058f5902bd07860f78533184230ec555861d03c107be050804b02ce2f220f0cc3f18764c9440787852232029c5e441c586fa194490541bd905e167c1c2417782be20ec00488211cb21b2c037415f80121af206fc52724f6019a00bc3a3073a0a2c0de80de8007005c00140bb802e02ea09fc01703dd03be00b911e81c7005c39240dd99a22ce41388bee818f0f84077867f0d02173c792815e80c708bc06a80630da6031c3778027038a037407186672771038e14b8667080e078206ec063018e1b4c01381c50572101c15a810901ba1b0c05c85191f0a0b5c1ef817681bb4ee427d80dc80c71b4c01380e30c1e03540638229101e1e1488c8063014e2f2a031c6d3004e038c30780d50452203c3c291190d42146428f85270142018a084c6a10211038e07180d58c4a0352071c0e3018e311c5a5822f15d20af41a28f6881c71b4c013860b038a03569dc86a126c21e3432480e52105016e02d9360818f1b4c01386a1045e038c0e2813f018e030406a81d106fe0bbc84384fb0762101c3308297277207867c58f910a8a10446e6413f828604fc11281e0827f088409f80c5017a0682114d3251a2635bc57541e182de4694189413f8da6009c35080e3038a08bc0a181e104424ee409f85e107d20bb45d18ae904a62a22071c6d301c6334a110c6d301c5071630e860f15d104d636181f281c7009c194851901c60f7c11786c3080e0f9c7c2861d24f62772071c06f004e29144b68ad7015e01cc06180e3064a4d3c1bd81c509fe0212071cad700de009c5cc80e319b64d84324862509f613d409a8606835301bc350804b035203645228b99186e070415941a9804e49ec03786a113fa0b3c0d4802707be1cea0fbc6c31c45009e03780270072148c6878cb91a2e145c9048cde835334146248cdd067a29520bfc6a1103d05de59d8cdd0f622fc2013c07902ee00e40fa8bff03ea1b340bf802700161ae428b810c82ff07d43668d0127221bea0bbc039036600241c1878d046632cc3fd8d0b0d2e1ae42b2810d0a523402031c1ab00c60cf45f8417383c205fa037c17300de346a0b9c1f51a2101be688806f0a323382071c23f0c2e070408d40ab82560cba037caef09b202ac31f806e8157452c68d406f95de148c64283df0c3a01bc095852714b102460558f60811f377c71185dd1c61015669c81391a4101361f18065014e33c44dc8ccb04d6343c3898ebf0fc206343e58477013a06c410381f904ba08840538cf11996343c03d84c702e500c65208031011d010e025816680631454048812314ca010c5128209148229bc52683e1006202740d8818d009a295c116907f280901360218a2501223dec2bc92051fe235f2018c0911ef601545328a41149a0f84091822f01c600c40268e6081c729042b38a570452038c11640918086289410481af031a29bc5328a4113ea05dc0484093a232019a021c043014e2992021ca65002e27d453785bd112e019c16c80430f920b9c1908a730c760d549bf823a8123029c140408f94ca29bc04792091499023e5328a6f14be29042b286c90b7a467c1ee8517146500ee15e87a90ee613241ce82852526019a014cbe3099230a200bc01703ea00ea00bc9b3002e00ec0fb8399036600a440c883d058226ea014c03b03ee0e640d9801703520fc435886c9011e024c04889bb12c60b0441d86370f221fa42dc867d068240a4487898f05ae00a416589768353024c04881a8802f0d941f883631076205c3c8803b03ee0e640d98093012226cc1a485bf0706005c31c4365807607dc1cc81b30fde0d8c41d879106910d8e01d83618016)) (q (ReplayFast.packedGroup 6 0x1c40fa8385001601e4410810501a600542b380c91865005606481ee80130054013800b00ea448c41e8071001207d403c81bd072230cc01f8b34802b002c03a91231072407c0cf807903660054757407580b201d436d802680eb07d40388ccd070a158437d401586aa496c00a405985ee028402c407185ee057c41d877d00ea01c405081d480eb166c050859b05ee01660af883b0efa07d404f911900e90026004859b014207d454f8009159a159497d805880130bdc0fa808100f22ab40fa8afd0d92057c41d87910efa20f40048acd105e0e442b3802715b604e458080c9153e0b5c233408183ea2bc203fc553004d016641d836080ab009427d810103e500b6350802d08e605443279080809f0f6c0124011809e0044629404f809a013c1cc8243182201645ac404f809e3044026c04d0141013e02786d30a2a0152027c04f1a41016616888fd15fd00460088d21009e0202008c011009a304202acd3919e2166c02a80270abe4cdc5ac8b791a69013e665856502cd004602c8d3516b209c466580c100220a64013826b031a013a02cc2091a6a2d6413883370732016436989b900fe030c06282c9024a43b413f81a1051a0d54182822f14ca3c7c76e8157068501fe5ac827105320634753405998a626e469c80af041204cc02c807f182101661ba8059273d01fe69c8c53015e04cc6658139004e158469a8b59066e01fc16490ed06aa2de2057c0a1043630444dc8133044a02bc05490ed06aa0dec8eb8bbd1cae1e4a026c6db0a3a145402640818142304203dc17d26ad01be1ee825080c73abc0134053803a007c2e3403b80a60872013c08101f6009409f80270a32012c03d803b00c6336406f8ba880c703ec013851901020f9c03d8107004a018c1ee806f0d8e08bc7b686c31f0a18749e88ad6820f04fc0138519009601ec04080fb007600945d380d901bf0b3c09583db244501ee013852700f6009c28c8a4480f702042b3810701be01ec0f64107804e00ec29389fc81bf01ec04080fb004a093c52940bb83e60092040c0811946009c65980fb004a149c93d8a388077009c01d8e7d0c16483405d8bff00c6301c06f8bf10a562fa408140df804e00ec90680fb01be009207ac52700cd02ee01380fb004a0b4405d8cb30102336408683db2896149c52940bb804e00ec05d8e7d0c16015a05dc027007639f43058325241a03ec0128cd31a1630040588cb48077009c28c803b01f6009403d8a1f03c249ec622407b8a4e009a01dc0270a4e03d4083859b007601ec04080bb1751020628c8026807700ec08381e90b36043c07a86c727a23cbc0a481450eb602043d241498b361b1c025914115ad05160508a9a820f051408380270a5634020a2c13f020e01ec07a80bb174d04fe28f8026820f04fc083810f01ea00ec0138533004a49ec0538bf10f92337209fc10f01ea02840d5835d184e2b9209ec2cf06be1dfa087cb490076009c2918519004a49ec59d40f5821e00ec013806f00c601ec5d48b4901ea041c68080a117fe0d5c804878f2129043e013806f00c63432083c52b004d03d6013806f00c601ec28f813c8077009c07a8a5313de28e4363802704c60af41de8f7f00ce27f416b803b101e47845858a450a5e009207ac06f00c6294a05dc04b059e0d7c05d80f5148a05143c487a310ba312c833839d073e21341488571027e043c0838e9a828b1b1c41040f586be42540e087a281770d7c4c480d914a23c2c095877b0efa03d480f87a31e7e21341ce839f053e06fc24780eb017504f61cc802703523404037813d004e0e640d48a53004e01bc350833d03d2088456b413d804e1a840258b9913fa0cec5d3407b80f62d2207dc523004d01ee0138ae7057a01ec037825b077a2ffc16b808b272e14ac086408b857a0c6481d407b804e2b9c686831d1fb62ffa013c0fb00f601bc045813d004e2ea40af883d0ff620bc28a9396804f051403d802701f6184c2cf414580f603ec01381450c32167a0a2c13d00f601bc07d8ba91a16057c3c6883b07061df488c8bfe827b03ec09e82eb036501ee09e80fb036603ec18d814500f6052413880fb001204f47958c44829303ec369817702921454086414981422fa20a2c0fb028a2d2203dc07b01f505160af883b100e0024992807a827b01e407d4113a33e09cc36840fb8226301407d81668227029c68740fb87c6145461e40ef8a520092073c3df0049038e039810a80f70c6c686405f8f3e1fdc07180ef00be0bca01cd035152100a69cc8d6e804b01ec01280e7049200e45978c9f03160c740538be4804b039c0128c1f004a2c8c63487c9014e2f52012c0fb031608bc0738025106a20bc0818fd502ce1dbc83a860b0c22048c171867f059a467c1f0813d022619a44a58029051611bc2348f8d08b6117423a8033028a2f5a014c149005104f61f080e7031600a428c8b25057a0782089c02902263d9c09e8f6508d20a2c0a4cb2505422c5a09ec2bf092211d435186a70401044e253846308de19b47b2828b093a11d459240fb8ac2159c0c580290a32039c59281e118de31dc15e87c91efe2f5c07d8b7c81e7159c2a640e781e6039c0148025170a147c19c903481e7039c079807b0b7a0094168873b11ba1db43c9881902262c3c5bd8271051211ac417411380f616f40898271001e0a2431b84690299) (q (ReplayFast.packedGroup 6 0x20601282e30d02092c28c81e080f300b401c860b000e313c5e7828f18ad01de06480a1003101be1ee802480b71b0c79a4053848a009201cc053004e00b400c86ad000e032402d80611cfa1b141938039016e01bc03c812b00ee0a740d5407980ce098c4f9831d144101de987833d05a22f32037cc0f031e298a01cc04b0d9600e4037826315ea0d6c558406f80961b2c03b806f163a2f448a08a1680df44643c0880b1ade01bc5344077835602fc6924039809601dc0d580d905a200e498789f080ef1b2c037932900cd01be365835b03c20b4ca0e40618192016c0258053004e1b2c016800700260204004405b8a3200b400c86ad008a038401685190012001c0098053004e1b2c06481890aba0202029c58d005a00647e988d700c23f1c10f4045802200240a6803901f500fe0b381aa805b03240504019805a006435080070a46089402d80f1007e13d4372923b03a60a4c01286c30cbe4e3402281f2807f0064350802d05260064350805b00a6001c29180250d8601bc0f98087003a006c01f406f845e0a8c13c40538032148c02983e680b7149c00c40538a32006201fc053007d00b600c8519005901161178025061e080a016c3e900f2006406d83b106fe01140e2805b0d8600b403b86a10652001c03780cc80f30fa40bd406f8146071c838811f0229011600c804511ad016e06d83b4808b1a841558286807344643c0877b103643fc168816280570b441678106804316340134019800e004c00c80df037241643c0880b1ade002200cc009000e004c06480190f0241d440592830c2205cc077856503f5006682c9119020d001e064864926c2016c3c680a9000e0dd41bd824d225e0d6401280d5001208bc00c860b229201e401381c1288616f49928805101a203c40a87cd0f0a082c1ee844d262601bc7b284770506080412780e8803319243c6800706f64d8435480e521424212003c0a90c92032401c802103be001c336862500123efc03c4007807200ac00c82350042032c05e80950132025c05480c90986189c003814d0a6e0a6c8cc403981521aa43c6805b0c9208bc0608cd3007203e431382dd05620ab48268f5500f2034c13880ee80730304669822f01523d843248f7900121e3402d93610ba60324369803900d6011472e80910cda3dcc03c860b0906080418093250f3e203c3af82690d7e02c40c28ec081633c840dd8ee1008a06640b481b481230aec3974039804a334c004822f01521e349b08649019203fc59582bb01ee00e47bb861d01a60c1c0484039804a352400486a90c1600e45d185e50bde13d4304403981be05cc0588565070600e207fc02519a619b47b98203040217bc5d140c18182189419a8187045e0304312832d0f1a189c1818305066a03fc022807b036903fe054862505d6189c28d80d08163037c05880ee81a300941f381f51dca3d8c7a58dc3108e3c8a060c0a90f1a016c9b08649019219b406080d51656040419680f70706452411640c181fe05fc19640a98152148c05486270f1a1924060837b059205bca0d91db04c103060548627002219243c69361054e0344a0d94430b8a09f411788af05bd02a632491490272009415c878d06aa016c06480270d96089405480d500f2070400485bd029e030209cc0c903be008406a80111f7e0022064c5150a3e04e40f286ab001203240d980110b7a04cc08780dd05a20602099c51f0099032628f8139004e0044226851f0022002428e897322de0094009863b0c1e07fa060d03b0339020608181670c2203ba008c00902a200440d48081041a159428a81768103081c040818b02a2060c0be82150266083402580c9057a0302064c079019202040c5835f004e0e7413d87a2842b081c36b802683070544103802700f202040c581d1030608340998eaf06aa45ac060420d80f202040e8818b10421e8c06484c90181060e0c185670351081e0c1855f0012059c008c0a70265002600480108073002401c40dd80120372018c00900610626004818880270024009420180122ec2032c00900c907e6004824083eb002410a41ef80120bea0f6c009117107a60048b7283cb00241f141d18012508a0e0c009187906f60048bd2837300245ca41b380122ce20d4c00919a106760048c3483270024661418b8012316a0c1c00919f505f60048bc282ef0024694417380122bda0b6c0091619057e0048b4482a300245af414d8012236a0a4c00918b905160048c1c827f002467f413380123062087c00917dd04360048b1e820f00245b6410580122fe207dc009123903be0048aa481bf002456940d3801229f2064c0091a7d030e0048a90813f0024570408180123344004809f010234a204fc009013e00440268c190412446441b8781031a202c0d7812319a2030c584409f80122d7c008804d18320d5488c878110161dbc584809f22360ae4145809d1dde048c66880c38012031c58580ef19f5027e004809e8183002458440af8c1e009203cc00900f2027e6948cd1010315940268167183101e60048cd10012013460c801122321e04405808100f207e47ca805b097a004c16280248103081c2608fa280f300244e6825c809b00240264075833a009a038c2d70d2101666668bed166a39a4619403f85c21a4200ad20f004d002e1cd80268013016428a82f702be20ec3c8877d0012) (ReplayFast.packedGroup 6 0x49aa01fc007007e028460d800d009640d201fc005000e0114192803f172d01960028045065200341318065158e04ac030803527a22b2a032c00500ca01141948263025601842b38df480cb0034032806d806a012a032c005001a01140038ae30d8e0c9481a8a8680c31b3c02bc67b0cf24c4202acf4d1db602240438eb71d76031400f8025080a3ae2028ccd30009013620280ba808b00c4006804502aa01449f8822f07ce0132028c155001a0f9c1da822f078601367b68dbf00e601f2022c00d00620f9c021801b045e3db2021c527000900fe363800d171e4f445c540358a3e0012018c523000900ae028834c802f01cc1364005801a0012008c06f21910016002804b014200440b38104802300440958031000a028401a8017064600ac00381ef0096245a008c00703a20014004c04b1fa90016008851d002e00240028065230100d61178d49006a012c0268167017a00fc08240358086005c02680051d32002428e90db0a4202040568def0cce00d2021c04d01de010c00b80d321b6013415c80ef0f62004201fc0570011005e00b804b007e001c02681ef0226002200bc01702be001c00b813f008a013408281e900a9005e01f8007002e1e1403680610d8e4784026810e80db02fc0044017a2320114004803f000e0184026810d002e0b8c4079278802f1dcc3d4804d0d8e00242cd82e9022604ac0968567002e0af40774061809a0512022c1e1008a159c0ce4045800e052436386d10f0a013488c81bc807f001c01f81490d8e078402681bd22321e148f0819c807f001c026803f020a04fc168835d008a057a02ac2d1008b23f404f403f809a011400480e70a3a012c01f40458b36158c050804502ce0432022c0070b3602840f793d10062158c4108759206a245c0b38107059a03bc15e916b06aa451411c826704ca149403c403b847e073201cc00d0095006605282f1012e3fbc78a85431fd5005600a8df9012e3f8200ac025012a37ea007c0151d6d003628c80090a2e0064040800d01a6030c003801102da037c037800f009a03ba00cc22f0a36145428c800d0662146401880390012145c00680191e424fc46df8073012a0b5406140198a32002429e80111f7e4c942d18019101d00e601d85190012145c00684cb0a2a0aec6d08007008a013401c81ef16560c5403f80a30205011601d85150a2e368415d8007001a0e5428c851b009a0ccc0f68f6a8077146c28c800d06623dca010c0071699003628c8517001a146c06084cb045e0cd46a485150075003628d80310182013435984cb0a2a032428b800d269e07bc010803b806200241179357016e00ea010c1ef001201ec1178227007601cc6e180211b7500ee06f822b02e500d67af8f85004301bc06e400d8996032427f8517009a0304098851b00620024359800d25e600840c681d900ee018401d81a100f602c4037810f006a20da010c00d0362027406081370a36032428b808309fe01340188009024608bc058806f0366037476c400d8ad2013406085150246132c0f181a5019a01b404d80c10246013428a80c90a2e15a40f180cd099604dc94f802100aa0eac0d2806d08920814022806100121acc065822702964ddc00882ff056e18ec326800d03fd033636580a3105e269483a82c28197132c060804d034a1454091942103f201b40518fd4819313c4060c519099613cc1eb8515009a030400480bf0355030628c804d099613cc1eb800703de00242ce8565021e02fe168873b002102f60b3810e81633c8c6e1815b1dc9015e1f08112808b0114013805700c20bd2052c0b11fe9013e2b3804f09d500be2dd921c8037049c09440159ad6026475c400f869e003a002c0150266048c10481af000a07641b54015800a048c10481af002a0ed427f8eef223646540038515005e006c0cd80a5215a0bac19283530a3a08c4068401591da083a002c2090b6e19a410485b702463bbc8c1801b000a12ec26081af11da446c0eb821100ee005205bc0731b7d02c67fc85431e2d02a605480af01222a2a054ca8d01022ee2051c55d0ac2064a038c6b300e1009620480248133103401240978822009204ac417004901ce03980248123185c01240818c3a009203cc419004901de29d81a2804f1554013406d8ab2009a030c58b004d015e2c7802680a3067c013404589a2009a01cc007024900b609a8cf28027176c76d40078072018431480250026182c00380c9008a00b406c80a10a6206ac0ea82d10f02202c0288b4f14b62bc415e807303f901469418b5115e6038c52e402d80c20114064802d0a3202da016c03900c200b4366860b0192070c081402d807201843148025008a004c01680c9000e182c028853100ce1a8403680570aba009c266841f0f4a0c7c84a406d963601b454f4057a5d60aca028c04b17ea2fdc54c81911add011603080c900261364025802d007e1a8419e816701e900663c281d480270324050803900ee00640de80070026182c02b8008803300e406480a100321ab4028837b1ae20aa4022866102f101de01c8629019201dc016814300f202441aa860b012a4a0c407878503aa182c941880f0f0a20343f18080812b2f345908c5105a20772048c077005a050c03c937f0c7602445e68b2103d63142048c03900ee00b4064860b028601e4941880f0f0a075440687e30c52)))) (q (q (ReplayFast.packedGroup 6 0x22a014c00d194d00460068033017e00dc34d8001008218440178ead002235bc4028029203e2054166803d245a32aa020c00d006600dc563800d017e000434d87111d5a2a1c54c82d7007a00c4057403d8002076c0b0800b8ac2002a008c00d0c2202fc5b38b19008e00440334037801a00cc01e8611017e001c5a380cf006e042c5d28047149e0354039403d801a001c5714037801a0102019c03d0066001c01b812b008a011c3088d6f101e1e1417181f11485011601b8047006604ac01e86110d8e011416b8d6f100a407c40a81c9245a28fa022c037008e00cc095803d016a024a01bc00d000e00dc022803d0c2204bc0ed4045807a184436381c900021a6c01b80c31d5a029c5b240418096076a019c03d00621844019403d801a00f4131812b0082012c06a80af0067039c9e2880d0fc600cc34084e6808300f413180310b7602bc07393a526061f8201ec007008a1b1c01b85d3008e00c405481c9150900de01880e7015e16ec01e403381ce139c0329222805f000411f835f1e7e073442f867f0231009e006852100950096060835f1515008602b8df4803f1c441af8001059e41649b4877b027a3dfc2478787037e0a54075906700be097c5158642803b003454c40118216069c0ae802e800b003456f4003801a2d0a000c0270c7a00040018005003a0044551401d8da60cdc06d8f2f1cb6078c0c691988023029c57e40058c7618f400080530006001457e822f00220d740538aa280233df42eb8f48800b011c13185d300820134008866d000a01541178aa306ba3cbc6e0815b1dc500462e992e915fa16ec1528255003a00cc00881651545004615c869b0ba61b1c16891310f4618cc01b400380a6011c31e86c70062000c0398a630122003401a804b002228fa001c63b00a6034401880910ba6011c0018021011e13ec71786d51c1e007c9008c2301ba1012010c0350c76010470786d51c5e13d401b8051057619b2001c089078603f401040018c7a028c31e8049000200c42e9815505b6055402c8015006201cc00080910c82174c27d8e2f0daa383c020801f004a480402e8035080a47fc06c806f1b6e000c3a280ec800300c4034807302aa0244000800d017e00c431e85dd018e01cc04880e72242046a034c63d0093010c0524001800201247c5406589ba136c18582e480b70034036403d807a4162000c0ef00010166072800080ab065400040538172000201bc037000101468058000809b0c24000404781a60002020c3030001009e04d8000804b0c14000401f85fa000200cc0350141005604e8000801f3a5c1e18d648003001c0288015008600c400080190a0613dc0908071003e36fc0078310803f42a40078404803308bc00c8015008600c46df8f6f1eda3b6c012805a802b00c4006806b003e016c04a80150062000428184f7024201c400791b3080a42a47b6401f8002199407840198062019200ac3e70175003e00080d701d20212000c0310086000400a8035001e36840a9400f802a033404c866b0002038c028811d006a003406f84ff0a06001c08891d920ca2e8c007805304c601140ae808d0f8601d200ac0010a060004071805b1a1213fc27c801502d6007c02d8015035a009c1098018803f073c00681ca800301440188001003e08bc020800d00fa3db2020c007006a0f9c03f80a109e2098c05b80e102b1007e11780350002007c0348ba2803f096412b80d7057600cc84b804c8003010c000804720c20102000c001003e00c41e1401f845e3b6c02d91d10082007400f8257209a01e49c680c5080a3dbc0128f6c80833b6c04390cf088a0082000c22f006a000401881088003098c76d805b233647440d6805900aa10c400080c91e663cd40208e5480033ae400080411d6d03260ab8ee080ab098c8e8805500fa3bcc0ab8f3280b3474406480a109e6051c0444013800e0112002c01300090026004805881e31b0400240ef83ee0012074c00902810396004831681c705d400240e180120b1a042c085000902e600480b881670024059800481bf00240db40dd8012252a06dc00916dd036600487ec81ab14cc00240d3864e0012068c6a700090336352800481971a8c00240c98a5e0012063c00918a1030e0048b708183002455640bf8012078205ec009186502de004838e8163002451040a58012288a051c0091561027e0048b74813b0024195409b8d86001204cc6c50009025e0048b208107002462a407f8a62001203dc009179901e6314800480ef14d4002406f800a016c3618e2a80cb00341f340618c4a001202dc22f1ee5014e00280530c161b0c02d81e701323cca022c061000a011457c85630a462c040738196808b1474580804515c6146c0328262808b0014022853504c50116580804515a9019656a804500c30034571404580de03ca00dcfbf17410026002851f008a006c0958061001a0022022c005001a001c0258045064a028460d8167206a2d9a00dc005000e00340258045064a0ca400d89fb067e293a00dc007003601943c0878310161f8c002800d00960114192832906a2031c1f08ffc80cb0014003800d00960114192832906a2446401fc0a700cd006e006804b007e01943c187e300350196002803f008a0ca41929458803700140228329001a28dc51d87811016148c0028065008a0ca4006801b0102) (ReplayFast.packedGroup 4 0x3456d4029801a29d2013c00d19f100960068cfc802f00340164015801a2c62008c00d17f5002e0068bf4801300c401a800d001202fc02580e7000e028460d81128013002402180b08013003406380bf025602f42b382288003003400880010026014c023800716b6299c016808302560af417487810efa1d743d18cd71a46035404880168003004434d80010016002400a8025004e0e4a00ac04704c6005436c885d0156009e2b38acc802b011c131812b01820d541ae8a9f00c6157c0104009805e00a4000869b0022002400a8b111d5a0af45b5817106aa009c17182cd069600ac137902d1721009e3639075004e20ba004c02f0022002c023803306ba0d5401b812b001100de023801113e6019c15e82d700560d2c1a38a3a801300bc008800b008e00cc1ae83550da64f043d182e90f061f8c74e806316360af466b81ab01aa013c004403380021a6c0b886d9057a21744f9877d284d00be014800b00021a6c008802f06aa027c02380b102562eba017c011001600a404f8047016204ac17487830fc6025c0008e9d00c601ec0f580c68053002c00086c700220b3c11f811720b21e148f080bc8017003400080bf0052002c167835f007500a6006801115b5002e0088029001a02fc000869b0d8e3ab459f8b9d17ea0af416b81710016)) (q (ReplayFast.packedGroup 3 0xb401c833e8003002400080610196020400f800d008e0104147803e801b02cc01c800c80030024000800f0066001c013801b008a011c017801f0075006e0048001001e00cc017808100e6042c01b400f800e0004021800f003629b413186c70102000401181028037003c073812b014e006c88e87810f06202c3f184e70cfa173a00dc00115420204710400f8002010c530812b15f601cc004822f16aa0af4174800f0f0604ec05687e31b86013c025400d801a006a025c00d05f101260068b3e808b00345244041801a292a01ec00d19dd00ee0068b9e806f00345a04033801a33b2017c00d15b900b60068a868057) (q (ReplayFast.packedGroup 2 0xc01a80a1008600e4002812b004100165338a6313e62e3403340038002039c02d81968003001c000801700260094040828f014e0042000c009000200f40158049057a1ec400c800a800300240008005010201cc085800300120204085828f014e0052002c005014e00743e4802880030004131804700ee) (ReplayFast.packedGroup 0 0xc40048001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34512 : (runProg 6 (evenMask 217) (s34512,get4 s34512 0) p34512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h64 h78 h84 h90 h107 h108 h118 h120
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s34512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7797,(R u1 Z4 1)⟩,⟨(R u78 Z796 78),(R Z4809 u117 117),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u107 Z1805 107),Z5561,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2661,(R Z6845 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R Z188 u84 84),Z3996,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z5089 u84 84),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R u7 Z1986 7),(R Z5683 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z7045,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4376,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1370,(R (R Z5182 u84 84) u114 114),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5817 u114 114),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3339,Z7264,Z3339,Z3339⟩⟩,⟨⟨(R u108 Z588 108),Z4584,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1591,Z5447,Z1591,Z1591⟩,⟨(R u107 Z2432 107),Z6752,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3568,(R Z7541 u18 18),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3818,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z4832 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,Z5588,Z1845,Z1845⟩,⟨(R Z2689 u56 56),Z6866,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4136 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1149 7),(R Z5110 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z5707,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3045 121),Z7096,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4422,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R (R Z5241 u86 86) u114 114),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5841 u114 114),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3386,(R (R Z7401 u18 18) u28 28),Z3386,Z3386⟩⟩,⟨⟨Z641,Z4654,Z641,Z641⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5469 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2463,Z6772,Z2463,Z2463⟩,⟨Z3614,Z7607,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R Z4857 u102 102),Z935,Z935⟩,⟨(R u108 Z1862 108),Z5615,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2843,(R Z6891 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z320 71),(R Z4196 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1196,(R (R Z5134 u84 84) u117 117),Z1196,Z1196⟩,⟨(R u120 Z2076 120),(R (R Z5734 u102 102) u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u108 Z3107 108),Z7138,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z515 u43 43),Z4488,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1471 u30 30),(R Z5272 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2304,Z5959,Z2304,Z2304⟩,⟨Z3446,Z7466,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R Z4696 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),Z5501,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2522 57),(R Z6797 u18 18),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3663,Z7671,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z980,(R Z4889 u114 114),Z980,Z980⟩,⟨(R Z1923 u117 117),(R Z5655 u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2911 120),(R Z6951 u18 18),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4321,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1282 u90 90),(R Z5155 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2154,Z5767,Z2154,Z2154⟩,⟨Z3256,(R (R Z7205 u18 18) u28 28),Z3256,Z3256⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4530 u102 102) u114 114),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1563,(R Z5312 u86 86),Z1563,Z1563⟩,⟨(R u62 Z2356 62),Z6731,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3517,(R (R Z7512 u18 18) u28 28),Z3517,Z3517⟩⟩,⟨⟨Z754,(R (R Z4762 u84 84) u114 114),Z754,Z754⟩,⟨Z1729,(R Z5528 u117 117),Z1729,Z1729⟩,⟨Z2640,Z6817,Z2640,Z2640⟩,⟨Z3712,(R Z7741 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,Z7809,(R u1 Z12 1)⟩,⟨(R u78 Z800 78),Z4814,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1819,(R Z5566 u114 114),Z1819,Z1819⟩,⟨Z2665,Z6849,Z2665,Z2665⟩⟩,⟨⟨(R Z192 u84 84),(R Z4006 u102 102),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R Z5094 u84 84),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5688,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z7071,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4392,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R (R Z5188 u84 84) u117 117),Z1375,Z1375⟩,⟨(R u107 Z2228 107),Z5822,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3353,Z7273,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z592 108),Z4621,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1597,Z5453,Z1597,Z1597⟩,⟨Z2437,Z6757,Z2437,Z2437⟩,⟨Z3574,(R Z7547 u18 18),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4839,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1849 108),Z5596,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 Z2709 120),Z6875,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4146 u84 84) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5115 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2032,(R Z5712 u102 102),Z2032,Z2032⟩,⟨(R u121 Z3055 121),Z7100,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z455,Z4452,Z455,Z455⟩,⟨Z1439,(R (R Z5252 u86 86) u114 114),Z1439,Z1439⟩,⟨(R u108 Z2279 108),(R Z5848 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3415,(R Z7413 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z683 78),Z4668,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1640,(R Z5482 u114 114),Z1640,Z1640⟩,⟨(R Z2478 u64 64),(R Z6779 u18 18),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3619,(R Z7633 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z942,Z4863,Z942,Z942⟩,⟨Z1871,(R Z5628 u117 117),Z1871,Z1871⟩,⟨(R u120 Z2856 120),Z6895,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4208 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1228 120),(R (R Z5140 u84 84) u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2102 57),(R (R (R Z5739 u102 102) u114 114) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7149,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z525,Z4496,Z525,Z525⟩,⟨Z1487,(R (R Z5286 u86 86) u114 114),Z1487,Z1487⟩,⟨Z2318,(R (R Z6363 u18 18) u28 28),Z2318,Z2318⟩,⟨Z3471,(R Z7492 u18 18),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z723 7),Z4708,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5511,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6801 u18 18),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3672,(R Z7694 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3915,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z4894 u117 117),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1931,(R (R Z5659 u102 102) u117 117),Z1931,Z1931⟩,⟨(R u120 (R u118 Z2920 118) 120),(R Z6956 u18 18),(R u120 (R u118 Z2920 118) 120),(R u120 (R u118 Z2920 118) 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4332,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z5167 u84 84),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2161 u58 58),Z5772,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7218,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z574,(R Z4548 u102 102),Z574,Z574⟩,⟨Z1574,Z5424,Z1574,Z1574⟩,⟨Z2401,Z6737,Z2401,Z2401⟩,⟨Z3527,(R Z7520 u18 18),Z3527,Z3527⟩⟩,⟨⟨Z777,(R Z4767 u84 84),Z777,Z777⟩,⟨(R Z1760 u102 102),(R Z5534 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2646,Z6823,Z2646,Z2646⟩,⟨Z3735,(R Z7747 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,Z7825,(R u1 Z16 1)⟩,⟨Z809,Z4819,Z809,Z809⟩,⟨Z1825,(R Z5575 u114 114),Z1825,Z1825⟩,⟨Z2670,Z6856,Z2670,Z2670⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4026 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5100 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R Z5693 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7075,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4400 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,(R (R Z5216 u86 86) u114 114),Z1381,Z1381⟩,⟨(R u107 Z2234 107),(R Z5827 u114 114),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3372,Z7335,Z3372,Z3372⟩⟩,⟨⟨(R Z621 u14 14),Z4630,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1602,(R (R Z5458 u102 102) u114 114),Z1602,Z1602⟩,⟨Z2441,Z6762,Z2441,Z2441⟩,⟨Z3591,(R Z7559 u18 18),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z4845 u117 117),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R u108 Z1853 108),(R Z5601 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2738,Z6883,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4167 u84 84) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R (R Z5123 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,(R Z5725 u102 102),Z2048,Z2048⟩,⟨(R u121 Z3059 121),Z7120,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4466,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5258 u86 86) u102 102),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2284 108),(R Z5855 u114 114),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3427,(R Z7444 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z4676 u114 114),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5487,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u108 Z2487 108),Z6786,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3644,(R Z7644 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,Z4876,Z961,Z961⟩,⟨Z1893,(R (R Z5639 u114 114) u117 117),Z1893,Z1893⟩,⟨(R u120 Z2860 120),Z6900,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4231 u86 86) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5748 u102 102) u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),Z7156,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4510,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5293 u86 86),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2336,(R Z6717 u18 18),Z2336,Z2336⟩,⟨Z3501,(R Z7499 u18 18),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z739 71),Z4732,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R Z5517 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),(R Z6808 u28 28),(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,⟨Z3689,Z7709,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z160,Z3955,Z160,Z160⟩,⟨Z1032,(R Z4900 u117 117),Z1032,Z1032⟩,⟨Z1939,Z5665,Z1939,Z1939⟩,⟨(R u57 Z2939 57),(R Z6992 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4344,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1361,(R (R Z5172 u84 84) u114 114),Z1361,Z1361⟩,⟨(R u108 Z2177 108),(R Z5777 u114 114),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3318,(R Z7248 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z579 108),Z4564,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1581,(R Z5432 u102 102),Z1581,Z1581⟩,⟨Z2409,Z6741,Z2409,Z2409⟩,⟨Z3533,(R (R Z7525 u18 18) u28 28),Z3533,Z3533⟩⟩,⟨⟨(R Z782 u14 14),(R Z4777 u86 86),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1764 u102 102) u114 114),Z5543,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2651,Z6831,Z2651,Z2651⟩,⟨Z3752,(R Z7752 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4824,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R Z5582 u117 117),Z1834,Z1834⟩,⟨Z2680,Z6861,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4042,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5105 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z5698 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),(R (R Z7085 u18 18) u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4414,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5225 u86 86),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5834 u117 117),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3380,(R Z7359 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z629 78),Z4644,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1606,Z5465,Z1606,Z1606⟩,⟨Z2451,Z6768,Z2451,Z2451⟩,⟨Z3609,(R Z7589 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z4851 u102 102),Z917,Z917⟩,⟨Z1857,Z5610,Z1857,Z1857⟩,⟨Z2745,(R Z6887 u18 18),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z316 7),(R Z4172 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5130 u84 84),Z1182,Z1182⟩,⟨(R u120 Z2062 120),(R Z5730 u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7130 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),Z4476,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1461,(R (R Z5266 u86 86) u102 102),Z1461,Z1461⟩,⟨(R u108 Z2294 108),(R Z5862 u114 114),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3437,(R Z7452 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z707 7),(R Z4688 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5494 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z6793 u18 18),Z2507,Z2507⟩,⟨Z3651,Z7655,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R Z968 u84 84),Z4882,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1919 u102 102),Z5645,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u118 Z2905 118) 120),(R Z6947 u18 18),(R u120 (R u118 Z2905 118) 120),(R u120 (R u118 Z2905 118) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4247 u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R Z5150 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z5762 u114 114),Z2136,Z2136⟩,⟨(R Z3233 u64 64),Z7185,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z548,(R Z4522 u102 102),Z548,Z548⟩,⟨Z1555,(R (R Z5301 u86 86) u114 114),Z1555,Z1555⟩,⟨(R (R Z2346 u110 110) u125 125),Z6723,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3509,(R Z7506 u18 18),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4757 u84 84) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,Z5524,Z1720,Z1720⟩,⟨Z2623,Z6812,Z2623,Z2623⟩,⟨Z3696,(R Z7734 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z164,(R Z3979 u84 84),Z164,Z164⟩,⟨Z1049,(R (R Z5068 u84 84) u86 86),Z1049,Z1049⟩,⟨(R Z1950 u54 54),Z5670,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u57 Z2943 57),Z7017,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4364,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1366 u28 28),(R Z5177 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5782,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3328,(R Z7252 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z583,(R Z4568 u114 114),Z583,Z583⟩,⟨Z1585,Z5441,Z1585,Z1585⟩,⟨(R u107 Z2428 107),Z6747,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3550,(R (R Z7530 u18 18) u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z788 78),(R Z4802 u102 102),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1790 u43 43),Z5549,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2657,(R Z6840 u28 28),Z2657,Z2657⟩,⟨Z3757,(R Z7760 u28 28),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7798,(R u1 Z5 1)⟩,⟨(R u78 Z797 78),Z4811,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u107 Z1808 107),(R Z5562 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2662,(R Z6846 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z189,Z3998,Z189,Z189⟩,⟨Z1079,(R Z5090 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5685,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7046,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),Z4382,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,(R (R Z5183 u84 84) u117 117),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5818,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3341,Z7265,Z3341,Z3341⟩⟩,⟨⟨Z589,Z4585,Z589,Z589⟩,⟨Z1592,(R Z5448 u114 114),Z1592,Z1592⟩,⟨(R u107 Z2433 107),(R Z6754 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3569,(R Z7543 u18 18),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z4834 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1846 108),Z5590,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2691 u56 56),Z6867,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4138 u84 84),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u71 Z1158 71),(R (R Z5111 u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z5709 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),(R Z7097 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R Z4447 u114 114),Z440,Z440⟩,⟨Z1426,(R (R Z5247 u86 86) u102 102),Z1426,Z1426⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5842 u114 114),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3388,(R Z7403 u18 18),Z3388,Z3388⟩⟩,⟨⟨Z651,(R Z4658 u117 117),Z651,Z651⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5471,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2469,Z6773,Z2469,Z2469⟩,⟨Z3615,Z7609,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,(R Z4858 u102 102),Z938,Z938⟩,⟨Z1863,Z5616,Z1863,Z1863⟩,⟨(R Z2848 u56 56),Z6892,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4199 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u56 56),(R Z5136 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2078 u102 102),(R Z5736 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u108 Z3117 108),Z7143,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4490 u114 114),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1472 u30 30),(R (R Z5273 u86 86) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,Z6003,Z2310,Z2310⟩,⟨Z3447,Z7472,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),Z4702,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),(R Z5504 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2547 121),(R Z6798 u18 18),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,Z7673,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R (R Z4890 u114 114) u117 117),Z989,Z989⟩,⟨Z1925,(R Z5656 u102 102),Z1925,Z1925⟩,⟨(R u120 Z2914 120),(R Z6952 u18 18),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4322,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R Z5156 u84 84),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z5768 u114 114),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3257,(R Z7206 u18 18),Z3257,Z3257⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4531 u102 102) u114 114),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1564,Z5419,Z1564,Z1564⟩,⟨(R u62 Z2360 62),Z6733,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3519,(R Z7514 u18 18),Z3519,Z3519⟩⟩,⟨⟨Z758,(R Z4763 u84 84),Z758,Z758⟩,⟨Z1732,Z5530,Z1732,Z1732⟩,⟨Z2642,(R Z6819 u28 28),Z2642,Z2642⟩,⟨Z3713,(R Z7743 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,Z7810,(R u1 Z13 1)⟩,⟨Z801,(R Z4815 u102 102),Z801,Z801⟩,⟨Z1821,Z5570,Z1821,Z1821⟩,⟨Z2666,Z6850,Z2666,Z2666⟩⟩,⟨⟨Z194,Z4010,Z194,Z194⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R Z5096 u84 84) u114 114),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5689 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z7072 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4394,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1376,(R (R Z5189 u84 84) u117 117),Z1376,Z1376⟩,⟨(R u107 Z2230 107),(R Z5823 u114 114),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3355,Z7276,Z3355,Z3355⟩⟩,⟨⟨Z593,Z4624,Z593,Z593⟩,⟨Z1598,(R Z5454 u102 102),Z1598,Z1598⟩,⟨(R u107 Z2438 107),Z6758,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3575,(R Z7550 u18 18),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,Z4841,Z859,Z859⟩,⟨Z1850,Z5597,Z1850,Z1850⟩,⟨(R (R Z2716 u84 84) u114 114),Z6876,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4150 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R Z5117 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,(R (R Z5713 u102 102) u117 117),Z2035,Z2035⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7104,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4455 u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5254 u86 86) u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 Z2280 108),(R Z5849 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3422,Z7415,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z689 78),Z4670,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1649,Z5483,Z1649,Z1649⟩,⟨(R (R Z2479 u44 44) u64 64),Z6780,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3620,Z7634,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,(R Z4864 u117 117),Z943,Z943⟩,⟨Z1874,Z5630,Z1874,Z1874⟩,⟨(R u120 Z2857 120),Z6896,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4211 u86 86) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5141 u84 84) u102 102),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5741 u102 102) u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7150,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4499 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5287 u86 86),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2319,Z6713,Z2319,Z2319⟩,⟨Z3472,(R Z7493 u18 18),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z725 7),(R Z4715 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5513,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),(R Z6803 u18 18),(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,⟨Z3675,(R Z7695 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,Z3927,Z141,Z141⟩,⟨(R Z995 u28 28),Z4896,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1933,(R Z5661 u102 102),Z1933,Z1933⟩,⟨(R u120 Z2923 120),(R Z6957 u18 18),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4338,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,(R (R Z5168 u84 84) u117 117),Z1341,Z1341⟩,⟨(R (R Z2162 u44 44) u58 58),Z5773,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7220,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u108 Z576 108),Z4558,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1578,(R Z5425 u114 114),Z1578,Z1578⟩,⟨Z2403,(R Z6738 u28 28),Z2403,Z2403⟩,⟨Z3528,(R (R Z7522 u18 18) u28 28),Z3528,Z3528⟩⟩,⟨⟨Z778,(R Z4770 u86 86),Z778,Z778⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5535 u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2647,Z6824,Z2647,Z2647⟩,⟨Z3737,(R Z7748 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,Z7826,(R u1 Z17 1)⟩,⟨Z811,(R Z4820 u114 114),Z811,Z811⟩,⟨Z1828,(R Z5576 u114 114),Z1828,Z1828⟩,⟨Z2674,Z6857,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4030,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5101 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R (R Z5694 u114 114) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,Z7080,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),Z4402,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R (R Z5218 u86 86) u117 117),Z1384,Z1384⟩,⟨(R u107 Z2241 107),(R Z5828 u117 117),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3373,(R Z7353 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z623 u14 14),Z4632,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1603,(R (R Z5460 u102 102) u117 117),Z1603,Z1603⟩,⟨Z2443,(R Z6765 u18 18),Z2443,Z2443⟩,⟨Z3593,Z7567,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4847,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1854,(R (R Z5602 u102 102) u114 114),Z1854,Z1854⟩,⟨(R Z2740 u54 54),Z6884,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4168 u84 84) u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),(R Z5126 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),(R (R Z5726 u102 102) u114 114),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7121,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4470 u102 102),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1445 u84 84),(R (R Z5261 u86 86) u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 Z2285 108),(R Z5856 u114 114),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3428,(R Z7445 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z4679 u114 114) u117 117),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R Z1657 u128 128),(R Z5488 u114 114),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2489,Z6788,Z2489,Z2489⟩,⟨Z3645,(R Z7646 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R Z4877 u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,(R Z5641 u114 114),Z1894,Z1894⟩,⟨Z2868,(R Z6918 u18 18),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z330 71),(R Z4235 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5146 u84 84) u102 102),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5749 u102 102) u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3211,Z7158,Z3211,Z3211⟩⟩,⟨⟨Z540,Z4511,Z540,Z540⟩,⟨(R Z1499 u125 125),(R Z5296 u86 86),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6719,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3503,(R Z7501 u18 18),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4751 u84 84) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5519,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6809,Z2613,Z2613⟩,⟨Z3690,Z7713,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z161,Z3971,Z161,Z161⟩,⟨Z1038,Z4903,Z1038,Z1038⟩,⟨(R Z1945 u54 54),(R Z5666 u114 114),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u57 Z2940 57),(R Z6993 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4346 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1362 u28 28),(R Z5173 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5778 u114 114),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3319,(R Z7249 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z580,(R Z4565 u114 114),Z580,Z580⟩,⟨Z1582,Z5435,Z1582,Z1582⟩,⟨Z2411,Z6743,Z2411,Z2411⟩,⟨Z3534,(R (R Z7526 u18 18) u28 28),Z3534,Z3534⟩⟩,⟨⟨Z783,(R (R Z4778 u86 86) u114 114),Z783,Z783⟩,⟨(R Z1787 u43 43),Z5544,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2652,Z6832,Z2652,Z2652⟩,⟨Z3753,(R Z7753 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4825,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,(R Z5583 u117 117),Z1837,Z1837⟩,⟨Z2681,Z6862,Z2681,Z2681⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4046,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5107 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z5700,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R Z7089 u18 18),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4415,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R (R Z5229 u86 86) u114 114),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5837,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3382,Z7367,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z631 78),Z4646,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1614,Z5466,Z1614,Z1614⟩,⟨Z2454,(R Z6769 u28 28),Z2454,Z2454⟩,⟨Z3610,(R Z7591 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,(R (R Z4853 u102 102) u114 114),Z922,Z922⟩,⟨(R u108 Z1859 108),(R Z5611 u114 114),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2825,Z6888,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R Z4182 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,(R Z5131 u84 84),Z1184,Z1184⟩,⟨(R u120 Z2064 120),(R Z5731 u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7132 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4482,Z493,Z493⟩,⟨Z1464,(R Z5269 u86 86),Z1464,Z1464⟩,⟨Z2295,(R Z5864 u117 117),Z2295,Z2295⟩,⟨Z3441,Z7461,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),(R Z4691 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R (R Z5495 u114 114) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z6794 u18 18),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,Z7659,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R Z4883 u114 114),Z969,Z969⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5648 u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u120 (R u118 Z2907 118) 120),(R Z6948 u18 18),(R u120 (R u118 Z2907 118) 120),(R u120 (R u118 Z2907 118) 120)⟩⟩,⟨⟨Z334,(R Z4248 u86 86),Z334,Z334⟩,⟨(R u121 Z1277 121),(R (R Z5151 u84 84) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2141,Z5763,Z2141,Z2141⟩,⟨(R Z3234 u64 64),(R Z7192 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z551,(R Z4524 u102 102),Z551,Z551⟩,⟨Z1556,(R (R Z5302 u86 86) u114 114),Z1556,Z1556⟩,⟨(R Z2347 u125 125),Z6724,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3510,(R Z7507 u18 18),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z748 71),(R Z4758 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,Z5525,Z1723,Z1723⟩,⟨Z2629,Z6813,Z2629,Z2629⟩,⟨Z3707,(R Z7735 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z165,(R Z3982 u86 86),Z165,Z165⟩,⟨(R Z1070 u86 86),(R (R (R Z5069 u84 84) u86 86) u117 117),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,Z5671,Z1977,Z1977⟩,⟨(R u57 Z2944 57),Z7038,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4366,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1367,(R (R Z5178 u84 84) u114 114),Z1367,Z1367⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5784 u117 117),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3331,(R Z7255 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u108 Z585 108),Z4570,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1586,(R Z5443 u102 102),Z1586,Z1586⟩,⟨Z2429,Z6748,Z2429,Z2429⟩,⟨Z3563,(R Z7533 u18 18),Z3563,Z3563⟩⟩,⟨⟨Z790,Z4803,Z790,Z790⟩,⟨(R Z1791 u43 43),Z5550,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2658,(R Z6841 u28 28),Z2658,Z2658⟩,⟨Z3758,(R Z7762 u28 28),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,Z7801,(R u1 Z6 1)⟩,⟨(R u78 Z798 78),Z4812,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1814,Z5564,Z1814,Z1814⟩,⟨Z2663,(R Z6847 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R Z190 u84 84),Z4002,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R Z5091 u84 84) u102 102),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5686,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z7051,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,Z4384,Z386,Z386⟩,⟨Z1373,(R Z5185 u84 84),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5819 u117 117),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3351,Z7267,Z3351,Z3351⟩⟩,⟨⟨(R u108 Z590 108),Z4586,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1594,(R Z5450 u117 117),Z1594,Z1594⟩,⟨(R u107 Z2434 107),Z6755,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3570,(R Z7544 u18 18),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z4836,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1847,(R Z5592 u114 114),Z1847,Z1847⟩,⟨(R u120 Z2697 120),Z6868,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4142 u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u71 Z1161 71),(R Z5113 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,(R Z5710 u102 102),Z2024,Z2024⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7098,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z444,(R Z4448 u114 114),Z444,Z444⟩,⟨Z1427,(R Z5248 u86 86),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5843 u117 117),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3390,(R Z7404 u18 18),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z679 78),(R Z4660 u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1637,Z5472,Z1637,Z1637⟩,⟨(R (R Z2475 u44 44) u64 64),Z6774,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3616,Z7613,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,Z4860,Z940,Z940⟩,⟨(R u108 Z1864 108),(R Z5626 u114 114),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2849 u56 56),Z6893,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4206 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R Z5137 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2083,(R Z5737 u102 102),Z2083,Z2083⟩,⟨(R (R Z3119 u122 122) u128 128),Z7145,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4492 u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1484,(R Z5275 u86 86),Z1484,Z1484⟩,⟨Z2313,Z6011,Z2313,Z2313⟩,⟨Z3469,(R Z7490 u18 18),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),Z4704,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z5505 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),(R Z6799 u18 18),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,Z7675,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z991 u18 18) u28 28),(R Z4892 u114 114),(R (R Z991 u18 18) u28 28),(R (R Z991 u18 18) u28 28)⟩,⟨Z1928,(R (R Z5657 u102 102) u114 114),Z1928,Z1928⟩,⟨(R u120 (R u118 Z2916 118) 120),(R Z6953 u18 18),(R u120 (R u118 Z2916 118) 120),(R u120 (R u118 Z2916 118) 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4324,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5165 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5769,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7207 u18 18),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4539 u102 102) u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1566,(R Z5420 u102 102),Z1566,Z1566⟩,⟨(R u62 Z2362 62),(R Z6734 u18 18),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3524,(R Z7516 u18 18),Z3524,Z3524⟩⟩,⟨⟨Z768,(R (R Z4764 u84 84) u117 117),Z768,Z768⟩,⟨Z1735,Z5531,Z1735,Z1735⟩,⟨Z2643,Z6821,Z2643,Z2643⟩,⟨Z3715,(R Z7745 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,Z7815,(R u1 Z14 1)⟩,⟨Z803,Z4816,Z803,Z803⟩,⟨Z1822,(R Z5572 u114 114),Z1822,Z1822⟩,⟨Z2668,Z6853,Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4018,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5097 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z5691,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z7073,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4396,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,(R Z5192 u84 84),Z1378,Z1378⟩,⟨(R u107 Z2232 107),(R (R Z5824 u114 114) u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3357,(R Z7308 u18 18),Z3357,Z3357⟩⟩,⟨⟨Z599,(R Z4626 u114 114),Z599,Z599⟩,⟨Z1600,(R Z5456 u102 102),Z1600,Z1600⟩,⟨(R u107 Z2439 107),Z6759,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3579,(R Z7552 u18 18),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4843 u114 114),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1851,(R Z5598 u102 102),Z1851,Z1851⟩,⟨Z2731,Z6877,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z306 7),(R Z4162 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R (R Z5121 u84 84) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R Z5715 u102 102),Z2041,Z2041⟩,⟨(R u121 Z3057 121),Z7105,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u26 Z460 26),Z4462,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5256 u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 Z2281 108),Z5852,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3424,Z7428,Z3424,Z3424⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4674 u114 114),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5484 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6783 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3632,Z7636,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z956,Z4866,Z956,Z956⟩,⟨Z1879,Z5636,Z1879,Z1879⟩,⟨(R u120 Z2858 120),Z6898,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4215 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R (R Z5142 u84 84) u102 102) u114 114),Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R (R Z5742 u102 102) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7153,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u107 Z529 107),Z4506,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5290 u86 86),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2320,Z6714,Z2320,Z2320⟩,⟨Z3498,(R Z7495 u18 18),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z733 71),(R Z4716 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R Z5515 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2584 u18 18) u58 58),(R Z6804 u18 18),(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3677,Z7705,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z158,(R Z3931 u102 102),Z158,Z158⟩,⟨(R (R Z996 u18 18) u28 28),Z4897,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1935,(R Z5662 u102 102),Z1935,Z1935⟩,⟨(R (R u120 Z2929 120) u128 128),(R Z6958 u18 18),(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4340,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,(R Z5170 u84 84),Z1355,Z1355⟩,⟨(R u108 Z2164 108),(R Z5774 u114 114),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3263 u125 125),Z7225,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z577,Z4560,Z577,Z577⟩,⟨Z1579,Z5429,Z1579,Z1579⟩,⟨Z2404,Z6739,Z2404,Z2404⟩,⟨Z3530,(R (R Z7523 u18 18) u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z779 u14 14),(R Z4772 u86 86),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1762 u114 114),(R (R Z5536 u102 102) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2648,Z6826,Z2648,Z2648⟩,⟨Z3738,(R Z7749 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4821,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R Z5577 u117 117),Z1830,Z1830⟩,⟨Z2675,Z6858,Z2675,Z2675⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4034 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5102 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R Z5696 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),(R Z7082 u18 18),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4404,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R Z5220 u86 86),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5830,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3375,(R Z7355 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z625,(R Z4635 u117 117),Z625,Z625⟩,⟨Z1604,(R Z5462 u102 102),Z1604,Z1604⟩,⟨(R u107 Z2444 107),Z6766,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3594,(R Z7578 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z4848,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u108 Z1855 108),(R Z5606 u102 102),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2741 u54 54),Z6885,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4169 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R Z5127 u84 84) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u56 56),(R Z5727 u102 102),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3071,(R Z7128 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z479 78),(R Z4472 u102 102),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5262 u86 86) u102 102) u114 114),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2287 108),(R (R Z5858 u114 114) u117 117),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3430,(R Z7446 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4686 u114 114),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5490 u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u108 Z2498 108),Z6790,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3647,(R Z7649 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z4879 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,(R Z5642 u114 114),Z1897,Z1897⟩,⟨Z2869,(R Z6936 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4239 u86 86) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R (R Z5147 u84 84) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5752 u102 102),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3231,Z7165,Z3231,Z3231⟩⟩,⟨⟨Z546,(R Z4514 u102 102),Z546,Z546⟩,⟨Z1553,(R (R Z5298 u86 86) u114 114),Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6721 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3505,(R (R Z7502 u18 18) u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z742 71),(R Z4754 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5521 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6810,Z2619,Z2619⟩,⟨Z3691,Z7716,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z162,(R Z3977 u84 84),Z162,Z162⟩,⟨Z1046,(R (R Z5063 u84 84) u86 86),Z1046,Z1046⟩,⟨(R Z1948 u54 54),Z5667,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z2941 57),(R Z6998 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4350,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R (R Z5174 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5779 u117 117),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3322,(R Z7250 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u108 Z581 108),(R Z4566 u114 114),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1583,(R Z5437 u114 114),Z1583,Z1583⟩,⟨(R Z2423 u43 43),Z6745,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3545,(R (R Z7528 u18 18) u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u78 Z785 78),(R Z4782 u86 86),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1788,(R Z5545 u114 114),Z1788,Z1788⟩,⟨Z2655,Z6834,Z2655,Z2655⟩,⟨Z3754,(R Z7754 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3808,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4826,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1839 u44 44),Z5586,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2682,Z6863,Z2682,Z2682⟩⟩,⟨⟨Z247,(R (R Z4123 u84 84) u86 86),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5108 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z5703 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3031 57),(R Z7090 u18 18),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4416,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R (R Z5231 u86 86) u117 117),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5838 u114 114),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3384,Z7370,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z632 78),(R Z4650 u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5467 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2456,Z6770,Z2456,Z2456⟩,⟨Z3611,(R Z7595 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R Z4854 u102 102),Z924,Z924⟩,⟨Z1860,Z5612,Z1860,Z1860⟩,⟨Z2836,Z6889,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),(R Z4184 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,(R (R Z5132 u84 84) u114 114),Z1193,Z1193⟩,⟨(R u120 Z2073 120),(R (R Z5732 u102 102) u114 114),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7134 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z499,Z4484,Z499,Z499⟩,⟨(R Z1469 u30 30),(R Z5270 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2296,Z5868,Z2296,Z2296⟩,⟨Z3443,Z7463,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),(R Z4692 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1669 1),(R Z5497 u114 114),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2512 57),(R Z6795 u18 18),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,Z7660,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z4884,Z976,Z976⟩,⟨(R (R Z1921 u102 102) u117 117),Z5652,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u120 (R u118 Z2908 118) 120),(R (R Z6949 u18 18) u28 28),(R u120 (R u118 Z2908 118) 120),(R u120 (R u118 Z2908 118) 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4316,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z5152 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2143,(R Z5764 u117 117),Z2143,Z2143⟩,⟨(R Z3235 u64 64),(R Z7203 u18 18),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z557,(R Z4526 u102 102),Z557,Z557⟩,⟨Z1557,(R Z5305 u86 86),Z1557,Z1557⟩,⟨(R u62 Z2351 62),Z6726,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3512,(R Z7509 u18 18),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z749 71),(R Z4760 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,(R Z5526 u114 114),Z1724,Z1724⟩,⟨Z2632,Z6815,Z2632,Z2632⟩,⟨Z3708,(R Z7736 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z166,Z3990,Z166,Z166⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z5071 u84 84) u86 86),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u7 Z1981 7),(R Z5681 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z7040,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4372,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1368,(R (R (R Z5179 u84 84) u114 114) u117 117),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5785 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3333,Z7258,Z3333,Z3333⟩⟩,⟨⟨Z586,(R Z4575 u117 117),Z586,Z586⟩,⟨Z1588,Z5444,Z1588,Z1588⟩,⟨Z2430,Z6749,Z2430,Z2430⟩,⟨Z3564,(R Z7537 u18 18),Z3564,Z3564⟩⟩,⟨⟨Z794,Z4805,Z794,Z794⟩,⟨Z1797,Z5559,Z1797,Z1797⟩,⟨Z2659,(R Z6842 u28 28),Z2659,Z2659⟩,⟨Z3759,Z7769,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,Z7802,(R u1 Z7 1)⟩,⟨(R u78 Z799 78),Z4813,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1818,Z5565,Z1818,Z1818⟩,⟨Z2664,Z6848,Z2664,Z2664⟩⟩,⟨⟨(R Z191 u84 84),Z4004,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5092 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5687 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z7069,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4390,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,(R Z5186 u84 84),Z1374,Z1374⟩,⟨(R u107 Z2226 107),Z5821,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3352,Z7270,Z3352,Z3352⟩⟩,⟨⟨(R u108 Z591 108),Z4587,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1595,Z5452,Z1595,Z1595⟩,⟨Z2435,Z6756,Z2435,Z2435⟩,⟨Z3572,(R Z7545 u18 18),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z4838 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1848,(R Z5594 u117 117),Z1848,Z1848⟩,⟨(R u120 Z2698 120),Z6871,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4144 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R Z5114 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R (R Z5711 u102 102) u114 114),Z2030,Z2030⟩,⟨(R u121 Z3048 121),Z7099,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u26 Z450 26),Z4450,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1430,(R Z5250 u86 86),Z1430,Z1430⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5845,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3413,(R Z7405 u18 18),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z680 78),Z4666,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1638,Z5481,Z1638,Z1638⟩,⟨(R (R Z2477 u44 44) u64 64),Z6776,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3618,Z7616,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,(R Z4862 u114 114),Z941,Z941⟩,⟨Z1867,Z5627,Z1867,Z1867⟩,⟨(R Z2850 u56 56),Z6894,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4207 u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1217 120),(R (R Z5138 u84 84) u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2089 57),(R (R Z5738 u102 102) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7147,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u107 Z523 107),Z4494,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1485,(R Z5276 u86 86),Z1485,Z1485⟩,⟨Z2316,Z6031,Z2316,Z2316⟩,⟨Z3470,(R (R Z7491 u18 18) u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z722 7),Z4706,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5508,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z6800 u18 18),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3671,(R Z7689 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z4893 u114 114),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1929,(R Z5658 u102 102),Z1929,Z1929⟩,⟨(R u120 (R u118 Z2917 118) 120),(R Z6954 u18 18),(R u120 (R u118 Z2917 118) 120),(R u120 (R u118 Z2917 118) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4330,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R Z5166 u84 84) u114 114),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5770 u117 117),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7217 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z573,(R Z4546 u102 102),Z573,Z573⟩,⟨Z1569,Z5421,Z1569,Z1569⟩,⟨(R u62 Z2365 62),Z6735,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3525,(R Z7517 u18 18),Z3525,Z3525⟩⟩,⟨⟨Z776,(R Z4766 u84 84),Z776,Z776⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5532 u102 102),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2645,Z6822,Z2645,Z2645⟩,⟨Z3733,(R Z7746 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,Z7818,(R u1 Z15 1)⟩,⟨Z804,Z4818,Z804,Z804⟩,⟨Z1824,(R (R Z5573 u114 114) u117 117),Z1824,Z1824⟩,⟨Z2669,Z6854,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4022,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5098 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z5692,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z7074,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4399 u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1379,(R Z5210 u86 86),Z1379,Z1379⟩,⟨(R u107 Z2233 107),(R Z5826 u114 114),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3359,(R Z7314 u18 18),Z3359,Z3359⟩⟩,⟨⟨(R Z620 u14 14),(R Z4627 u114 114),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1601,(R Z5457 u102 102),Z1601,Z1601⟩,⟨(R u107 Z2440 107),Z6761,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3589,(R Z7558 u18 18),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),Z4844,(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R u108 Z1852 108),(R Z5600 u102 102),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2735,Z6881,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4166 u84 84) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R Z5122 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2045,(R Z5716 u102 102),Z2045,Z2045⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7106,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4464,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1443 u90 90),(R Z5257 u86 86),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 Z2282 108),(R (R Z5853 u114 114) u117 117),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3425,Z7436,Z3425,Z3425⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z4675 u114 114),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5486,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u108 Z2485 108),Z6785,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3642,Z7637,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,Z4867,Z958,Z958⟩,⟨Z1885,(R Z5638 u114 114),Z1885,Z1885⟩,⟨(R u120 Z2859 120),Z6899,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4227 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5143 u84 84) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2119 121),(R Z5745 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3182 62),Z7155,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4508,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5292 u86 86) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2332,Z6715,Z2332,Z2332⟩,⟨Z3500,(R Z7496 u18 18),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z736 71),Z4730,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5516,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z6806,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3679,Z7707,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z159,Z3947,Z159,Z159⟩,⟨Z1023,(R Z4899 u117 117),Z1023,Z1023⟩,⟨Z1937,Z5664,Z1937,Z1937⟩,⟨(R u57 Z2938 57),Z6971,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4342,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R Z5171 u84 84),Z1358,Z1358⟩,⟨(R u108 Z2166 108),(R (R Z5775 u114 114) u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3317,Z7241,Z3317,Z3317⟩⟩,⟨⟨Z578,Z4563,Z578,Z578⟩,⟨Z1580,Z5431,Z1580,Z1580⟩,⟨Z2405,Z6740,Z2405,Z2405⟩,⟨Z3531,(R (R Z7524 u18 18) u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z780 u14 14),(R Z4776 u86 86),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5540 u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2649,(R Z6829 u28 28),Z2649,Z2649⟩,⟨Z3739,(R Z7751 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z830 1),(R Z4822 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1831,Z5579,Z1831,Z1831⟩,⟨Z2676,Z6860,Z2676,Z2676⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4041,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5103 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R Z5697 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R Z7084 u18 18),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4408 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R Z5223 u86 86),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5833 u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3378,(R Z7357 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z628 78),Z4642,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1605,(R Z5463 u102 102),Z1605,Z1605⟩,⟨(R u107 Z2446 107),Z6767,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3606,(R Z7588 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R Z4849 u102 102),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1856,Z5609,Z1856,Z1856⟩,⟨(R Z2744 u54 54),Z6886,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4170 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1177,(R Z5128 u84 84),Z1177,Z1177⟩,⟨(R Z2055 u56 56),(R (R Z5728 u102 102) u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7129 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z484 78),Z4474,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1447,(R (R (R Z5264 u86 86) u102 102) u117 117),Z1447,Z1447⟩,⟨(R u108 Z2288 108),(R (R Z5859 u114 114) u117 117),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3433,(R Z7450 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z705,(R Z4687 u114 114),Z705,Z705⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨(R (R Z2504 u110 110) u128 128),Z6791,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3649,Z7654,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),Z4881,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1908,(R Z5643 u117 117),Z1908,Z1908⟩,⟨(R Z2877 u117 117),(R Z6946 u18 18),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4246 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),(R Z5149 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z5761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3232 u64 64),Z7179,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z547,(R Z4516 u102 102),Z547,Z547⟩,⟨Z1554,(R (R (R Z5299 u86 86) u114 114) u117 117),Z1554,Z1554⟩,⟨(R (R Z2345 u110 110) u125 125),Z6722,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3506,(R Z7504 u18 18),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z745 71),(R Z4756 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z5522,Z1712,Z1712⟩,⟨Z2620,Z6811,Z2620,Z2620⟩,⟨Z3694,(R Z7733 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z163,(R Z3978 u84 84),Z163,Z163⟩,⟨Z1048,(R (R (R Z5067 u84 84) u86 86) u114 114),Z1048,Z1048⟩,⟨(R Z1949 u54 54),(R Z5668 u117 117),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z2942 57),Z7009,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4362,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),(R Z5176 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5781,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3326,(R Z7251 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u108 Z582 108),(R Z4567 u114 114),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1584,(R Z5439 u117 117),Z1584,Z1584⟩,⟨(R Z2427 u43 43),Z6746,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3547,(R (R Z7529 u18 18) u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u78 Z787 78),Z4801,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1789 u43 43),Z5546,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2656,(R Z6839 u28 28),Z2656,Z2656⟩,⟨Z3756,(R Z7756 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z4830,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1844 u44 44),(R Z5587 u102 102),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2686,Z6864,Z2686,Z2686⟩⟩,⟨⟨(R Z268 u14 14),(R Z4130 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1148 7),(R (R Z5109 u84 84) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R Z5704 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),(R Z7093 u18 18),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4418,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R Z5233 u86 86),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z5839 u114 114) u117 117),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3385,(R Z7399 u18 18),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z635 78),(R Z4651 u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5468,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2458,Z6771,Z2458,Z2458⟩,⟨Z3613,Z7605,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R (R Z4855 u102 102) u117 117),Z926,Z926⟩,⟨(R u108 Z1861 108),(R Z5613 u117 117),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2839,Z6890,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z319 71),(R Z4186 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1194,(R Z5133 u84 84),Z1194,Z1194⟩,⟨(R u120 Z2075 120),(R Z5733 u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u108 Z3105 108),(R Z7136 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z514,Z4486,Z514,Z514⟩,⟨(R Z1470 u30 30),(R (R Z5271 u86 86) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2299,(R Z5871 u117 117),Z2299,Z2299⟩,⟨Z3445,Z7465,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),(R Z4695 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z5498 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R (R Z6796 u18 18) u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z7668,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z4887,Z977,Z977⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5653 u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u120 Z2910 120),(R Z6950 u18 18),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4318,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R (R Z5153 u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,Z5766,Z2145,Z2145⟩,⟨Z3255,(R Z7204 u18 18),Z3255,Z3255⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4528 u102 102),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1560,(R (R Z5308 u86 86) u117 117),Z1560,Z1560⟩,⟨(R u62 Z2354 62),Z6729,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3515,(R Z7510 u18 18),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z751 71),(R Z4761 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,Z5527,Z1726,Z1726⟩,⟨Z2635,Z6816,Z2635,Z2635⟩,⟨Z3710,(R Z7739 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z180,Z3994,Z180,Z180⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z5088 u84 84),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R u7 Z1984 7),Z5682,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z7043 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4374,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R (R Z5181 u84 84) u114 114),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5788,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3337,Z7262,Z3337,Z3337⟩⟩,⟨⟨(R u108 Z587 108),Z4582,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1589,Z5446,Z1589,Z1589⟩,⟨Z2431,Z6751,Z2431,Z2431⟩,⟨Z3566,(R Z7539 u18 18),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z795 78),(R Z4807 u114 114),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u107 Z1799 107),(R Z5560 u114 114),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2660,(R Z6843 u28 28),Z2660,Z2660⟩,⟨Z3760,Z7777,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34512 ok34512)
