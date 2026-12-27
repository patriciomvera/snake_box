import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s21432 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412526031313100505116) (lf 90117) (lf 90117)) (node (lf 12282290339) (lf 693629112627183624) (lf 12282290339) (lf 12282290339)) (lf 48934106488855) (lf 3326247)) (node (node (lf 42333143932933) (lf 8412535051706494795828) (lf 42333143932933) (lf 42333143932933)) (node (lf 1369121227842879504) (lf 6272568601973985820684) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15369789635) (lf 3490139)) (node (node (lf 7822230220957683957892) (lf 981886979388538938) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224218816401005428890) (lf 7010456383720266088468) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15906676909) (lf 1026915282369413164)) (node (node (lf 18143888187405) (lf 9150639019429028773972) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259987013) (lf 7305676349792728727578) (lf 57729259987013) (lf 57729259987013)) (lf 2040052) (lf 1117019159478976523))) (node (node (node (lf 1335435) (lf 9150539909450900865052) (lf 1335435) (lf 1335435)) (node (lf 58826892337187) (lf 8781388844198808289288) (lf 58826892337187) (lf 58826892337187)) (lf 9076798001593970114710) (lf 3506485)) (node (node (lf 647199) (lf 954862085505450036) (lf 647199) (lf 647199)) (node (lf 1482805) (lf 6051252709085342334988) (lf 1482805) (lf 1482805)) (lf 1099008066820260036) (lf 3457387)) (node (node (lf 963870386017198214) (lf 9150639005135377612858) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11732412989545260630046) (lf 765693303735009300) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1666396739890462770) (lf 1116991671687872523)) (node (node (lf 2080595991) (lf 1117012562812010586) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 747685506053357600) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826438225983) (lf 9150287705672744402968))) (node (node (node (lf 10000375941) (lf 9150395803058917769260) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 909801896485978120) (lf 24741897609229) (lf 24741897609229)) (lf 1558297154224275530) (lf 3162439)) (node (node (lf 5570256915) (lf 837769591349788726) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 765688908372852748) (lf 34638307581975) (lf 34638307581975)) (lf 135805726941351) (lf 3473785)) (node (node (lf 48929945329673) (lf 1117019159478976584) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161584323) (lf 6272586621870053474326) (lf 14161584323) (lf 14161584323)) (lf 2040053) (lf 102263910547514)) (node (node (lf 1319065) (lf 138002265882680) (lf 1319065) (lf 1319065)) (node (lf 7449731143) (lf 90166933258276) (lf 7449731143) (lf 7449731143)) (lf 3162383) (lf 7896026202248525037592))) (node (node (node (lf 79791760533807327459983364) (lf 9150539918246993887276) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 5903624713299868942348) (lf 4228259887) (lf 4228259887)) (lf 1810589) (lf 3391829)) (node (node (lf 83418980732527781374738436) (lf 8486457137089800208438) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279136281) (lf 8191237151226128269324) (lf 66524279136281) (lf 66524279136281)) (lf 1630363545429098570) (lf 1116976279800709144)) (node (node (lf 50031738724379) (lf 1117019159478976588) (lf 50031738724379) (lf 50031738724379)) (node (lf 116561454579844) (lf 82469278122006) (lf 116561454579844) (lf 116561454579844)) (lf 16712130775) (lf 116557561708628)) (node (node (lf 12148056227) (lf 7305577260705321746440) (lf 12148056227) (lf 12148056227)) (node (lf 14698569875) (lf 1071961172301299768) (lf 14698569875) (lf 14698569875)) (lf 3375389) (lf 8486466127796380549144)))) (node (node (node (node (lf 155659) (lf 819740898920677404) (lf 155659) (lf 155659)) (node (lf 15503646887) (lf 7453178234893030866952) (lf 15503646887) (lf 15503646887)) (lf 103367511405016791359471638) (lf 3457325)) (node (node (lf 95118293049477) (lf 8486340042399976734772) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959857203) (lf 675616915825278988) (lf 3959857203) (lf 3959857203)) (lf 15504007331) (lf 3375461)) (node (node (lf 47832447000599) (lf 1116994970222952506) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107373) (lf 6051252713483388846100) (lf 12685107373) (lf 12685107373)) (lf 16040943847) (lf 1116987273641295883)) (node (node (lf 1279039888305586188) (lf 9150611998930776129622) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57729259986953) (lf 84668301312026) (lf 57729259986953) (lf 57729259986953)) (lf 2056429) (lf 1117021358502264843))) (node (node (node (lf 1597603) (lf 963856090620674076) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 7305658325498614562824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 66526426882121) (lf 3227961)) (node (node (lf 1433735) (lf 9150566944242804670516) (lf 1433735) (lf 1433735)) (node (lf 1387137825643986964) (lf 7231844329804901122060) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1099008066820014244) (lf 3309935)) (node (node (lf 13745439023113) (lf 8456339528) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015844192430) (lf 81370840170516) (lf 105015844192430) (lf 105015844192430)) (lf 2007219) (lf 963870385144250422)) (node (node (lf 6375596055) (lf 1117018060370149476) (lf 6375596055) (lf 6375596055)) (node (lf 128656485138570) (lf 7305793446681575456800) (lf 128656485138570) (lf 128656485138570)) (lf 3187075) (lf 7822194189957278826520))) (node (node (node (lf 13221666949) (lf 8486322023603420708908) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510409228) (lf 7453340364479616499720) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 122610379350171) (lf 3342663)) (node (node (lf 14161191059) (lf 100060658991158) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 882782497342357516) (lf 105015642841255) (lf 105015642841255)) (lf 1071983720075411622) (lf 3416479)) (node (node (lf 48932092846089) (lf 136347898544200) (lf 48932092846089) (lf 48932092846089)) (node (lf 15235342531) (lf 8191048005539336503318) (lf 15235342531) (lf 15235342531)) (lf 2023543) (lf 126452897726536)) (node (node (lf 2886000675) (lf 5460866824533992112136) (lf 2886000675) (lf 2886000675)) (node (lf 6107603027) (lf 8781505954281794551846) (lf 6107603027) (lf 6107603027)) (lf 3326223) (lf 9150422813661565763608))) (node (node (node (lf 83572078723204) (lf 9150566939844758159404) (lf 83572078723204) (lf 83572078723204)) (node (lf 4228243495) (lf 666609713886167052) (lf 4228243495) (lf 4228243495)) (lf 69825364451415) (lf 3539285)) (node (node (lf 117108525670547) (lf 9150548930943806783542) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 8191264172823892541452) (lf 34638576050203) (lf 34638576050203)) (lf 131407411962059) (lf 819740903416971292)) (node (node (lf 120407060603027) (lf 136347898544204) (lf 120407060603027) (lf 120407060603027)) (node (lf 125358554259588) (lf 6272613645666841002010) (lf 125358554259588) (lf 125358554259588)) (lf 16577650871) (lf 117657073336406)) (node (node (lf 11611185285) (lf 5682272789415183171592) (lf 11611185285) (lf 11611185285)) (node (lf 1531270608053633044) (lf 6980042808) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3490077) (lf 981868290106933272)))) (node (node (node (node (lf 548899) (lf 819740902544556060) (lf 548899) (lf 548899)) (node (lf 1360036) (lf 7305631303900850290696) (lf 1360036) (lf 1360036)) (lf 135804653068487) (lf 3211569)) (node (node (lf 94568470126730) (lf 1035926877187407924) (lf 94568470126730) (lf 94568470126730)) (node (lf 12148170915) (lf 693631312187310092) (lf 12148170915) (lf 12148170915)) (lf 1876069) (lf 3506533)) (node (node (lf 84023517546408279848181766) (lf 9150548933142830039098) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548445) (lf 7231844334202947633172) (lf 1548445) (lf 1548445)) (lf 1958125) (lf 837768496066019380)) (node (node (lf 8117414157133615939732) (lf 9150639020528540401750) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333745161) (lf 909811792090693658) (lf 57730333745161) (lf 57730333745161)) (lf 2007229) (lf 6346382606463792283672))) (node (node (node (lf 4630585349) (lf 1026906485403975708) (lf 4630585349) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 765686706665242632) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 48933972287513) (lf 3440955)) (node (node (lf 3288473613) (lf 1026919679543509044) (lf 3288473613) (lf 3288473613)) (node (lf 1098981675319574692) (lf 7453223273088327909388) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 57731273252903) (lf 3391859)) (node (node (lf 48930482233367) (lf 1053959967663112264) (lf 48930482233367) (lf 48930482233367)) (node (lf 12752224416) (lf 81370840236052) (lf 12752224416) (lf 12752224416)) (lf 2023603) (lf 1116992772475125814)) (node (node (lf 10625473221738958618640) (lf 1117021358905032810) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 182524098199620) (lf 1071944679627227168) (lf 182524098199620) (lf 182524098199620)) (lf 3318163) (lf 810731500642664472))) (node (node (node (lf 319495) (lf 837764097147093036) (lf 319495) (lf 319495)) (node (lf 1062952877763674276) (lf 882780299661443080) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 9224371956933029675162) (lf 3244363)) (node (node (lf 12013756563) (lf 100064014434358) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 882782497342423052) (lf 135802505322647) (lf 135802505322647)) (lf 66527500755045) (lf 702645113813434392)) (node (node (lf 88520954929289) (lf 1035945568885194828) (lf 88520954929289) (lf 88520954929289)) (node (lf 46734412161093) (lf 738672805482364950) (lf 46734412161093) (lf 46734412161093)) (lf 8121147447) (lf 8456306695)) (node (node (lf 15235063971) (lf 7305541231908302716936) (lf 15235063971) (lf 15235063971)) (node (lf 14430150867) (lf 93465468076074) (lf 14430150867) (lf 14430150867)) (lf 3227927) (lf 1116976278525247512))) (node (node (node (lf 352267) (lf 1026915281496997932) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 7305577262904345001996) (lf 12819226795) (lf 12819226795)) (lf 1810593) (lf 3490135)) (node (node (lf 117110136316053) (lf 8486529194683838267446) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414162721943142426) (lf 5682272796012252938260) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9224444023324234301610) (lf 1116978477548142603)) (node (node (lf 981870491076804746) (lf 9150566961834990714964) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 98531217785703672605851654) (lf 7305649328194964455450) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66528440295481) (lf 119855828156506)) (node (node (lf 15369281669) (lf 675614714654539784) (lf 15369281669) (lf 15369281669)) (node (lf 1098999269653364932) (lf 8781560015069509140550) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244321) (lf 1035911485635477528)))) (node (node (node (node (lf 1335429) (lf 1116978477548503068) (lf 1335429) (lf 1335429)) (node (lf 1343624) (lf 7305649318299359805448) (lf 1343624) (lf 1343624)) (lf 1108007568553951430) (lf 3375413)) (node (node (lf 647185) (lf 1116991671688069172) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 7453178237092054122508) (lf 12282388627) (lf 12282388627)) (lf 13134550210374361710628) (lf 3309929)) (node (node (lf 118209782145171) (lf 9150611983537613340730) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 6272631656766815633428) (lf 1564735) (lf 1564735)) (lf 974899) (lf 981883680853491723)) (node (node (lf 2214846491) (lf 9150621008329054142554) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 1071941381091950618) (lf 1663051) (lf 1663051)) (lf 1126034063100707004) (lf 7895909108658213191704))) (node (node (node (lf 9463472261) (lf 1116978477951549468) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 765686709349597192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 12691900403601495457816) (lf 3244351)) (node (node (lf 1204243) (lf 9150639001836842729524) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 747674510937079820) (lf 1499191) (lf 1499191)) (lf 131407143526599) (lf 3252619)) (node (node (lf 18143619751945) (lf 119855223881800) (lf 18143619751945) (lf 18143619751945)) (node (lf 5570601027) (lf 891794095985967124) (lf 5570601027) (lf 5570601027)) (lf 1859795) (lf 1053944576715079738)) (node (node (lf 1297054836503805968) (lf 1130514566540247052) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5302214727) (lf 8781415881189735350308) (lf 5302214727) (lf 5302214727)) (lf 3260681) (lf 810731504266543128))) (node (node (node (lf 1368199) (lf 94566456295468) (lf 1368199) (lf 1368199)) (node (lf 1062952877763625100) (lf 8191264170624869285896) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1810651) (lf 3457357)) (node (node (lf 29139004497941) (lf 1116992771199696950) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986125593821334) (lf 7231979437793722482700) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1621353597059760200) (lf 954846693215076376)) (node (node (lf 84122707067016) (lf 1117012562409111628) (lf 84122707067016) (lf 84122707067016)) (node (lf 55530505150469) (lf 82467130572822) (lf 55530505150469) (lf 55530505150469)) (lf 7986798679) (lf 136348770959436)) (node (node (lf 12013887651) (lf 5534689829625983565832) (lf 12013887651) (lf 12013887651)) (node (lf 14698602707) (lf 93465468141610) (lf 14698602707) (lf 14698602707)) (lf 3408153) (lf 8412670144302153367576))) (node (node (node (lf 1400971) (lf 1053936879261270060) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 666609717644263436) (lf 16040583343) (lf 16040583343)) (lf 7181475939) (lf 3359067)) (node (node (lf 6641530511650192507012) (lf 1035927978309894198) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015911211163) (lf 675621313871790100) (lf 105015911211163) (lf 105015911211163)) (lf 15906726117) (lf 810742500255236140)) (node (node (lf 1286173) (lf 1026937271729553492) (lf 1286173) (lf 1286173)) (node (lf 117661100425350) (lf 8191102050933888303130) (lf 117661100425350) (lf 117661100425350)) (lf 66527500640313) (lf 1117018061242564708)) (node (node (lf 10846928735012479320070) (lf 8191029983444245594120) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1098999269653250196) (lf 3211559) (lf 7822194192156302082076))))) (node (node (node (node (node (lf 155653) (lf 8486313007608072929308) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 693629113164054536) (lf 15503515811) (lf 15503515811)) (lf 52232641372183) (lf 3195179)) (node (node (lf 42334217805837) (lf 9150404814656219037748) (lf 42334217805837) (lf 42334217805837)) (node (lf 167129056133136) (lf 675616913140924428) (lf 167129056133136) (lf 167129056133136)) (lf 15369789603) (lf 3539291)) (node (node (lf 7822230220957885309060) (lf 1116994970222919738) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227823600260169882) (lf 7231817312605183361044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1957999) (lf 1035922481624170540)) (node (node (lf 1279039888305635348) (lf 1053958869493825620) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 40136939708425) (lf 7453250302382673575962) (lf 40136939708425) (lf 40136939708425)) (lf 2056427) (lf 1117019160754192486))) (node (node (node (lf 1597579) (lf 954848891365916700) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 6272640657369000624136) (lf 58827831877675) (lf 58827831877675)) (lf 48934106603593) (lf 3522869)) (node (node (lf 647215) (lf 8043744285419708792884) (lf 647215) (lf 647215)) (node (lf 31339638464533) (lf 6272613637970259607564) (lf 31339638464533) (lf 31339638464533)) (lf 1099008066820260004) (lf 3506539)) (node (node (lf 963870385950048390) (lf 1116994970625966138) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819325111) (lf 765693304271880212) (lf 12819325111) (lf 12819325111)) (lf 2023669) (lf 1116991672963498036)) (node (node (lf 4228112411) (lf 9150621013826612281444) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385788735498) (lf 7453250305681208459296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 14093884494345342271550) (lf 702645113209454616))) (node (node (node (lf 11074117765) (lf 810742499382820908) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 891787497708126216) (lf 26941055082509) (lf 26941055082509)) (lf 1558297154224275482) (lf 3211591)) (node (node (lf 10134659219) (lf 8486340043499488362550) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 8191120057635816423436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 131407143297191) (lf 3539321)) (node (node (lf 31338296188937) (lf 126452293746760) (lf 31338296188937) (lf 31338296188937)) (node (lf 15235326147) (lf 693636809208578070) (lf 15235326147) (lf 15235326147)) (lf 2007269) (lf 9328754760)) (node (node (lf 1335331) (lf 16442523704) (lf 1335331) (lf 1335331)) (node (lf 7449862223) (lf 882795692824231972) (lf 7449862223) (lf 7449862223)) (lf 3211535) (lf 8412535036313332006936))) (node (node (node (lf 9740205138888510980100) (lf 954857687458938924) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 6051198665889813790732) (lf 7449485359) (lf 7449485359)) (lf 14832803997) (lf 3424597)) (node (node (lf 99516071190675) (lf 8634031089679745056822) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279119897) (lf 882782499758440460) (lf 66524279119897) (lf 66524279119897)) (lf 1630363545429098538) (lf 83571339624459)) (node (node (lf 85231410240267290920763402) (lf 126452293746764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125357547602052) (lf 8781505945485701529622) (lf 125357547602052) (lf 125357547602052)) (lf 16712130743) (lf 1053959969877868630)) (node (node (lf 15369281699) (lf 7453151213295266594824) (lf 15369281699) (lf 15369281699)) (node (lf 1744981) (lf 108857557303352) (lf 1744981) (lf 1744981)) (lf 3391773) (lf 9150548914451132366872)))) (node (node (node (node (lf 286731) (lf 819740899189112860) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 693629115311538184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 122609976631495) (lf 3506477)) (node (node (lf 774704907278172292) (lf 9150422829054728552500) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3959873587) (lf 6051225687487578062860) (lf 3959873587) (lf 3959873587)) (lf 15772442819) (lf 3391845)) (node (node (lf 84022336846697872777953286) (lf 8486457139288823463994) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107357) (lf 6272613642368306118676) (lf 12685107357) (lf 12685107357)) (lf 16040943791) (lf 1116987274916986924)) (node (node (lf 88521223397525) (lf 1026938371241181270) (lf 88521223397525) (lf 88521223397525)) (node (lf 57730333745221) (lf 855768595756941338) (lf 57730333745221) (lf 57730333745221)) (lf 2056413) (lf 1117021359777448042))) (node (node (node (lf 7158066364012550996100) (lf 9150566931048665137180) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 7453232278088559411208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 48934106505241) (lf 3277113)) (node (node (lf 11678072966) (lf 981883683269722164) (lf 11678072966) (lf 11678072966)) (node (lf 1387139475112755220) (lf 738667308461096972) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1892455) (lf 3342703)) (node (node (lf 31337759301653) (lf 1053958868151468104) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819341473) (lf 891794094777892884) (lf 12819341473) (lf 12819341473)) (lf 2056439) (lf 981884783653765174)) (node (node (lf 6375858207) (lf 9150639029324633423974) (lf 6375858207) (lf 6375858207)) (node (lf 128657491845258) (lf 891800693055733792) (lf 128657491845258) (lf 128657491845258)) (lf 3195139) (lf 7895981166252251250712))) (node (node (node (lf 13221798021) (lf 9150404810258172526636) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 8781505937789120135176) (lf 103915460059301) (lf 103915460059301)) (lf 122610245066907) (lf 3408201)) (node (node (lf 10403111059) (lf 981884780365283382) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 909804095509233676) (lf 105015642841239) (lf 105015642841239)) (lf 1108012517094375590) (lf 3359103)) (node (node (lf 84628054252200188107210772) (lf 1035944469373550668) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 14161633475) (lf 693636812966674454) (lf 14161633475) (lf 14161633475)) (lf 8523817079) (lf 128652189450312)) (node (node (lf 11208532131) (lf 5534653800828964536328) (lf 11208532131) (lf 11208532131)) (node (lf 6107619411) (lf 7453376409769309945894) (lf 6107619411) (lf 6107619411)) (lf 3195157) (lf 837753102030815256))) (node (node (node (lf 1138699) (lf 981879285223211052) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 666609714423037964) (lf 7449468967) (lf 7449468967)) (lf 14967070935) (lf 3359063)) (node (node (lf 117110136283283) (lf 963870384271835190) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629418) (lf 909804097522712588) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 131407411765419) (lf 85771235688476)) (node (node (lf 120409073885339) (lf 8634040113371674230868) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 720660606532976666) (lf 1630279) (lf 1630279)) (lf 1117028512710705334) (lf 1053962168901124186)) (node (node (lf 15369347237) (lf 5903633718300100444168) (lf 15369347237) (lf 15369347237)) (node (lf 1531272257522401300) (lf 891820484265033796) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3522845) (lf 9150611964845915668504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486340029205837201436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11141415048) (lf 720650713075810312) (lf 11141415048) (lf 11141415048)) (lf 122609976533143) (lf 3244337)) (node (node (lf 139275) (lf 1116991671688036404) (lf 139275) (lf 139275)) (node (lf 12148170899) (lf 7010456379322219577356) (lf 12148170899) (lf 12148170899)) (lf 57731139018789) (lf 3539301)) (node (node (lf 84023517546408279781031942) (lf 9150566947541339553850) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 7453205263087864905748) (lf 12685058221) (lf 12685058221)) (lf 1949932) (lf 98961147199499)) (node (node (lf 8117414157133615939724) (lf 1117010363788755030) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12101532535098123534404) (lf 84668301377562) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 1941725) (lf 6641530511643681980440))) (node (node (node (lf 1409392645) (lf 9150620974244193681436) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 7010528434717234380808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 66526426865689) (lf 3473723)) (node (node (lf 2214731785) (lf 8634112153373526245428) (lf 2214731785) (lf 2214731785)) (node (lf 1098981675319574676) (lf 738667310608580620) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 61029808136231) (lf 3424627)) (node (node (lf 31337759301641) (lf 1117010363385823304) (lf 31337759301641) (lf 31337759301641)) (node (lf 1556640) (lf 882786896731209748) (lf 1556640) (lf 1556640)) (lf 2056419) (lf 100064887291958)) (node (node (lf 10625473221738958618640) (lf 1103463281961631756) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 182524098199564) (lf 765702100364902436) (lf 182524098199564) (lf 182524098199564)) (lf 3178761) (lf 7896017195049270280216))) (node (node (node (lf 581639) (lf 954857684640268332) (lf 581639) (lf 581639)) (node (lf 1062944631225090188) (lf 7453376393276635529224) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9224371956933029609626) (lf 3342667)) (node (node (lf 14161240211) (lf 954863182198439990) (lf 14161240211) (lf 14161240211)) (node (lf 855784546461073558) (lf 891789696731381772) (lf 855784546461073558) (lf 855784546461073558)) (lf 57731273498697) (lf 702645114081869848)) (node (node (lf 88520954912905) (lf 1117010363385823308) (lf 88520954912905) (lf 88520954912905)) (node (lf 55530505183301) (lf 765694403783507990) (lf 55530505183301) (lf 55530505183301)) (lf 8523800679) (lf 125351037075467)) (node (node (lf 11476983971) (lf 7453115184498247565320) (lf 11476983971) (lf 11476983971)) (node (lf 14698586323) (lf 855777391849963562) (lf 14698586323) (lf 14698586323)) (lf 3277079) (lf 83571340017688))) (node (node (node (lf 614411) (lf 9150620983040286703660) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 7453151215494289850380) (lf 16040452267) (lf 16040452267)) (lf 14899970208) (lf 3227993)) (node (node (lf 99516339626117) (lf 9150611981338590085174) (lf 99516339626117) (lf 99516339626117)) (node (lf 105016045559979) (lf 5903633724897170210836) (lf 105016045559979) (lf 105016045559979)) (lf 9224435015574619766954) (lf 1116978478823964700)) (node (node (lf 981886983818403978) (lf 981901275455766612) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 98531217821732469624815622) (lf 738675007189975066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8121032793) (lf 119856096591962)) (node (node (lf 125906229436549) (lf 7231799291609604079624) (lf 125906229436549) (lf 125906229436549)) (node (lf 1098999269653364884) (lf 108858631192646) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3277089) (lf 9150638986443679940632)))) (node (node (node (node (lf 1597573) (lf 85770363273244) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 7453223270889304653832) (lf 1400875) (lf 1400875)) (lf 999917328870719638) (lf 3391797)) (node (node (lf 253963) (lf 98964502839348) (lf 253963) (lf 253963)) (node (lf 12550824099) (lf 8191048000041778364428) (lf 12550824099) (lf 12550824099)) (lf 1603336999258325028) (lf 3359083)) (node (node (lf 819738705199775878) (lf 1026922978078392378) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638576148527) (lf 738671705970737172) (lf 34638576148527) (lf 34638576148527)) (lf 811091) (lf 1026919677798285323)) (node (node (lf 2214846487) (lf 1035947769519194202) (lf 2214846487) (lf 2214846487)) (node (lf 50033081294923) (lf 855768597501820954) (lf 50033081294923) (lf 50033081294923)) (lf 8523735135) (lf 8043483061248158040088))) (node (node (node (lf 10000343173) (lf 810742495758942252) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 8191120055436793167880) (lf 1417261) (lf 1417261)) (lf 12691900403601361141784) (lf 3277119)) (node (node (lf 1543675923) (lf 1053941277307781172) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 765688906225369100) (lf 34638441930791) (lf 34638441930791)) (lf 131407143526567) (lf 3375481)) (node (node (lf 31338296188949) (lf 1117018059967332424) (lf 31338296188949) (lf 31338296188949)) (node (lf 5033746499) (lf 891794097059708948) (lf 5033746499) (lf 5033746499)) (lf 1859763) (lf 1116994970222805003)) (node (node (lf 10805813401) (lf 1103475377126588436) (lf 10805813401) (lf 10805813401)) (node (lf 6375989323) (lf 90163711967268) (lf 6375989323) (lf 6375989323)) (lf 3293449) (lf 819738699897421848))) (node (node (node (lf 1630343) (lf 1116987273641558060) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 74773770731528) (lf 1433647) (lf 1433647)) (lf 14832853205) (lf 3490125)) (node (node (lf 46731190542357) (lf 100064014467126) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220062870) (lf 8191210129628363997196) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1621361843598311496) (lf 963853892469833752)) (node (node (lf 87971199107208) (lf 1035953265466703948) (lf 87971199107208) (lf 87971199107208)) (node (lf 125908377182403) (lf 891795194289455126) (lf 125908377182403) (lf 125908377182403)) (lf 7986798647) (lf 9329164364)) (node (node (lf 15235113123) (lf 5682263782215928414216) (lf 15235113123) (lf 15235113123)) (node (lf 14430134467) (lf 108856349229104) (lf 14430134467) (lf 14430134467)) (lf 3195163) (lf 9150539907251877609496))) (node (node (node (lf 1663115) (lf 1116987274044571692) (lf 1663115) (lf 1663115)) (node (lf 1369121227842879504) (lf 8781316788803793485836) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 7181492323) (lf 3391835)) (node (node (lf 7822122132367603810436) (lf 9150639002936354357302) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224227824150620029098) (lf 5903651739295679725588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15906726061) (lf 819749699509993516)) (node (node (lf 18143888236565) (lf 8634112170965712289876) (lf 18143888236565) (lf 18143888236565)) (node (lf 126457193447558) (lf 8781397861293667696666) (lf 126457193447558) (lf 126457193447558)) (lf 13872496543862660726840) (lf 125352782102539)) (node (node (lf 10847144907794593103878) (lf 6051225685288554807304) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1761367) (lf 3227943) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 286725) (lf 9150395794262824747036) (lf 286725) (lf 286725)) (node (lf 12282355879) (lf 7010456377123196321800) (lf 12282355879) (lf 12282355879)) (lf 103367511432038939215151174) (lf 3375405)) (node (node (lf 80999653353768227677749252) (lf 819754096684089396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 675616913677795340) (lf 1466419) (lf 1466419)) (lf 15772475619) (lf 3318163)) (node (node (lf 1237015) (lf 102263037689914) (lf 1237015) (lf 1237015)) (node (lf 1548475) (lf 7305604288900155785236) (lf 1548475) (lf 1548475)) (lf 69826438324327) (lf 1053936877918584843)) (node (node (lf 1279039888305635340) (lf 1117009264277127252) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57730333745223) (lf 765696604954247194) (lf 57730333745223) (lf 57730333745223)) (lf 2056411) (lf 126452293746699))) (node (node (node (lf 1335443) (lf 8043744272225569259548) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 747672308155727880) (lf 58827831894059) (lf 58827831894059)) (lf 66526426882133) (lf 3359031)) (node (node (lf 81605370723245044590002182) (lf 9150548929844295155764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387139475112869924) (lf 720652909951582220) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1099004218327990436) (lf 3539307)) (node (node (lf 1253401) (lf 126450682921032) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 7305676346494193844244) (lf 12819325103) (lf 12819325103)) (lf 2007267) (lf 98964502642699)) (node (node (lf 6375596059) (lf 1035953267077333092) (lf 6375596059) (lf 6375596059)) (node (lf 129207314768067) (lf 87966836260896) (lf 129207314768067) (lf 129207314768067)) (lf 1040505) (lf 6641602569237720039448))) (node (node (node (lf 13221601413) (lf 819749695013699628) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458404) (lf 74772696727560) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1558297154224209946) (lf 3227975)) (node (node (lf 10403094675) (lf 9150422830154240180278) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 765688909446594572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1108016365720846534) (lf 3187075)) (node (node (lf 48930482233353) (lf 1117021358502264904) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624729795) (lf 693636809745448982) (lf 13624729795) (lf 13624729795)) (lf 2007253) (lf 117657073008712)) (node (node (lf 2617548835) (lf 138002266128458) (lf 2617548835) (lf 2617548835)) (node (lf 1728595) (lf 891802893152731172) (lf 1728595) (lf 1728595)) (lf 3244303) (lf 9150404799263056248856))) (node (node (node (lf 9740205143287027277830) (lf 9150548925446248644652) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 6124985642184786214924) (lf 3154468903) (lf 3154468903)) (lf 1826911) (lf 3473749)) (node (node (lf 117108257235091) (lf 9150539923744552026166) (lf 117108257235091) (lf 117108257235091)) (node (lf 1405189058262908952) (lf 891789697939456012) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 1630363545428901930) (lf 83572212875288)) (node (node (lf 85232590957989897410068490) (lf 1117021358502264908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026937276495052932) (lf 891795195497594902) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16577781975) (lf 1117010364661170262)) (node (node (lf 125905692565667) (lf 666607517547266056) (lf 125905692565667) (lf 125905692565667)) (node (lf 1531272257522516036) (lf 111056580591672) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3440925) (lf 963853891597418520)))) (node (node (node (node (lf 548875) (lf 8486322014807327686684) (lf 548875) (lf 548875)) (node (lf 11208532105) (lf 693629116385280008) (lf 11208532105) (lf 11208532105)) (lf 122609976631447) (lf 3522861)) (node (node (lf 85771370446980) (lf 837768495193604148) (lf 85771370446980) (lf 85771370446980)) (node (lf 12282405043) (lf 6125012663782550487052) (lf 12282405043) (lf 12282405043)) (lf 15772442787) (lf 3424613)) (node (node (lf 84023517438318590189256710) (lf 9150539925943575281722) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548469) (lf 720657307998093332) (lf 1548469) (lf 1548469)) (lf 16040911023) (lf 94566456066059)) (node (node (lf 88521223397517) (lf 9150621006130030886998) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166948361) (lf 882790193923817498) (lf 48933166948361) (lf 48933166948361)) (lf 2056381) (lf 128652189614186))) (node (node (node (lf 1089541) (lf 8486529180390187106332) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 8191102041038283653128) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 66526426882073) (lf 3359035)) (node (node (lf 1140957193) (lf 8486529193584326639668) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 7231862344203410636812) (lf 99517816152213) (lf 99517816152213)) (lf 61029942616135) (lf 3482023)) (node (node (lf 18143619768329) (lf 1117009263874179144) (lf 18143619768329) (lf 18143619768329)) (node (lf 1556668) (lf 909808493555810324) (lf 1556668) (lf 1556668)) (lf 2023651) (lf 1035927979182309430)) (node (node (lf 1318945) (lf 1053968765098475622) (lf 1318945) (lf 1318945)) (node (lf 1053962173196812426) (lf 891800694129475616) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3227907) (lf 9150359763266782461976))) (node (node (node (lf 73735) (lf 819749698637578284) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 7305793433487435923464) (lf 130303739076749) (lf 130303739076749)) (lf 122610245001371) (lf 3490121)) (node (node (lf 12013723795) (lf 1053942375476953142) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 76971719917580) (lf 105015642742935) (lf 105015642742935)) (lf 1108016365720617126) (lf 3383707)) (node (node (lf 88520954929301) (lf 1117009263874179148) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235375299) (lf 720658407509721110) (lf 15235375299) (lf 15235375299)) (lf 8121147495) (lf 136347495497735)) (node (node (lf 11476967587) (lf 5682227753418909384712) (lf 11476967587) (lf 11476967587)) (node (lf 6107586627) (lf 8781559997477323096102) (lf 6107586627) (lf 6107586627)) (lf 3227925) (lf 83567984574488))) (node (node (node (lf 106507) (lf 8486529189186280128556) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 7010429357724455305228) (lf 7449600047) (lf 7449600047)) (lf 14967062742) (lf 3408215)) (node (node (lf 117108525703317) (lf 9150566945342316298294) (lf 117108525703317) (lf 117108525703317)) (node (lf 1414164371814629402) (lf 8781559983183671934988) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 9224444023324234498250) (lf 954848892238331932)) (node (node (lf 120409073868947) (lf 9150548947436481200212) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687899719) (lf 7010483408616565243930) (lf 56630687899719) (lf 56630687899719)) (lf 2039929) (lf 1117012562409111563)) (node (node (lf 12148056197) (lf 6272568599774962565128) (lf 12148056197) (lf 12148056197)) (node (lf 117112149942421) (lf 891820485338775620) (lf 117112149942421) (lf 117112149942421)) (lf 3178785) (lf 1026904286380720152)))) (node (node (node (node (lf 1138821) (lf 9150422815860589019164) (lf 1138821) (lf 1138821)) (node (lf 11141415048) (lf 6125057697579801018376) (lf 11141415048) (lf 11141415048)) (lf 135804653068439) (lf 3260721)) (node (node (lf 253969) (lf 98964502806580) (lf 253969) (lf 253969)) (node (lf 12550856883) (lf 7231817308207136849932) (lf 12550856883) (lf 12550856883)) (lf 1603338648727339076) (lf 3359079)) (node (node (lf 100615582834835) (lf 981886981804605498) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058205) (lf 720657310145576980) (lf 12685058205) (lf 12685058205)) (lf 974947) (lf 954862082686615563)) (node (node (lf 8117414155484147122316) (lf 9150612001129799385178) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12101532526851584983048) (lf 999883785980280858) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 1941693) (lf 6862891440528599253016))) (node (node (node (lf 2483134469) (lf 1035913684658733084) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695816810634) (lf 7305676339897124077576) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 66526426767385) (lf 3506491)) (node (node (lf 3288473609) (lf 9150620987438333214772) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 738667311682322444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 108203214782563847118798918) (lf 3506547)) (node (node (lf 48929945346057) (lf 117656200593480) (lf 48929945346057) (lf 48929945346057)) (node (lf 1540256) (lf 882786897804951572) (lf 1540256) (lf 1540256)) (lf 2056403) (lf 102263910105146)) (node (node (lf 1297054836638056464) (lf 1130484879725854732) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1495237412451287052) (lf 765702102512386084) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3211529) (lf 8412526029114077249560))) (node (node (node (lf 1122439) (lf 1035922479140896812) (lf 1122439) (lf 1122439)) (node (lf 1062952877763674252) (lf 891787498916200456) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 9224362949183415074970) (lf 3375437)) (node (node (lf 7748434236364146507923) (lf 1035927976699068470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 76971719983116) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 66527500755017) (lf 810731505138958360)) (node (node (lf 720660063086346376) (lf 117656200593484) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 55531042054213) (lf 7010528442413815775254) (lf 55531042054213) (lf 55531042054213)) (lf 8523800663) (lf 128649974611979)) (node (node (lf 12013854883) (lf 630578720528236552) (lf 12013854883) (lf 12013854883)) (node (lf 14295916739) (lf 891806189405798442) (lf 14295916739) (lf 14295916739)) (lf 3293463) (lf 1116976278525280280))) (node (node (node (lf 1155211) (lf 1035922480751755308) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 666609716570521612) (lf 12819226791) (lf 12819226791)) (lf 1859683) (lf 3277145)) (node (node (lf 117108525670533) (lf 1026920779055136822) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276715) (lf 675621311724306452) (lf 105015911276715) (lf 105015911276715)) (lf 9224444022773874507946) (lf 85771236130844)) (node (node (lf 8043618171440365453450) (lf 8486529211176512684116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 6272640667264605274138) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121032761) (lf 1053967664244621323)) (node (node (lf 8412526040113556504708) (lf 7453160220494521352200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1098995421161226388) (lf 3293473) (lf 1116976278928293912)))) (node (node (node (node (lf 1204359) (lf 8412670146501176623132) (lf 1204359) (lf 1204359)) (node (lf 25841543503907) (lf 8191093033839028895752) (lf 25841543503907) (lf 25841543503907)) (lf 1108007568553951382) (lf 3424565)) (node (node (lf 385035) (lf 8412670159695316156468) (lf 385035) (lf 385035)) (node (lf 12550824083) (lf 693631315408535564) (lf 12550824083) (lf 12550824083)) (lf 1603338648727093284) (lf 3391851)) (node (node (lf 963853893275631750) (lf 9150620990736868098106) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576148511) (lf 738671706507608084) (lf 34638576148511) (lf 34638576148511)) (lf 811059) (lf 1026919680415924276)) (node (node (lf 4228128799) (lf 9150639022727563657306) (lf 4228128799) (lf 4228128799)) (node (lf 50032947060803) (lf 855768598575562778) (lf 50032947060803) (lf 50032947060803)) (lf 8523735103) (lf 8412417942723020161048))) (node (node (node (lf 11074084997) (lf 7822230229749414133804) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 765686710423339016) (lf 26941055131685) (lf 26941055131685)) (lf 1794139) (lf 3350935)) (node (node (lf 1812111379) (lf 1116991672091082804) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 7010528436916257636364) (lf 34638441930775) (lf 34638441930775)) (lf 127008828350631) (lf 3408249)) (node (node (lf 48930482233365) (lf 125352782102600) (lf 48930482233365) (lf 48930482233365)) (node (lf 13356277955) (lf 909808494495481876) (lf 13356277955) (lf 13356277955)) (lf 1728691) (lf 1116994971498381370)) (node (node (lf 10805813401) (lf 1103489670777962516) (lf 10805813401) (lf 10805813401)) (node (lf 7449731147) (lf 90165859450916) (lf 7449731147) (lf 7449731147)) (lf 3178765) (lf 819738700165857304))) (node (node (node (lf 1122313) (lf 94566456328236) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 5534689831825006821388) (lf 3288719403) (lf 3288719403)) (lf 14832853149) (lf 3539277)) (node (node (lf 46732801155093) (lf 7896161326730020814902) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 7305793435686459179020) (lf 31339772813337) (lf 31339772813337)) (lf 1925227) (lf 1026904287253135384)) (node (node (lf 87971199090824) (lf 1117018059967332428) (lf 87971199090824) (lf 87971199090824)) (node (lf 125908377182341) (lf 82469278056470) (lf 125908377182341) (lf 125908377182341)) (lf 7986667575) (lf 1117009263874179083)) (node (node (lf 1351717) (lf 5903624711100845686792) (lf 1351717) (lf 1351717)) (node (lf 14430134419) (lf 5906038832) (lf 14430134419) (lf 14430134419)) (lf 3244315) (lf 954846692342661144))) (node (node (node (lf 1155085) (lf 819754093060210740) (lf 1155085) (lf 1155085)) (node (lf 167129056133164) (lf 5682272791614206427148) (lf 167129056133164) (lf 167129056133164)) (lf 15504023779) (lf 3440987)) (node (node (lf 7822230220957885309074) (lf 1116992771602710582) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9224227824150620029082) (lf 6051225691885624573972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1941733) (lf 94567328710700)) (node (node (lf 18143888236557) (lf 9150621005030519259220) (lf 18143888236557) (lf 18143888236557)) (node (lf 126458200121478) (lf 765696602806763546) (lf 126458200121478) (lf 126458200121478)) (lf 16712122612) (lf 125353654730852)) (node (node (lf 10847144912193109417990) (lf 6125012661583527231496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 52232775721031) (lf 3260711) (lf 774704906270769180))))) (node (node (node (node (node (lf 548869) (lf 810733703289798684) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 7305604282303086018568) (lf 15503581351) (lf 15503581351)) (lf 103367511432038939215151126) (lf 3440941)) (node (node (lf 81000833945388945089052676) (lf 837768491569725492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 7305586270103599759372) (lf 3691421747) (lf 3691421747)) (lf 15504007363) (lf 3514795)) (node (node (lf 30238247673875) (lf 1035930175722324026) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685107381) (lf 693635712381304852) (lf 12685107381) (lf 12685107381)) (lf 13503516619794991923246) (lf 1053936880133685292)) (node (node (lf 1279038238836817932) (lf 981902374967394390) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933166964745) (lf 891797393312710682) (lf 48933166964745) (lf 48933166964745)) (lf 2056379) (lf 126453166358630))) (node (node (node (lf 1597587) (lf 9150548916650155622428) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 7010510420318724866056) (lf 58827831861283) (lf 58827831861283)) (lf 48934106603545) (lf 3408183)) (node (node (lf 1433739) (lf 963869284760207412) (lf 1433739) (lf 1433739)) (node (lf 1387139475112869908) (lf 7010483400919983849484) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 9003074083391570215076) (lf 3285391)) (node (node (lf 18143619768341) (lf 136347495530568) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292335) (lf 7453250299084138692628) (lf 12819292335) (lf 12819292335)) (lf 2007251) (lf 100064886882358)) (node (node (lf 4228112407) (lf 1053967665586847844) (lf 4228112407) (lf 4228112407)) (node (lf 119860392116362) (lf 87967910002720) (lf 119860392116362) (lf 119860392116362)) (lf 3162371) (lf 774702703623634968))) (node (node (node (lf 11074183301) (lf 819749695282135084) (lf 11074183301) (lf 11074183301)) (node (lf 1351104630041640972) (lf 74773770469384) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1558295504352788506) (lf 3293511)) (node (node (lf 12013707411) (lf 837769594705231926) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 8781415867995595816972) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1108016365720846502) (lf 3219847)) (node (node (lf 48932092911641) (lf 128651317035080) (lf 48932092911641) (lf 48932092911641)) (node (lf 14161600707) (lf 693636811892932630) (lf 14161600707) (lf 14161600707)) (lf 2007221) (lf 119856096297032)) (node (node (lf 2885984291) (lf 16442523736) (lf 2885984291) (lf 2885984291)) (node (lf 5839167571) (lf 7010528451209908797478) (lf 5839167571) (lf 5839167571)) (lf 3293455) (lf 819738703521300504))) (node (node (node (lf 10268778629) (lf 963864886713696300) (lf 10268778629) (lf 10268778629)) (node (lf 4228243499) (lf 6272559594774731063308) (lf 4228243499) (lf 4228243499)) (lf 52232909938767) (lf 3490133)) (node (node (lf 99516339626131) (lf 954863185017077814) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 891789699013197836) (lf 1531963) (lf 1531963)) (lf 1630361895557480490) (lf 810733704162213916)) (node (node (lf 102814874558611) (lf 128651317035084) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026937276495052932) (lf 6051252716781923729434) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16577781943) (lf 117656200593419)) (node (node (lf 12148121765) (lf 8191020976244990836744) (lf 12148121765) (lf 12148121765)) (node (lf 1531272257522515988) (lf 111057654333496) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3473693) (lf 9150566928849641881624)))) (node (node (node (node (lf 286739) (lf 9150404801462079504412) (lf 286739) (lf 286739)) (node (lf 11141415048) (lf 720650710928326664) (lf 11141415048) (lf 11141415048)) (lf 118211661586583) (lf 3178801)) (node (node (lf 94567463469188) (lf 963869282075738164) (lf 94567463469188) (lf 94567463469188)) (node (lf 12550840499) (lf 6272586616372495335436) (lf 12550840499) (lf 12550840499)) (lf 8634112179769926238370) (lf 3457381)) (node (node (lf 84023517546404981246148614) (lf 954865384040333370) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548461) (lf 7010483405318030360596) (lf 1548461) (lf 1548461)) (lf 131407344877742) (lf 94567329153068)) (node (node (lf 86322065875085) (lf 1035945570495938646) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 891797393312776218) (lf 57729259970569) (lf 57729259970569)) (lf 2007277) (lf 136348771008632))) (node (node (node (lf 872488965) (lf 9150611967044938924060) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 8781397851398063046664) (lf 129205167038635) (lf 129205167038635)) (lf 66526426865737) (lf 3391803)) (node (node (lf 2214731789) (lf 9150611980239078457396) (lf 2214731789) (lf 2214731789)) (node (lf 103915996881045) (lf 7305649320498383061004) (lf 103915996881045) (lf 103915996881045)) (lf 61029942616103) (lf 3359091)) (node (node (lf 31338296188951) (lf 116556688949320) (lf 31338296188951) (lf 31338296188951)) (node (lf 12752224416) (lf 81369766494228) (lf 12752224416) (lf 12752224416)) (lf 2023635) (lf 1053942377691824182)) (node (node (lf 18143888220177) (lf 1117019159881777254) (lf 18143888220177) (lf 18143888220177)) (node (lf 42336231399437) (lf 87967910264864) (lf 42336231399437) (lf 42336231399437)) (lf 3293443) (lf 774702707247513624))) (node (node (node (lf 188423) (lf 9150422824656682041388) (lf 188423) (lf 188423)) (node (lf 846771849111306380) (lf 7453367386077380771848) (lf 846771849111306380) (lf 846771849111306380)) (lf 9224371956933029675210) (lf 3195211)) (node (node (lf 14161207443) (lf 1116992771199664182) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 76972793659404) (lf 135802505322663) (lf 135802505322663)) (lf 9076870067985174806694) (lf 3473791)) (node (node (lf 84122774184073) (lf 116556688949324) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 720658409657204758) (lf 1613893) (lf 1613893)) (lf 8121147479) (lf 136348770959432)) (node (node (lf 12013838499) (lf 7231754255613330292744) (lf 12013838499) (lf 12013838499)) (node (lf 6107586579) (lf 93464394334250) (lf 6107586579) (lf 6107586579)) (lf 3162391) (lf 1026904284635660312))) (node (node (node (lf 221195) (lf 9150611975841031946284) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 7231790286609372577804) (lf 11745452199) (lf 11745452199)) (lf 1826977) (lf 3424599)) (node (node (lf 117108257235077) (lf 981884782781349942) (lf 117108257235077) (lf 117108257235077)) (node (lf 1414164371814563866) (lf 1071933684510949388) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 9224444023324234498218) (lf 1053928084040663068)) (node (node (lf 837755303000948874) (lf 963886876946251860) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 98530627489893313900199942) (lf 7231844337501482516506) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121147449) (lf 1117012563684425818)) (node (node (lf 15369412773) (lf 675614714117668872) (lf 15369412773) (lf 15369412773)) (node (lf 121510330671253) (lf 107759119564868) (lf 121510330671253) (lf 121510330671253)) (lf 3211553) (lf 9150620972045170425880)))) (node (node (node (node (lf 1204357) (lf 837755301054070812) (lf 1204357) (lf 1204357)) (node (lf 1360008) (lf 6272631650169745866760) (lf 1360008) (lf 1360008)) (lf 135804116066455) (lf 3309873)) (node (node (lf 385041) (lf 1035926877187440692) (lf 385041) (lf 385041)) (node (lf 12282388643) (lf 7305604284502109274124) (lf 12282388643) (lf 12282388643)) (lf 1603338648727339044) (lf 3178857)) (node (node (lf 118209782161559) (lf 8486529196882861523002) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992669) (lf 8191075026037589147668) (lf 12684992669) (lf 12684992669)) (lf 974931) (lf 954862086377865268)) (node (node (lf 8117414157133615890572) (lf 1026940570264436826) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99135754527523827993837576) (lf 84669375119386) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1810621) (lf 702645109585575960))) (node (node (node (lf 4630683653) (lf 9150638988642703196188) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 7453250292487068925960) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 12691760790363645214744) (lf 3522875)) (node (node (lf 3288604689) (lf 1035926878798266420) (lf 3288604689) (lf 3288604689)) (node (lf 1098981675319459988) (lf 7453232280287582666764) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 108203214755541699262988326) (lf 3539315)) (node (node (lf 48932092846103) (lf 1117012562409111624) (lf 48932092846103) (lf 48932092846103)) (node (lf 4765294659) (lf 7453376399873705295892) (lf 4765294659) (lf 4765294659)) (lf 2056371) (lf 1035930178205564986)) (node (node (lf 1297054836638023696) (lf 1103475376589717516) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 182524098150412) (lf 765702103586127908) (lf 182524098150412) (lf 182524098150412)) (lf 3227913) (lf 9150395792063801491480))) (node (node (node (lf 1237127) (lf 1116987273641525292) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 8781541966586139164680) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9224371956382669815962) (lf 3440973)) (node (node (lf 1220629) (lf 1053942375476985910) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 76972793724940) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 66527500738633) (lf 83572212432920)) (node (node (lf 87971199107220) (lf 1035947767908483148) (lf 87971199107220) (lf 87971199107220)) (node (lf 55531042086981) (lf 765694405930991638) (lf 55531042086981) (lf 55531042086981)) (lf 8523800631) (lf 136347495530507)) (node (node (lf 15235080355) (lf 8190984947447971807240) (lf 15235080355) (lf 15235080355)) (node (lf 14295916691) (lf 93464394399786) (lf 14295916691) (lf 14295916691)) (lf 3326231) (lf 83571340050456))) (node (node (node (lf 1269899) (lf 9150638997438796218412) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 8191020978444014092300) (lf 16040452263) (lf 16040452263)) (lf 6913040483) (lf 3293529)) (node (node (lf 117110136283269) (lf 9150620988537844842550) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276699) (lf 7305586274501646270484) (lf 105015911276699) (lf 105015911276699)) (lf 1941739) (lf 810742494416699403)) (node (node (lf 981886983751221386) (lf 9150611997831264501844) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 127008023044291) (lf 7453232287984164061210) (lf 127008023044291) (lf 127008023044291)) (lf 8120901689) (lf 1117018059967332363)) (node (node (lf 1368103) (lf 675614716802023432) (lf 1368103) (lf 1368103)) (lf 9003002017000365523092) (lf 3162407) (lf 6641602571436743295004)))) (node (node (node (node (lf 1204363) (lf 8486457122796149047324) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 738665112659066888) (lf 58827026571307) (lf 58827026571307)) (lf 1108003719927611542) (lf 3473717)) (node (node (lf 385055) (lf 9150539922645040398388) (lf 385055) (lf 385055)) (node (lf 6863008549520194945170) (lf 8781343810401557757964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 125909316706469) (lf 3441003)) (node (node (lf 7896026202252887867526) (lf 1035930177333149754) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823216705591) (lf 738671709728833556) (lf 69823216705591) (lf 69823216705591)) (lf 679987) (lf 1053941275965161483)) (node (node (lf 6375612447) (lf 1053962168028708954) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 84669375381530) (lf 58829979623499) (lf 58829979623499)) (lf 8523604031) (lf 8633778871607937433624))) (node (node (node (lf 13221568645) (lf 8486313016404165951532) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 891787497708060680) (lf 26941055131661) (lf 26941055131661)) (lf 52232909840411) (lf 3547567)) (node (node (lf 1812127763) (lf 837769591081353270) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 7453250294686092181516) (lf 31339772698647) (lf 31339772698647)) (lf 135805726941383) (lf 3449251)) (node (node (lf 31337759285257) (lf 1053968763756265544) (lf 31337759285257) (lf 31337759285257)) (node (lf 13624713411) (lf 81370840498196) (lf 13624713411) (lf 13624713411)) (lf 9224480056518695862450) (lf 102263037575179)) (node (node (lf 1319069) (lf 134703328297016) (lf 1319069) (lf 1319069)) (node (lf 6375989319) (lf 90166933192740) (lf 6375989319) (lf 6375989319)) (lf 3195149) (lf 7822239225953552613400))) (node (node (node (lf 9739988966106397196292) (lf 8486457131592242069548) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 5682263784414951669772) (lf 3288719399) (lf 3288719399)) (lf 1810645) (lf 3375445)) (node (node (lf 46732801187861) (lf 8043735279319965663286) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 7453367388276404027404) (lf 66524279136309) (lf 66524279136309)) (lf 61030076604459) (lf 1116976278524854279)) (node (node (lf 1269787) (lf 125352782102604) (lf 1269787) (lf 1269787)) (node (lf 125358554259650) (lf 909809593067438102) (lf 125358554259650) (lf 125358554259650)) (lf 16712130791) (lf 1117009265149542484)) (node (node (lf 55528894341157) (lf 666607515399782408) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698569923) (lf 6979780656) (lf 14698569923) (lf 14698569923)) (lf 3293467) (lf 8412679151501408124952))) (node (node (node (lf 42333143965709) (lf 7822239241346715402292) (lf 42333143965709) (lf 42333143965709)) (node (lf 1369121227842879504) (lf 6051207673089068548108) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15772459235) (lf 3473755)) (node (node (lf 7822230218758660702340) (lf 102259682246714) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150619963546) (lf 6272586620770541846548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1941677) (lf 94563100622859)) (node (node (lf 15944730714125) (lf 1035944470984310868) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575395639430) (lf 7010528444612839030810) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16712122612) (lf 1053968765970890854)) (node (node (lf 88859811120685952352403462) (lf 6272586614173472079880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 52232775720983) (lf 3309863) (lf 6715425576528734748700))))))
set_option maxRecDepth 524288 in
private def p21432 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab435046598d5a1962347c6ad0d1d16be36685ae8d371b3434d46958d9a1a5231ec63d0d551a1634286a88d331a1434c46758d4e19d2315c6a70c5517ce35385f28b571b1c2d545218d6e1482357c6b50a4116be3578520802716bc00945ad8b5a004a2d5c5ab0025169e2d3801298df02cc327c04d18dd1586028864e83af15840eb4c2b80f230aa616c079185930760238c1c849701e412543a780f60e9a047c075011d128e2a184a2856b151c15a43a980f60ea2277c58309dd082e02c820a847301e411c423180f208c2119c079046508d603c823497ff01e45ff423780f208da17ec58705f90fce2a283f288a3161422844f38b0613ca229c58508a511562c28454889f1614227437b80b60dea090c0570241048e02b8122811b01d4046408b80ea022a048c0750121047e02b811e823b015c08e44a18a861282254c543095112962a184a4894f150c25343f98a8a0fe21fac54507e90fc62a283f087ef15141fb44f18b0613c227ac58309e913b62c184ec8567151c15942b78a8e0ada158c54705610c0e2c3830285ff161c17f42fb8b0e0bea5fcc07717f105c603b817082df01dc0b7417580ee05d222bc58508ad0df602d837c998f157c61d4cc5868a30325fac05917e9330e13c80aa994b0974038822a98df329402f414d80ae05346374cc1891600aa65fc0c30237015c08d4ca98c3e182635686088c23015c0a8811a8afb15842be46038c22180a2ffc30f04a10dfe02d837e8bf709a402881a30bf632a22efc5df0bfd32f62cb832c80070afc00146538c7a194a65dc06d0162090c01a8084980301e46004cb9807e300a31cc2730a1d07ee02881fa8bf717ec31c4cb780e23232656c6410b6531f61fd846c98c70cec65640a598fa0292327c26518c5190e32186c70c9d0eae03d83aa8b83013405285c10d8a16cc031800518cd32060528c8102190eb603d83ac996b0134003806299670b040014cb185823232657c2cd042d16de2db86b90c260a0a2e4c5c9014932b626f83a2995717040524c6798ce07ea60acc1505051ac636486b10a4132a6174832080cb01340324ca7825a02cc12f80028b9f0134018838f00c1000e02680030d0a17fc0fc800f000a173a001c04d0b7617540014c7d98fa07f231dc6a70c75170e00980a50b8616aa324c63d0c91177e34285de994b32440d8422985d208a2651c0710451317662e80c5032d18be364862e9177169445d467b8d9219ea2e3c5c701491986364866099430a241534c9f85120bb264ec069193117ee35c85fb18c5326e14482a4989732642c38c4b065132662c6832c989709e463d452b85160c7c17640a990d211a443240698b0e31ec13c8329189602a42c685370a560b6419a82170422054401e8068992f14cc29585830996143a625cc7b04f2161c1948209189532560b08c8985123222649c6b90bf532462f88c8f8d7216da646c04f014a32040894c8b84c60a0a644c2a50afe0bb2316c6cd0c5908ae11586030c2209fa0a9c03b02a516fe36385be990f125c635c52118d61a22307c60f050531fe363860298fb31fc2fd45f7837e0cd2085c051021516f605280870b821b142de45b180ea00e404545a98bee17fc2d485b10b66191c63e45c58b8a029263ecc7d00c5191635c8644821707240fd400380be000c0854c85810a09ec2df86118d8e1842641c07b0155174635c85d09903174463fc6b90b890a0614086178b62185a63ec00706e131b663685f698f716242894c798d8a17da2edc6c70bb51906362864098ef02942ed85c38d8e170a63ac05103f206c42fb86c50bd931ce2c3858502e701dc0b94c718b1a0cd2054c5370a56015c02c82d9015131be061811a8ba7174c35385fc8b9f042c02f85cf18db1b142d945cb8bde1b1c2e54c6b8d9a1aba632c07918c931a62d885fe8d3b1b2434e4c678bfe02942d885c698cb09c411a417780ee05da631c1c903f105de065817698c309ec052860f0d8a1702054c58701520ca262fc1ef183531762c3858518b701dc0bb4c4b8b12160c193850f0a2515fe625862c83af15142bf41d583aa075c29f4c59822e0b6262bc1610305186e364861a98a7151c6294c558ab20db42024c53851a0aca628c5631875313e0e8802a8c4b1b343124c4d8a8a0f4423180ed07e5312e366861898930f241f34c4782120b12359c6b30a4131162f286638d7e198a33cc6790d9a1782621c44305da310634086870c6930fe32f8c3d8d9a19e261dc5410af930e632f866b8d9a19aa61bc2a7186b179430ec6bf0c3930ce1e5844298630094013848e985f0c442cc4c2d84e208c2615c26f046530a62118c27878e0f92612c017004e0d82611c2fd1826308603c81cd04e208ca125c1cd049608c260fc4130816035260ec2ad018e03e260dc547061a0ac260cc0c301f1305e13f8c158bee1b1430743018b0e0c241804c138b0e0c02608c30f0b310de602d837b0aca0de20a9c05502a601a2607c6a70ba507460e781d10a7d303602d83789817016c2be855f0ac20dfa2c0c5410b01302623885988837107420d85651809301e03d833f074d301602d833d06f5300e02a8068980309cc11a4bff83a608c2272c39f09c91a2e364868a97fb14f4297820905b12fee1cf84468d971b343654bf981a605c25fbc3d507ae00aa5fac1d304de082a1c9c36d0725) (ReplayFast.packedGroup 6 0xd9c194878f06ae0c7c56c47299ad6029c03a80790e511cae0b08a7d15220af41948a928e532aec54082bd06522af2393c0a70042331c10546fb972a2d2415f8b788dd31b94398872b0afa1bb437486fb0e66058421e807500ee1ca423684691536020c393472b80f601dc395875b88b21c5e22a852f18751b966b88d8b0dca1bb45b686d90b4a01d403b875b0106365454e8a908dcb362c3768b0116da1d842d280a700f6007c00a807900ee2e34227845308aa1da41948465078a14e461c86e503820cbc2ca830d09e6040438b4b8d8b4a1dcc3ad8161171936661868d50971b01d403b8b8c8ec316943b04d97838203ea6cac1610ee52e360418b8d153b15d454e46af8d5e199c1f24d9384462f5a6c8c6670d5d363e27e85989b1b14242894b8d80f601d4011801500ee2a445c883af06c22e326c5c5a50e1d362624b8d878d1e187a6bcc1eb049d35de187807500f235da67fc28701b20a9a585c287054d1bb6188807500ee1bb23a0c5a50e812bfe22f8d288c1f340c3074aa7961205f45314aa388f2125a38bc7170446029c1948cff154d1c5e03c8aff0e2e05f40bf8b0a8e2f2bfc03a807914ce05ec55146ed88c206fc0c946e788f2088c2714441873e110236cc07b00ee116c6bc46d58dce1bb436a80df0db11bb606d80d90e2d1b9e36986e701ba1bb26c2caf114ba05f45794c478aba311a6c1c3c7084e0f9a61cc55d0212109c06d840718720f9a6c0c47904460e7c2734d7f87ce35f61538d7b8c4619a26bcc3d308a935de27f82549ad31a843194b698d1e125257fc07500f201dc5478b6903022bfa67fc72f063e1e325cec773063e1caa587c02f077233fa580c0a7065232f2553c07500ee2c046b48b0f02fe2a9a5c5cb8b0af22e725b6c5a50de92c065808b6c9aeb0c3419a4d278a8e349a363c6c70be135ce16d82c49ae316943994d6b814e0ca46b54d6f8b2e0cd26b6c30d065935ae199801f0382046a580cb0103022a4a6b4c17b02fa29b20ecc1d903b614fa6b3c3b906760dd432183a28b4f01440e285a69acb0ef419d84b306e9358e01e8c029a3b0f6468e4d6188f2126a6afc5b5015601dc6094d5d94ea04d452e4d5b992609740854163834202fc0b145b580f209c405545ab8b5616d2640c04f1901356624385670a7d328e12e827b0c06328a6abc3c1095a0dc26aac2f91859179e04183b70bce061a6a9c323052a0bea6a8c1c10669353e23b84969a9b1a543444c8788ee321a6a5c46108e5352607882b29a8f117c2cc4d4588be0fc26a1c3d908a1040e062816e81fb040c00b80fc988b31140c34d4187a60fc269fc4f70b3134f61a2837a8f0b1254343869e8f031e142c0878086d3147424d41e589060794251435f86be006c1b44d3b867e0d8269cc623054934de33f8659076934d622d83d307e534ce1478c129a63198434584950a360f92697c3d307ed34b62b482d69a570f441fa43418a72128c250804b06820d82694c3d107e5349e18685988c0b1a6c3024d258afe3282691c569022e0b5a180c22f0601348633186309a3f06fc1974d1d82d6114268dc483090200aa68cc3090b31345e06f81869a2b18341234d13845e13ba688c2710495343e14482f09a1b01cc0388d0a8f0b16943c24d0b88f2139a684c3c9088d179e32c85e69a0f0144323864518d21714682c00b03f5340e03983bd0c7d3406022808c99ff0cec1c48cfd86e232b66568062864309841904cfb806202d41c7806299f31214276419788c2065a67bc03901191846065861099eb032c0b74bf988962fe2227c3d908b211ac2274cf3818a062c0b74cf1867a33be2098c0c999713e46654cc182de05cc069844e994b08f40e38ca4897f123466044b9897212fc29f4ced891e14fa675c4630b310d261a483470a7d33a663681fa99cf0f441f84ce58d1a19f42204ce387921102670c28d0561337e15f8b9099bb11fc2504cdb80ae02aa66cc2bb0bf5335e017805e99ab12142794cd38186048a668c0571985333e32c83b0999b097c2578506999711fc2794cc98ba607f2655c4f709e5329e017817d033231ba642c28905d531d619e836098cf00a41b14c638722019260bc25f095e305c0fd4c238806044a605c4f308fe12340fa46cd867a0dfa364c1d103e9094e2d78618849f094c2ca824e8ce319c435746c7991e017a115c23f04ba01c435a800504551b1627d82548d7f017c14085ba8d730d0c1a0853e85b7189430c42d385a614c416d42e58af20b9235bc0b718e908ae12e822a8d6b01b464245a980a2319a052c0510149014e02985a8845301c411446b384c20a0a356c07318c51aae2a08c0a8d53161c61146a78336329a031c04d00c5017e026805e80c30134030416380de058a0fcc05103f10596037816486e7014c1b9437180a60dc2042c06d01090dbe029836e86eb014c1ba41ff80a207fa0fec05103f9044e0278112821b013c086410f809e043a088c04f02210e8603983a0810f01b4043422d80e208b21d1c073074515f62a0857c8d1b1afc359466f8d7e19ba343c6bf0d19178e36485e28b5b1ae42d646738d7219ca314c6b90c51173635c85cc8c7f1b1465545a78d8a169a31bc63f0c6d188e31f86228c1b18fc30645eb8c7e17aa340c6870d0119c634386708ccf1a1c333465b8d0e196a326c6870c9917a634385e88d43)) (q (ReplayFast.packedGroup 6 0x8ca16dc2c305b62c2a6e8cd870551373e34886930c46199c6e2cdc50551373610484ca9b97094412a8dc9808602326e3c1eb04a1371628f83e89b87199c1f54dc186ae309a6dfc345075136760d683191b370c3c19846798cf2342268cc5871a31360e18782588f0b1a1c6b0471f80f600ac07c871e8d3f1a7c343878499e733cc2394d4998820bc268ec027003603fa68ac3db005515fe2bf8c8499d30fa4637c6670d212ffe1a6833f09412fae0658170854f1af430d8661054e147c1f34bc983d612a25d1c0df01ba1e8a5c1c02b053a2c9e1ee853e8cf319e468b4aed9792056a56fcd0f0afe326a565c35518512b1e16f8b0a95872fac1f54ab79142169444f4a9f84e6144a0e9c1d304de08e254dc30f06592a5e00b816e951b208c2d2882083d307a412c489d8b4a1ee23bac54b0aa2221235ac0b10d6908ae058822a871b13ec6ce40bd817a366a1c1c38307191c6e0d2889c8e0b151454d422984ce08a2359c0b70d651ab61dc86ac8def0c346a4460588ba3472125c271049506361378bfe812713dc049409d808607d2049c093031a01b403984fd013a2ba437b87050c0a14441d9871b15d91d561d583a907a61c7e19f83f6831b13f404986f7013a1c14302807300da01c40c68ac30a220ecc563871b8caa1a6c686859b0ef5193e1b183f0831b1bdc27f87050c0a01cc0368071185614441d983a90caa0d14264869b0f0211ec273409b8966014a049c71b09fe023c0208039012205e40498001013601bc03980710e3e2e0c51b8b27031a2e8c09c864e8e3713fc047801b07511c16302807300da01c438284fd0eea077c123860b0cb60eca0c7c06f00e2343a04ec71b013a13fc038807300da2afc0378b830002026c048808f02f206340c7803917462c9c51b813918dd027627f8c2b0e3613f4005809d00e601b438f8ab715961d540e681f504662bac01e804b04e6274c56f8aed19f612bc67447558b2a084c02a85b508de0cc23a9c27301551c7e615808f0072010c109471b89fe1654037806d00e20ea41d5802900360d341a2844d0e36023c54745b78b6e018a38dc06f00da30ac11b823304e209cc04782fd153e2a5c54685310966133c3c0470589fe1c1238cc1df048d181627e86050ea51bfe68681df1a2a1a92302c4ff00da01c437f84f703be1d5412386051a191c5606e8d828e2706b419a46f789ee1c7c27e871b1a1a1a8c32d807300da1c4c1da84ff0dee01c4352860d0e2a124c123471589fa1c6c27b871f1a1a1a7c34384790e26125435186810b2601bc039834f06ae1c541f883c507a6111c38c4dbd8a76132a6ddc47f09f2128a6dcc33706e52f260908cd302b9014e5e48052903b072440e4db7808e04026dac3571ac136ce22f83f29b6315642a78555135d36be4a1835312c5112e4be835712c1034e069844a9b5b0f4c2284dab8a7e1ae46d4c4890055369e19e8c0c9b4b1f1c3dc82df0fe9368e1948305182530ae0e98c2a9b4309a415d80a49a77118418b8d3a9b3f072c1054d9d845e094255ec4b315790bce226817084970bcc1254ab780da01cc55b4bef81662fba6cdc03302fe03825f9c4b104be02dc6838375001a004458046a785821a9a5f7c12d0c9d2fb62d9805e97d719a431182aa871b0e345f5839117d90e361c6838f17e50e0e1c18389070e2fba6cac1c90b5135c60ef82ab1aa7361c24e410b84ca042a69dc4ff0b3134e652a8a510702296a67ec131033606da50bc23f0486285a518c2411461335623e84a2899b14e4296841e8993133429684c8987304b457c4be1838a2c02321c64307412f4e0ef849c979300440028cfc96f30c2c5bc4bc788ee12525cec3c718a92e561878334971b14042cc4b7f84a60a925bec7031a9d2d361e8841e961b04bc4ec45d3824e27c209fc13f028604b409c8af4827f04fc586813315e504fe094813f1699044e0ff85d302252de622e816b03212dd6182833096db037465086210cce360a5b1cd7b19412d5623e84ca8ce315643388c54864306741904b498ad20d22580c25f0b51000e099800280a7014c0fd4abd84d607ea55dc0391805112e2258c5a913b10fc0b2481d84ca07fa400c6a10cfd1f661828d528f3b20043ec879d01ba20723ecc0d901be1f62400c7b51002036c44e4a9d8b0e0c142cc4a9b87a215a429f4a9386aa1e1623c84948ed7145c28c8d7e8ed311f425047638cb61a423adc4a30942012c69d47418ad21062399c4790f0a1382394c29301d60ad2393c04501151c5e03d807919a91c1e23c84970e0734e434946fb80ea01e437ac1e7049d1bbe67480628abf157c2c086e98e821cf2372cbd915ae08fc5ef455f8dd21b9439386ef18761d8438384dd1ad6029c2af87030a1e0ca43878505063e2d8c5f082bf17911bbe39386ed1ad6029c03c86fb0ed21bbc11183290dea0c7c39446fb8e4e15f46b580a700ee1c5c21e816118761d84194846d0df61ccc111876308d21e32399c07900ee2df45ba82bb16fd1c5e38b873304461d6c3b4cc3b0ec301ec03c852d19551d6e03d80770eb61daa38bcb9d08b201ec03b87168e671c9c6b580a700f20ca4394472b81b6360a394cbc716aa0afc5e946e58dda1ba4372870b0de635ac053807b00ea01e403b875901061ca4111878b19961ccc395876e8e671de43ac80a700ea008c00a86d90ebe) (q (ReplayFast.packedGroup 6 0x3b6e0fa821280c702d40314cad890a32b20d8c0b30362324664880609db3118c6174ed780b2015410b4ed5851216ba2d5c5ab00c5344e27f8512995b13ec6894bbd89ee2ef20f9c31503e50e36184838c93bf11644ef41e58a020792159c30705651ade12f86b686df001400883b9071232b41b74ed38a120ea2768c0d919413b3e01d8c029d9b0c4c0f382b09d970f2c0b084429d93037c6504ea18626166261acc57186a32820d9c4fd03660c540f78ea09a7301dc03d845487070e0c69c4ec782320dec20f4ec58ace0824761c11905b13b0674e8ea29d7f045416c4e918a5e14c406a41b389fa150c0d9831703d6128c2998e909d7b159c1048e2497cb12041ad84a08bef0c442fb4993932625242118984969f088c64241b389fa150c0d984630b96023c5a74be3948a2fa456a8be517c62c3e0568b0e969f0c440df8b4e8b9713f41ae85ca9d1314ec29682d68e8b10b421a8744836713f42a181b3094214cc73dc3111d2125ae4b585a51d1106f62a58e7a83673a7c61281b3037a065a75dc4c10a7d065e18881bf032d06ce27e8e9f08c2150c18881b29d730f241f44c7589fa335423e82091c8207c463a4e418ace132a6d8c3d307ae316a0dec04901fd06ce0de8b4e82cf00ac0b381b2941f15a4720498f9b62263a122c2230489277e2358d428ba704fc50785d313bd2f762c3830b1d211b0e31186c30af52f3e2358472977b14242774b278aca2c9a5dac07700f2304a58ac4fd09452b365eb8bdd047e2b52559c07b16291d6e3ad8bcf159a09045de475b8eb608f41218ac08eb72acc11f8bb4898f0ea4240875a85fb131c17e4b4f969e166275bc22305d5317602584a085670a3c1594c398196046a5a7cc5d03252c5619f802a825304a458a8c3913c9284e13c8328825304a44fb8139169d04a6093812914253ad613882389d673a94420434b86960e9a758c11d05b13abe29c84549cf736c473d4ead84f2143a755c223048d05a622e83e102d23aa61d484549d4f159c74e853e9d4b222c11188b89d4715a45934ea1894614ec158448389e6142c11842b5894614ec2408483056a039c015429385220a4c0154e9d852e3a7274fc045011d3a7614c802a8a2f145c1f24e9b9242141448e4e998ad20f7414c853e98ab0f2c2348c5481d3118c5fb802b01d20fca74bc11705a51d063a085691d2b14f416a40c7818e032429f4e9389f6160c2cc498f8a9a263a748c4610b313a3e19280aa9d1b13ec2c184611821062e185818b05613a2e3f4843112713a267458e890862108c3f24e8b92de1f74215892e9d1324d421387d292d73a2c7448431084e24ca498c931085e10cc3d3493190a610d43d4492b925610bc2128930925724ac214896a898f15942634e8b92da1f6c215892c9d131f4421187e29aa7354c1524e878b4a3a0a742c5a50f8d3a0e44282e10f713a0608d841e9cff11b42394e7d88aa11b273dc553131939e643981df116939de23c84e09ceb085c739cd63042139c60df830b066939be35e857a9cdb3984158480186ae2002302c46b0c09101e1e5840690030d5449347c390022fea3dac7c311020b843da4e579cae0a926e8c1df1ba23582735c377098939a61ea8e249ccf159429f8da9890e36a2732c4890406132a731c323065939860f081ed0055062e354818b056531662b48c589b6b0d5c6e18db48d3f1a7c7284b7f850e0b7c5bf4e5f83be2192203c55d080d39766bd83e89cb738fc30c425384a60aa272ccc6b1b69101e08484069aff03742188d7e9caf361c6b04407880e110a72acd9107d1394e2318ce69ca311e42714ca983be091c65482aa8cfb186c2ec44078cfa101a727c4d31a9d39360ef8df698df31bc24e4e4b850e0f246bf4e4986a235f2723c04101fd391606e8d7c9c8715641e386ae9c830f6c29f4e3f987a110a0f9c0f303e60ad238ac0dd0e2938f61a88c28999f333c33f4e3b88fa129271cc4fd19a938de27e84a89c6b19643324e3381ba1f42718c3c917f538be01f82128b9707c4254441b829a106a17ecc0d09910a763e985a50fa10a6e2a585510a9a23e20d9c2fd05fe01e414d829d0055065603b80750329038607085cb0365363e2a18d8e9c5b0cfc1d44e2b8a86161c14d84830a7d0ec61cf83b09c530b8c6d24e278ace082423e84c69c4b30342654e238b0e00ac14d8daa8cfb19bc33e4e218082022a68cc4ff1a31387e0418c369a83116c6a04e1d8ace122429f4e1b98260bf413882328f870b7c17187c29c1b187434382a91c1a126a61bc28701b20b7461b81869c3316944034e1788b60f4c1f88d351c2b0cfc709c04906c5384624181e309451da627e87689c1f159429f4e0d869e035c1fb4e0b8ace36aa704c45b07a6381e025804707ed2ffe27e8bfe9c0b0d5c7004de79bce201a698c3571a61380e06d87b89afb35f41f546998d32191a700c0df1b9e35826e1cdc30d2137fe0d68dfd8b2a0cd26fdc89b0b4a22626fcc2870ab616ba6fbc287054937d62b382d89be70f643a04dcd8ace373238acd7d0e2937c62ba84969bdf0ed43b1849a9bdb010c0454deb838211ca6f4c28705be0a926f3c5a5100937961e383e69bc72ffc1d44de188f614142704ddf8a06144a6eec0830769376e2d288b09bb3077c04182469baf188c1544dd5850e0aa26e9c305052a0c8c17e4a9f953e) (ReplayFast.packedGroup 6 0x56c03081ad1dea1e5a0b3c5810f41058e030845f035a00cc239804900fa151403d8c07067e38b42c2844d017604a4368836309f22a746938c1101f200941998c2d19863b72094c1ad015e021c076815a817b00d402f408788be06b4019847307da012403080af01da151402b80c3010e06e42f885ef0c8a323c2df8c71017a01ec603833f156638b4235848d19a63a7429f82d1066502f6199845f18e211cc0618cf100ae0fb40248545066a0c44186830f060a03e413d8415017a336c193827904ea334c09383fb0056074466b813d0252286a09ec035197628c40424129942a28846b28a18817b157c08b8436810f06b423980c3024a0474235811b0ad2012403e8c9d010e02ec6ba80f881770c440c9408780ae01dc0bb8171060a1f64191829503b21ae40b34033815e03b40d6815d010e00cc09e843b025100ce05780ed00c201f40cb808707c602ec01981ad02ba06e42f885cd017a19cc21d89e8806702bc043803300c204e404fc6c70371021e0d680af01da057403e819700c2021c04f802f02c606b421d867315f22bc40a281990361058e0cd812d0361027e21d89e513b204c43cb4087835a01f40cb867315fe369c0d680af01da057403e819700c201b404f8199036a17c42f785ed0bb616fc2fa89e1005e021c042823b009a066422f843b07e634d459c8af7069605140b180bf166e1e6c173839d073616b431f81c3043a096c1188b248beb02bc03080ed15fe06b40ae807d032e19d421d85f48ceb02bc0768aff013e06640578061005e0e1c07681ad02ba10ec5f78af88beb27944ec813108021e6221dcaff08be0fcc1eb811c869b06b4140c45f08e5027e6d3843a80c306b40bc817d0302018404f8aff1b4e0a043398b07070e2c12140c09f035a02bc076817902fa060433989da813f06b404f83050669027e22f8061015e03b40bc817d0cea06b4239804902061c4c186830f050233c406180f9024a027c1a6441583b230b213dc2d1082a2bb204fc17d015e00bc2fa8387170e017c2dc85bb0be6185c0db809f04f608fc1218b8104962dc22fac02f02fa02bc5c4805f0b7216ec2f98617036e027c13d823f04862e141258b72850305e4081804902fa02bc0d6815b0cee03e40128c2d050200bc2fa8b89170a08fc12e86be8beb19dc1c88b4b005e02bc3638cfc850302bc4f48a0b140227fc67e89fb04ba0a042fa434d869a281a33bcc91141604b45a34675835a0cca339c45f08e62fe41f9443b960a276c1c38b06869b0d341c3838514190d365058389173d01866ff845f0f9a01240bc80af01da151454e8103193a349c1a68060886f0c9c5ac8cda869b05f40bc812501f2030c6488b9880c310ec22f80af01da05f40d687cd02f2151454e8103193a30442cc83e30ce6337c2dc85f30cea06dc0ce8061086e0fec5c5845f08e605e408183ed009215143d380e502b6015c66982cb05a211b45ac86b90a7e00ac246834c80c305f403046738876117c05780ed02fa1f340bc8545153a040c5058577140510ee22f80af01da05f43e681790a8a2a740818c9d1a4e30442cc83e319460494030843b0cee19cc33a86170be216e40db809f033a337c5028a0104f627ee11f824313fe34444fd4061815e282c01780610b7216ec2f98617036e027c0ce8b9b171209ec11f8243170a34445b94cdf805e0182651c04902fa05e407c80c317321e9c648c145026227a25ccc0af14162d1c017819b025a32440db47cd973236ca3d3c7cd01061e9a5ccc1ad015e03b40ae8aff030205f40bc807d08be0f5c2398bf913b62c1c017814500c216e42f98cfd023a36125bdc4ff10ae020c4934b7781061eb25a0c01716812c3614582ec827704ec0d6813f161a174a5acc6d908d92d5e025802b06b63bca5a9c2cd066503860e3823d194502ee05d80e09683009c1b141278052009c5a040e18336049c0c0803301c12d0614f86b88873049c0978a6a81db06b465c80ed1aa20c441828cf50206055a076c45f035a32e40928b41033206dc2fa86170be219cc5bb8d29029e0fec07683e3024a015419985b516ae10e45ac8b4316a52d5e5ae8b57168709741414b41835a117c65c8b771a52053c1fd812501da01541f18b47168a0ccc5a185b51682097414186130ce610e62bb843896ef117c0d6847300aa0ccc5bb810d87a611b2076c45f035a32e40828157033611cc02a81b70be217b42e8810d02220fec19983ed01da2ddc03b8e8f02052dde73e807b180e330c5bb410d88be32e4082815707da03b4239805505720cd4199830f060a157c0818ee11986096c13a810d180e2dde77e8e16821b013c22a846d07f6043405f8b771a062dec15f8b9896ef337c5bb4c198196047201dc03b18313c1601d80fe9e070d141bf4f019a0e0dc477fc00d002216a277ec4fd0a253b7627c8edc9df72aec10745ff89fe17fa08fc0c3023d3be61828e8f06593bde06f8b0a9dd7045c0ad4715850e0b7c38a485b9dd6216a0ddc1bb1deb0c4419a4ef3809607d2778c20701553bbe06b8db29ddb121c1bb84ca9dd7169442e434d8a7211541a683a899c30c346704ee9861a07bc6704ee79c72144c251847f0a1e09dc1084ee587ba107a771cbf50421310662084429dc301540554edf80f209bc05541db846a08c40ed84ec984706a46114edd88fe13ba6d6c45b1b59)))) (q (q (ReplayFast.packedGroup 6 0x4a42a181a50abe0c1427e83fd953a11c419a41a580ea01e46bc4129814e008409481a507fa082c3ca8075002a01e40108307042207d427f830904a90ff62c083a313a21b8439880a700ea01e403b8da306520d94183820d0e46093c16e870b006a2ecc5dd823f15550e8e4e880a706520e861828d5086cb14c46de430394c6124c537426588b211520d2cc510ef201e40d281b111121e0a0d2c78b0f1e029c00a8079004201dc6e98d770e7a1c2c11181a5006a07d409887830a1e14145dc41a582520c346ba815318a504a609481a504ca04a416684d318a21d3a166cc510ef109966288782825306942b18129059a12c413242cd814e01e403b82cd0a1e0b2429d8da313a10b360538021041628bc256826598761e0a094c52d0a62029c010820b00f201dc6d1830302520b24132872e859301ec03c8caa84cb1dfc3c6873909620c7c51341299ad6029c010820b00f21374287812904ca0b24258872d0f0e0c7c39b42c99446137c51742659466137c5254129814e0084105807b149227d4515812905821cb20d2c0a700f201dc48081a50a62159c6d141a586ca0b340d281051202158c053807900ee099429c853b0842368c628848500f61dbc3c58765080629641cf875884cb0d9416681a5020a24042b180a7002a008426582650a7a0b2421083291aee0c1c663803503ea1d942018a1c84cb01e42658901014e01dc13243659202029c03d807900ee116422a852f0a7214f426582658412368a0d2c4ab0ac601ec03a8023002a069413289cb13ea0b3421e86d907420d944f943a186760ee41c083af0c860dc2166c26508da27642b28b4d074509964808023002a099420682cd13b21dbc1d0864f07471d7c3bc8563004600541b3875906ae1d3c1c28a508743164c22f87170fb21e2a166c07713bd099603d801f00ee048c23682cd08b23abc72041a5920201ec03c8077034a27fc51b89ed147610fc1fe41a5920201ec03a807707420ff40d289d3139a10fc4eb41a59202158c053807b003e01e403b83a3141229641df81a5083212ac03d806b05720b345158265014a02c452043a392020e8c1fec0a700f6007c03c807707fa368c091857d0a7a115c3b743fd80f601dc2b382cd1c8214e422b8c3b0edd0e8e2558563014e007c03c807707fa191c63483a30833368c091853d0a6210621fec33b077212ac00f837507f632bc09143a385720b3440e89fd087e28b21d0c56313f201ec4fa833b00ee27a41df843f00ea272c25583fd07460e841d78cc70ec227ca1fec3bf0ca219141ba83fd13ed27662be846c920327442b3890093a3274454d855e93a301e403b88fe92030824265853b05a923fe18282fe860f01e403b83071a651f663af877900f6008c00a875906ce0d5c1cf8a4e8ac7290c2b18cc700ee281c03a89d1003e00543ec8595120223fc376876f0de61b640be817f1422365c4f0490180ee281c03a89d100f2304c14a828f0e621c8c37682dd0de61b840be81c1142123fe39e81610dda1bca3ecc563198e1c5c3c5807b14a61de43ac87610e9e0d4c52645638fb2158c459c7791113134c3a74761804600543ac8367073e1b643b745639876029c01087610ac6143c1058a57095e28a23ecc5810f051ca618687288f9b01e403d8cca8f4f0c4c0f382508f3f169444a479b8b4a36923ccc2cd1ce91e5e29485910b1e01e403a8bb504aa157a3cacd770abd1e4e2d289788ec70edc3b1849c8eb7147415246d38b4a24ba368cc6b09291b1e0fb82128d7f11dc6fc46b58b1e144a33bc5410a8a151c49688930ceb037c40c46738f6e077c3f546159042037440245f5840a085a2f8c50d015517be28685128bdb0a2411182f08b9b151418b8cea8b7f006463345ad83d6140425145a79d8200aa220c83f1112088c459443b87a215a408b841e811f15142c2845b0b3100e601c808e886f010c047441595fe117c1cec04907e10e6e18f828b05d509ee1e58440836312145de40878362021c0bf8b6a84d3142467c4177857605da0dcc0790ea506c60c0808682ef09a40fe41638a5e3a5204dc3c10135050e11188ff073e240209ec273047104c61048210825b0d4c24a412982522f2c2568bcc825312c42578bf081db03b40bf817b155103b654a818116dd02f6606802301560c9c19940af960605f45884087954a05ec54840358ef21c2c0ef8722806702bc0768087006a00ca042c02f0d6901862f98614806b00d40308131025e2912030c03513e2051c4fb4035828a050c0968b60806732740d680af01da01840198087037217c42f785bf02c605dc094827b1bfe151422f85ed191e2a7408180350092035c6938c11010a056c3ca87910f260a240d882a9181618643cf862d0446343c6538a39146a0e1451e40859bfe117c2a28c111a4e06b405780ed0066021c13d8a9d0092056c19980f9004a30b201aca9d006a021411d8cbb00da0e6c05e813d1402290451f818d017e0cec2d38a2487372d744f7838716b50d2e0118362836301f43ad81b1143e0e1c5e2427b835a3bd210ec5a50fd906c61c28391142e28fa094c1ad08be00cc23983ed00fa151402d833d06f230146d3846b02521bb40d880ba8253151464e833d00660de41f68c05009201841b1847d0a7e031c02d812901f21b4c14941b1809203147118c5a82ef02bc04381ad01da) (q (ReplayFast.packedGroup 6 0x4445328a79005e3bc2088c00b14c230342098a5d03360fec1bd84ab00aa071c53d850714f229b401782c10156044413985d514ce31a440e41c78016298452e819b05a1051e0a38a7482ef02dc05a8a61001627220a8c2bd14d5003e02d802f015616d412d827514ce299453481c9001e07ec300863d199a137c3778a72812f29bc19b8380801729a404b800b041a298c0ff8a6d04c229e4017805501563b7c1028a670c2208f40e38a5f04fa180c114409794f2002c02a802f015629a412d8edf14ce2974106809714c618a411e861304f9025e00581ff14da29e453582bd14ea04dc172400b94ea002c53c802f00aa025c3a98a66812f299453c809714e212c4005817714de0e2c0178055015609e45368a69098605440858a5d0c0219246dc83fb0242306415c85fb14bd054616085610c0219242008db8812f025c52e81511ce5025e53c817714de0e2c04b8d6318060c0c00d837b1c761f3c09b8a6a812f299404b800a82ef002c65c8a65012f025c53384c314d1002e5328a79005e01544da89b314f612bc0bb803f14ea32e4092815114ba29ac15f800b04d60e142fe8a71181e30146d3833d0aca0bf41fd85390a76043c05c8daa801729d453c8a6514f612bc005417794f2299453d84af14de29d41c5800b94d229ac2bc84db0d2e31e40bb800b046a29b2261c1c904be29e4092815114ba29ac15f81f90bfa18ac17241ff84ea01540feca79005e02aa089ccc90221025e02a81b8801f00bc2578cc314f5002e04b8055021607f45338a6b057616d45364009834e013c16080090b8a3234649800f03fd0026004800b02250e1e53d83c1077a29c453981b11b7d000e0018a6a85a30fec168826b05eb12bc53c42d18bfa303c165811084d709ac0fe82cb857e29aa133c07104ce171208ac057024a0ae408a89c914ea0b2c53883b907820e1c5398a7b14ca01ec26c42cb80ae045c08a89c90132049415c82cb1e061b341bf8a7314de008c53c83bd0b9e02ac53d85b304ee09cc63c8a650ac2299a165c057022a29d44e48099024a0ae41688a7b077a0b2c53942d1895606e42618a6714ca29e440e83910d090b2e02e8117059629dc237815c85970efc6628a70822b045c4da89b302a2045453682cb05a21a6453883c105ea09e453d4699869230321c3c09901460e1c1dc83c114e629ec03d80ab04e6299c0e481f90d0b31b4032411594c2045c08a8057024a0ae405080bd14e20ee41df83c114e629dc53d807b015609dc1398a6514ce29a40e486b70bf605e41798a5e8c8b12c453c4641880229d226cc277015509fe11e827e870312b453783030702355c34c84d88b6f01c46ca401194f216dc53c84b3078229d4535857909b61a5c3208c7900210dc625983c10c8a324c008c37100222af22dbc38514e9141e02a844999860be60178a7885eb0ee4539807b1dc108d6017825f046a00140e48a6704e23b842db89c8846b12bc12f8c1503f5070e257825f038601c4037800b14ce297c60b81fb05f209c411d8601046a18f426e85068387097c02885a90b8e2f8463081c303921a14531823b14ce141c1258d55185a137417a8e1a800312bc00084488ddf016c257825f0b6a299c08586010c7a141c26e8dbe8003000400586ee8e2f29746ae8cb28c8f191c2dd8cb51aad1bee1c38a748db312cc19b83c106e91b166928c9e85630ac4629804701f5050627f87a6826b04d40a0814515e51aae3558241047a2a0a355ca7f047e2d42328c13f0fb9105e20b853e8c87190c32887f901ba1fda328c0d901b620f2321c7a90f22037c3d245d3816e32922e0c041020116ae0248100889309ac2e04173889205ca09fcba31c06201a09dc351166504ae09f85d30276277409589ea805f16ac017807500f215d42b98acc8b5700bc6bb8d8a8ac715445bf419588c606522afc0a70a1d132e1e3842507cd124e1e480db07cd1036111807b00ea01e403b8083157e2a3c1cf81610e710dbe2d2877c860f01d403c86c48253090411f8b1a805f00bc01186ab005e04a46bb870b0eb201e40d8878b00ea01dc37686f301060c1c39e8223151e05841b7876e860f1d6437686f3010601e40d8878b0046007c00a8307060a0dbc3b7839f1aa2103407c8aff1819103639186f300f601d400f80150ebe040406f8a7286df008c03b89df181904a6017802306f500be017836f18a23ba409488b30f050dbe083802e867714c429d84c4825304a402e802f017e041e18386fb0abd02fe1048216805f04a402e802f1aee02fc0948d7700ba029c00a8021043207d43e6840c817f0054010856704122d5476d40ad81060eda042c62d169d00be1d1802e80d70c3c182855e805f04a424987230e62013403d807500d6007c00a86e102360b7404286f301f203640568af5165629ac59680bf005d02160bc812909261c8c39886e105ba007c08d805d014e01d403c8021042e082c255810717aa2f6c569825d047e0212083c12909261c8c37082dd00f601d40838b5f161e2a12083c7230dc20b7402e807b00ea04d45f140ad809a01ec03a806b00ee2d145c88a91171e041c017c109067602b4017838906de16aa249c0a700f201dc6288c3b13a214c46d14457954e2bf2210caa116ce05fc58441a589fa3b9a094c1290f9a069420cc0a7081b143c77e41a5834a04a423e8dcc834b) (ReplayFast.packedGroup 6 0x2e53c806114f600bc02a80ab0016298c04b8a65014709d4199409794f2096c0bb800b14c212bc0e281fb182e324c11e861314ce1acc1388a6c80c329e40178055015609dc108800b14c229e40178055015609e4536819d04ee29941398a670392096c0068d6314d6049415d8cd903f21adc52f85fd02f218ec051816e802305dc53c802f0016298402a800d14e2033c0088a7b015609dc139827914ca299c53680710392042c0ce8b010bfa0ee41df85f314e629dc0da817905e6297c66c8a6a802329c453c800b14c2098c0088097197204940888a77033e032c03080b88023083400840cf94f200bc02a84b1095a08b453240cb82ee0a0a05cc177036d02d60058a61033e29dc0a3811081470b9c190409994ba069c38b409588fe129a00ec0590b76185c01780ab04ee29a40e18a7a8007272404c80a10146007402c800314c9007617c8a6914c22724055827704f229943538a6c801b009c0708a71003a297c00683bf077229dc539844d074d013e32280ca801b08a4067804f14ca0384538809514ba08d400680b5017229ec259800914da09c4533810b0c0219246b286d914e6301c53740b9819e013c532809514ba08d405c827904e629b453381a7058232da006c0cf009e29940068a77003a297c04a8a5d046a02e42268a7300e602d40878a7b04f229b40d38cb0821f02d400e8a5f001a29dc2268a73087a033c0278a6501c229c404a8a5d046a12cc0048d6714da137c1388a66809f003453b822904de299c13b8a7b00e208d45348177012a2974027827514da069c2e48653022602e40878a6118fa0662089c01d14be0384538843d089a1ab4539410f812a29740708a710c82002c4e4822914d205dc04a8a5d04ea29b40d3826f14ce01c411a810e819f038453880950c822972006c11314ca071c05a8a6d01c229c405c809514ba033c61185d70c9217440898a650352100c00e8a5f01a2013c11a8025191a099c0068a6706ea09bc2558151041629ec69685a10ecd044e0898a6882a3007452f8027004a01c40398a6702a229ca0ccc4391901044e04a8a5d035203845388403022627240058a6117e629e20b2c4b30195044e0bb809514ba06a40708a710806007452f8235004e009406584b314f6044c038807314ce29cc139815189d608e40b683ac8227025452e8235035203845388403021f02e46ae8c808197341c77f8374803b29a41148177021e29ec00e8a65012a057c7488a5d034203845388235017209e41398a6d14ce0b0417480cb033605941df843d14ee3b94236410f803a299404a8a5d03420384538823509660f041148a6902ee043c160811314d9043e0708a710782025452e81a1046a01bc00e8a650966029200ec0b5003a025452e810f04ea29b40a8819a821f01bc04a8a5d034208d4087801d01c229c405c802504160ae40cc401d81c229c400e801f078208b626c8a7a838f09d4114419b81c229c404a8a5d00de068405c823503331904646410f812a03840af810f04ee08a2087ce910676131429c80d481c3043c0708a65040e08a2070c09514ba0b2c070411384e229a453381770b6d043e013837a81c3025452e8235004e005c606837b07f612ac07089c9001608a45308c030336081c092811314c903865348177004e303404a8a751aba038460785b918c629e2070c09514ba02e41fd8d5d021d033e04a815114b903366ae80648197177464981c9058207e204ac2350172009c4da89b3019603340678a5f00de08a404a80e114f609e4139827714d229b45338a6502ee0ba40288261033229c413e8a77038e29cc38d83bb18ed066611480e114f609dc532819904e6299c0e482350c8a07ea0ccc22901c229ec13b8a6500a2032c52f827914da09cc53382e9039229a40bb809500de08d405c80270bf2324c63f85db0b8a08b40b283b909ba0662130c22901c229ec13b8a6504e6299c0e48a6902ee09e453680cb14be033c0668235136a26cc25584b914e20af42ef81fa81c303845344199887a0eb453940e18332299407089c9009a032c52f822902ee02540378235040e09842e38617038705dc64540e18196297c114819914ca09d4536826f14ce0ba40bb80e1041a298a0ccc0950452032c52f806f046a066453b83c305ea05dc2db8a6704e209ac5364199804e06641e08cef14e106660288177012a032c52f806f046a171c30b819914da070c4e4800b0d6629820e1c09500a2032c52f806f046a17140138cef14e21bec1b8419982ee070c53c40958452032c52f8235003a007c04a80a10332068c5308a6d1986002c13a8a7b1392299415f8a7105a31bec04d42bf801e29e205ac2bf139202d453442bf8016298405b8a68857b068c11a80b9004e072417485b7021605941dc85f9087a29cc63f83ad09ba08b20e3c37f038e105a13ec41306fd09ae6d08a6a84c3033406583c307820ef453b8a7114e6307c7814235803e096c00e80aa8453007400f80aa83ff12ec75d41c789d20ea2088ca75017a29c40058a6100aa29e40178385015629a405b811104ee09cc5328a670962042c64986131685044653c8a7114f612b45348055005e02ac0888edf041a081c533824f14c608f442a411194e229ec008c01114c902f60888027001601540e38a5d082602f409141c78222006c601800b020a055a088c05506f6))) (q (ReplayFast.packedGroup 6 0x98e0e0815c8133159404c403b829e00ea130c5651dd908d62b6823484bf13fc6c1425d89f2337212dc4f704d1093e1e884148483117c1fc423f862a0ad211cc4f70905062e147818a846b152c4c7422d852e3872114c33d068e0fda10ac047189d07f607c80fd009235020d5c47709a210940d541fb867a0d8a0fcc4ff0b9907a618c8c46835706ac61341d58516311a0e4c19f1a89071e45d8581117107160488000838713fc60841b998ea1da20dbc45f1bd506d62a28d4683572da433241a981be0faa0d3c4971b0e066209ec259049e0c2409e41a189fe07ac71c8dbb0c72371a0cfc41b08e5066e20f80c31d01066614482a882ef083c0b2c2750415056619182951a45025627c809482a30a2c358414783be1a2c30d875b092d048e1a780d71ba1046e10484c103fe075414f411580b2123c618801901f1044e23b85590a4104461448d5281e713445be40e781e6039c6d4410f81be2b0a085c0c91a29038610283271d2d033e2718d6905d5033631c8ead05f5032e18784ff011d0236020808c817b036416e814b0cfa2c2a02dc05b0af502e627f81e8816b0f441ea8ebc814b160c69f40a18a1232b204bc50b015502161ab849480c70c34670804718a5018618b819080b7016c2a7854d0aa2152c2a48771130e23bc4cd877300c21fa408b820917fa107c62c83771d3a019c04b820e80c3152c03188ab05c6152c03188ab010a265c2a789871272135c03080a103be344c43540a18a321454381849880c7152c2a888ef19c2152c2a487710a9e261c2a888ef0a9a266c3b9828d013208247618e6080c30d54030806281370f6c1bb841e8133121c7354097808e00f40ac40858a961544477854d1c4e266a032c28d18b101861e8897280b7153c2a685510a9614642a48771130e23bc4cd877300b622ac284899f00ca150c23e8e390ed2077402580610412001c0f18eed10d600ac74e81191d460a9416b85870c320c64042891480c315c403040658a9622ac2a6899b0aa223bc2a78987132e019417187e91aa208241088217061e31640e7803d03e901962a5806509ae24e2032c54b0a9a266c2a888ef0a321c1c0ee813080c70d3c1aa8d4512e501862a5854d1336154447782090ee6153c4c387710a9211f477680611d3a07c410a803f094901862a5854f130e24e42a888ef18b21fa4171805f886a2fa202dc54b0a9a266c2a888ef0ee6153c4c387710a920a3410482d91dda0464730821080b3009c00d80f8800b00145678ab5047a2b1202bc59506590156297853d05ad014e2a18b8c80a30c4468f404f86220c140b7404d873e333c13d40318512077c2f682230e3205fc154401d81be2d8c1f540118a8e3a82007c4d70939003627d822f09e5002e18585870a8a33aa004c53b0a5a0b52003c50103d63352002c00517a209045df4005848608fc5db4003861a314a000c005000629c402d8a69003a299412f800b139205dc026800114f200bc055827314ce01c400385c50b6e323c2558cfb180a29ba003c001000629c402d8a79005e02ac13c8006800329e40008a7314f6000c538800514d20074532825f001627240bb804d001e183c003ca6d0356067453b846f14c100060018a711a7a12ac00e800314e229a453d800714da0014532825f001627240bb8cc507f6002452e841314ea29dc0d58a7907220002003c00314e20afc002c00314e2016c534801d14ca097c00589c902ee001404c8d5d14da16d45338007001a29ec6028a6f0062017c2d98a7918f212bc085400d800629c402d800714d20074532825f02ee002c4e48005013229b42da8386800f29a400e8a6504be05dc00589c9000a0264536800314e2016c2244005800629c402d800b139229a400e8a65001a26d44d980050236047415c840f082629d453b83c3077629ec5398a7905f20d14641839104e6299c2b08c790b66018c67d802d14de3a747058c04800b000c538805b00162724534801d14ca05dc0068125022a048c2098a7514ee0f0c1dd8a7b14e629e417c8c830722019466882730b6629b45338c790ac20aec5354003801a001c0508003000a0fec08e81150245001e00e8a650c8a29a412f800b139205dc02840058006015c00383b9000a29ca003ca69003a299412f8177009d001600589c919061bec534801d14ca097c00589c902ee026c53d8a7904e612c4533810b0c0231e432485b306e6001c031400394d20074532825f001627240bb8a5d000a12ac0298a7b14f200441df8a7708de000a029c00b139229a400e8a6504be05dc168400594ba29a400e8a6504be002c4e48177009a014c53d84b3078205943c085a9014a18fc002810917d9014e534801d14ca002c4e4817714f212c41c4805314ce042c63c85b30199014e3a481b8803b01541378a6704ee29ec53481770016272453c801d14c6329402984dd09be184c5398c8f1c5a33ec537401d94d2015453c801d0016272413b8a7b02ee081c69e8a7119160e2430b8646803b072c534800b139201541378a6704ee29ec0538059001a29cc26f801d19f629bc025802b067a0d0c53884f5071212b4103893e80ab01640fe405384ba09fa028c6fb00a500461c48052801729a453c802f00aa05dc00880ab04b6018453d800b041a358c5328a6b024a014425780b5017a322c53b86130c2e0f0c6498d050b8d) (q (ReplayFast.packedGroup 6 0x24cc23483cb1885044e57f82b501ae0cba008c81905160c7c496814b126e004444983c10226215c26782a90c3218b42958c8502be086c11189df128a06c417941138022224c08982dd172a07043e84113829624dc22c830f0b0a13fc2cc85250a46149c008889305160c7c2ab8ef70c32188c36586250c5a0b0c2958c8503ee057c10d89df08a211542ff893308ca0e640ee83c70226168c20e89410a0610e44a24011829624dc22c85850a8e0c346938011014a2dec400892710ae2514111839b0c6619641db414b8516155c0b083c90a5618c431a868d0d0211dc23c8d091282104c4a241438792397465040bd817a16a416f82e10b4a22546cc87d2817b169405e410587a2117c0e48afe817b16a42fb8905020a1514482828b1036117c05e814b0632054449a83d115fe16dc15a826f01ae067c49c846519320cbc2f285e10c3a30f43168ac7088a0bc444a830d0022029442c8143128d05460a58319103624f4482842d0fa606dc0e080f10b6a11946cd8895127221640b083cb1cb639320a5c81b120a052c20289348297206c482842d05761f4a05ec81b120a0b1418c80bd15fe16dc15a80d7065e179430e8ac702a102f61628319120a0c7418d881b127a24d405e8939019616d469a8d410fa6035c08f8049058e04242ec814b0066022c54440bd903624140b080bd0fa606dc0698b92858f186c67f81519ada225205ec109051615440b083cb080e119c0a886270cda1af416384090af612c47808d6d035e02f444a4151851618bc33d815105e2111c23a847904360e646558946858b206c48282c5080b2bfc2db82b501ae2c3431a85e9065f060c0198186858b241440d8935058a0aee0db85b508ca24e40b083cb05750b1649a87d3021204845b04105925e206c49e8105086610943e98935038224a41ab82c506320cbc6cd889510b2037c2b98d70858b16dc0e08b0d0c62187477b8d751129041640d892f020a0c646b68895003a0d5c49441d583820cca082c92f0516206c2a885b90c4e1af416282c30af604140fb84d1128616ec3e981d5080a24d449c8565062b11ac18a45bb83823544199830f042202441258acd10b116e63178661161a16dc49a8dc1125116de0af816113be24e22dac45b07a606dc0698e1708a916ce0ee8d0b0e520e6413545ab88d637aa2d4c5a511a1169e2d2893c887310e467c42eb85d60ea22d0c161186d14861118520883b0a9430f86a1083a344a2bcc399076515c623c86310c661a1c30486a109361c641d784e68ac30364172454b850e03ca2a4c5451db114861cf83cb02c235242234507878a3bba27ac7c31b0113ce0b08e5a89d70f4426544e988ae0fca26fc8930f6210b444744db824e0d8a26cc7850c61133e2678892816b14e405a44cf83be215a1c0ced707010d1e76b834686e33b5c1b8434b9dae0d2a190ced706410e1676b838485ab3b5c16a42159dae0852077ced701dd042e76b810a899b3b5c6d444cb9dae399a073ced701cd025e76b809689873b5c64144c19dae3a9a25fced71a3512ee76b8b5689733b5c2f844af9dae3be211fced7047d12b676b8ab2894f3b5c74740e99dae03a2149ced70525129676b8e9c89333b5c38f44959dae36aa246ced70b69121e76b8d5e89073b5c66140ab9dae02aa015ced70055115e76b8bf688a70a3c766444d878e156423b86ae8893199c2654439998a133a179c9271266250440c855908ee0bca210ccc108a510762818e76883734c4737429581be0b7c14a441783be037c62486650cd21a3c31182a9055614746f8441585c60b7c3dd44138732096a207c49301b63112202c161092634845864403873e1cca176c31905d91006045872700820fda021c08b0e4e010c04a43eb925a200449d43e1873237721efced7097d0f0633a892c877f3b5c736432f861a070419743bb8866036c0b943b9810609221c9c45b1a5d004627f801080631a24349862d0c1a188c01840f181e21bdc29e8db28717118c1fc438781b6132a1c2c5430b0e38ac5c143818a8a031c1f682148303115c210818102f62a2a1bac08300010dce0d480df04f5099e2a7826686e3283c2d3434b81de0fd21a3c3e107be00aa026c46900990d165d88bad09662e82064c0c91b6d0cee6db85ab094d0cde492894b06aa256a190c48b091a03ba17dc30505f50c561ec841c862713dc289430386060c4c3e284250f810c4e213843311d10c0e3df88dd085a2392094c12900010bf642182e30f5d0be6425884105ba1eb217ac31303ce0ada0b9c3571b860212069c0d3020605cc1f942f381be0f1c1ab8e5485d701643aa42e98b2a144a09ec59502790b9e096847718d504b626984770259079626986910c9a0e4a09ec1eb1b76144c18b859503d62f240f2813c85af0f4416b42e58d86328216bc3f1180a10ea16ac3d11a5210ec077833d07e10b4600a834a859707ac71b851303ca36ec09ecd01027904fe09f86511046036445042c1804e006c08040d58232035215fc37b09990af60b083c90577310458642b9911a205c06f890e856b0f446a2429f9036135c418429596c6312213fc27f0c2a036c06c889e84ff1f6c3d080df0f6d09be1378afe84fb0fac6bd819884f735ec154427986a20072137c9df08d633ca135c16f08a909a61e584690809099e2a8854b11d503be07280ef0055) (ReplayFast.packedGroup 6 0x25d2198c4ff09aa135c16588ac850713fc165842f09aa135c21c88f105be0a1c14141ed89fe0b2a00ec013003a07b420384d1053e0c2e009846683db15cc26a84d7003a004c0f6829f115907b626a84d7003a004c0f684610b0e0c2c6c785a5134907b60f684d509ae0074009829f12e907b626a801d002610e40f682df050e0a0c14fc4fd0a86161c017830518120a5625383308507135426b882d01be35f413cc351066d07b6406884901be0e8407e88d501220dd200ec01d087202f400981ed038e224441d887d110e088c23d84fd0516144c28180cf063e22520f6c1ed087200740d980bc83db0074369801d087202f40098efd0122169442c8ead103624a40ea80df0106046a00ec573003a135400985a5116d007600e818b802616940d9804d89ae104a00ec013009a135426b801d12ea1624485881f12f63bf41118c0112960244224401d8b4a0a1c16f81ed09fa131c13c883505be00740c5829506a2255c227895084f3204c48380df1c9107b6416891704f2256a026c4d50872230c470880d0512037c46a83510aea35f2009c013000e004c0f6804d04df10e427f80bd04930c24110c5870369087e1ce8d3480270d1c00941af86e6101469a40c195fe016415d40138ae610e40f680bd1ce2013421c81ed017a004c078828f060a35b42e38486802707b40268439017a16a42a2845f153a16942ba8093127a206c42c875104de251c494829f050e39340ef847901061f4c72b861f0c42158c61b80d906b20ce430485e9018232a40c48249043e08840d782830c2e004a2d4c4390b5113ae19480508893020c56041ed83da13fc18d43fd8a8a13aa1f2cabb04310ece0778d2886e705b417541ed83da0d1e27e831a83ef088c0418abe83372bfc15d8377033507b62fb804d005e07b407881f683db15cc2ba85a509ae013421c826f106223d443889a712be0bc414f81ed19fe30dc30f815f0cb20bac4cb839f07650bae22f83d305d6115214fc5b5074231940488acc83ef171c055411b81fa0002087c351021d038e74f8196809b01343698573009a038c71c81ef0ed207741a781b30b4a15d440d810f11290136071800701c613f42a183fd01c61da421c8e39053e38b40f7834f036607dc08d804d0b4a22844b789831046218c4878973129e0a1c290404d91be234c47388e3009a237208dcefd1c7207bc27e8e110ed2012c01781b30a8610e42c28347184a046c22441f781c610e40fb429f81c6001c07184fd0a860ff4217829f01c638e40ee8769069e06cc27e843903de38b46128341099e16dc2d2857506e60f9433286690cb2188c6fb889b100e16e605688428b6f16944758885118e204414480e6899f116413544499c721da40258c2504d6165c1b0833d09921434238832906610a7e07184fd0a860a7c1fec30507f90a7e0718e39087207bc0fbc5651c721da4025854306c23274093418b9d92037c224862081c715cc26785b70b4e038c21c830d1aa235b46ba85c70652062c05240e38b6e038c14f85a50872262c0fb826f03da1c5447a429f874216dc0dd85a50aea07dc14f826f12be09e448d45b789ae10e405e85b7005e129c6b645b789ae16dc2d281f70b7222522dbc43909ae0e8405e40e3899e10e401785b70b8a16940fb81ed0866173c47a82e101c621c44d3891b044635b46328bd68b9f10e401784d701c602f22e4c3290b8f081c73a45c59b3216de2d285730b6d16ee1a8895e8b7307b406e857309ae251c42c81df1b6a24a22dbc26f0b6a16e44d38871087223d416f85b718ca364c48d45b98872135c05e85b7805e129a2dac02f065a12e4174458990a6135442f422d88fa2d5419e8e24842b0f442a1802f08fa08b474c8214858f0f742d94215858e38ec10a820904c10b1e1ad82c683e307c40f1802a8a5b115c29244a18752113a10ac543005e12842c4859304290b1e23e835d058d14960778db28a3f005c1ae852517ca150c01784a10a7214cc296821486e70f241e388a30a3e0f241e38373104916ce2b48ec68a4b00bc25484a306ba12fa279ca45165e04e45d244cf805e132e68984831535120624082be898311642cc44b1860a398a21cc02f0872121619380aa88131024233c5a50825111e01780aa887300bc1e081d5015609dc73a441d8812169a209c93d09aa2692204c4d109ae101e2d28942880b0b1407c43c180ae144a0edc1db09e10e761e9845b065f09ac0628454863b077c321431b805e0bce2f780aa85e320c4438808312bd0b1e2a28457098101060208258858b0e741f942c38b26144a15dc24f06c60ad210ac21507ed0ace0258e2e84f710d449a426f912a135c45841f7925e135c4bc41ed8fda135c3e9410b87a6042a0e4c0c502e906c62358df2833f13cc650415186462dd20a5c2991d7d042e2a285851c121b22075c5a51061039e1e380df04f60f9a071c2b3051e306c0f081ed08a6151c2c3810b0296132c073848501d6038c052414b8216383a07dc3db099502961478305183607b435482b3018a03ea008c0bd119e17dc40c89030516252418f85571276004422f814b126e16d4065826f0fa2215c4998109014a224c16e8d731c99029648180111032052c49b80cb10ae0f4c2c2845f0a8a0c3469380a516f62514111839b0c66182435085b3048d052e145831f02c214ac31a85e90226))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff44288ed1108515ce57f824f07a201642d980f88ac70c8c75a40578646015a0aac1c1041e2d4c0aa41578382045c0ab42a781be1dac153857a8abb11642d5455b81be397477b455988b22f3a29fc5a5111a226c4218807115605842f3453b80b20c2a29ac0df1021149671a8ddc8a3f15b47148e8289df1694149c293125e10cc3e943bb877610cc28a841a8927036c2f18661030e124c0af89df132d114622c845089db253404188608473009c01283a70471132e35c84ca81172a5c04544cf8fce0e7c3ea44cb83a233b2263c1610fcd130626088e90ab223da260c55b0aba263225fc8650106254a022c04504b112f62ac8348881f0584207432f87520cba1a4c36d06910fae7168b41099d0f6e15b83ea80c70f6c03140ed90c225340418820815f03b40578000896b126c6b084771355125e00c820a8917165c23943bf88ee0efa240c129163111ee04b84ee88cf0b2429c8d38883b154420d44079c2e087a1f6c945124e0e7c49b43bf86ae33a404242d99a7a0dec163c02905b109e615b82c709aa09e21d2c3c913010e0e74d8922869311dc25a8d4d092d0c364c0840712190b662458238859f250c4a484d112790b1e26a84d712e90ade15b897706a20d544ae42b786a60d544a642ad8e16088c39e426b8b0a130211cc4f7047213b20a6c02708b60e9413540fb828a05245d340c78ad6031a07bc3570fb502ce1cf87e6800735d4001830d1b3203da031c349083d000e2fb8c9d00c6000c2b4828d01f60b641868d51041205340598177804e0b1a0a6c547056a2d3435c837a81f70c341968d510f31018e00180fb061a35440318e74820f0ad419e82ba81f7041c60d85310a7a0c3415b833502ee053407d841e83c3088c40a40fb8a8e086402382ad03c203ec25e821682ef0c340bb42c384ea0ca207dcb2701f600aa139c93110c210c43d640f79ac6119a078c4830659000e2fb8002814b169c49d4003814a03c418680f7014a0c3400182378b0613dc0da41d38652015a001c219014a03c4001821700c735b40f0830d02ca09d4161828f090d000e052845f061a151c0018063051a074c1f6823706c635b41a18c9d0a7e0b3c10b4237993a363a0e9c1d3014a0a3407885471a8a3504628852f0a6a35b419182370d3210341c183bf083902a6054887a83a7029407881d28463117c60840a5814a160c186854709ee30246ba41e784e608c2052c30d014a079c6ba846782a60ada0f3c219014b36646b181e71b3235b4052821704ea0c340558329003e02ca229ce850f890a466bb84ca82ef306c1488176881b1d2c3a187350dfa1bac2068746889324ac4c8898108462512220c165065905de0bb832c884b1eb42158864883b1b84215876481ef358c60180f7056d104e1aa8dc31525101e1118860880b0d546378aca82e711dc0b943e58ad2045c18a43d7897e129438243bf8e8a1b6c21486d6876b262c21687ec86e70f4c19c833f08a90d9e27f82091df60962123c1dd048d0d661aa81aa868f146c1f4425780f201d412b433987a63aa219bc21b07350c5e15285190af5066e2b283d103350bd659f8a5b02722eba165c05d0d8d0ac623e848084d3155413441a185ba33fa0b4c02702d104f609e81a081670a34158409f8166027a0e9c2f501ee114c18b81d305950cc627f81b4862f079c601820e86170ea41ce42eb80920d9a165c1e707ca1bd2161c5c906590a4e21784350fb908fe11f8935084a24ba141c56d1b6625aa11fc429085e25ba0a0c02706ee050211bc30d0a7a0f5c1ea83be83fb020c56a40c5818a07f20aec30f1aa1056e0ae80c302b502e6017852f1cca115a044c317011202e20f9c97908661fb20f7c219042e367c13b82750781062e27e8543185d05061ed8e80817b146c24d401d8586120c65e4013803a0a0c11b8013003a0504017818b017a13f40f7823f162a14ec0f94141887205040f38ee28317062c00e802f08be02f427e8be50a3e0a4c62f418b803a062c141c1ef162a14ec62f426f9c6a0ed20c5c4d509ae004c4ba882d10da256c1af8351010615d40488ad0819b11ac082401d803a03343cf401d803a06cc0c542378026107200ec23703da08dc066826f003908de06685a5050608dc42c42838b4a033440d4237831608dc00e80cd0506169404182cb005e13f422f851f1c22115c5f28525053e24e43e985a112090b2e01784fd08be147c708845717ca1494175815f186e1f4a141c5a5019a24a211bc0cd003a062c27e8be50a8a10e401788cd108a202446485cb1c22020c045802b08ae117c29287bb01b2000406282eb11960eb41cf8a99137205842cc8305117d062e0c584d10615062e0098407019b007400984d709aa033445681b309ae135445681ed09aa200c26b88ad0b96022c2b984d5107e225c04184d7115a13f4708829f088208dc56040cd831603340f680bc819b004c05e80cd09aa0a0c2d289ac8507004c14185a510690a0e017801d09fa117c28f8e1108ae2f94292801305be169443a89630fe2020c67f829f034a187c48f81dd0c123aaa066c4d50872169447c40bd8026135c233401d85060074165831709fe004c21c81b3017a2f7429480cd0a250b2e141801d03da13fc0098439017a0c2428986391b950a0e00e8013050613fc00985131d5a0142141c4ff09aa135c19882830596) (ReplayFast.packedGroup 6 0x32740fc40f3957212cc573400f8922000c007400d851e0c04006802702e1003e0b9819b001e05540ee80f3057208d416f82910742202c46b8847118200c60188aa2857303cc0cd800f02aa077415c82870b4a1c1c4b340f38356066c007815503ba03cc11a82df07422354460854d08ee353c0d3868901ae0c5417840f38336003c0aa81dd05720a1c07985a512c50ae62d288da8337145c007c00f02e7135c009856d03561694167400f8b4a0ed4007819b0a3e05540ee82df02ba2134041856d074205cc008419b82aa077428f815d1086020c0b98894801f16941da800f0572066a1ddc5bf1de50ae615c83a7861e13fc64e81b4857305540ee82b9074e06ac6f683bb050e37dc383861f10f21a3c5e98353128d0eee426808315ad0e9e47c8df70c3e1a3c6d7849c857303cc6a78289050e1a4c463862307420aac06c87c6833705540ee82b911ce0a1c079870712fe06ac4c1400f8b4a0ed41d383bb112a05540ee8353001e1a3c36087750af610a421a88b708b6066a1ddc15503ba22542d083bb001e1a4434786670d82106c2bd855110fd0e9e0aa81dd078215346a7868f0d8215ec348865b095622541a98429086a0fcc1d3815d0f710e9e0aa8ded074e06dc0e083a101a6087c043853e874f03041d343f3886616e21e0c54d02aa07746a7868f0d8215ec1ddc895085e22820cdc19b0f650ed62d283b509a2004c0d58834876b38642d283b50b4a38640aa81dd10220a1c152815503ba187c347849d06a6206a1dac2df1021056e0ad8db6872f080462c408d811a09621acc35707d1041e083843a862b3b541e28db285e3202c06f88d284e313dc138847a84bf020c1cf8aea846b0b7c17187bc83e7000c45b81ab89ee36320b9c3530ec505560b981c103e60544670815d0872069409883b506be0c7411a8155035616944c5883112be0bc44d2893d12f20db406f835115ba0004160837e835706941af85a50356253c4aa892906b2258a0d5c23f0b42097c165887510ce06ac43142cb83be020c556415582ba388467b815484bf20a43fe881b106a07945e94235862a376a0b9c1f304be0a0c21c8ce1034a04c40b98091065208d417185a50fa61ebc3d187d70fe21f941b681df06a6020c55686cd155d08d62b6823509be10a421a87b2846b08d42d288951136229c2e388b706a60db4344869108ee1a5432684b705960e5a18ac5a506290a0e6bb8485153505ce12f81f319c206941418131018205cc194cddb05c608720b9c439036205cc17185a505261ebc3d187dd082e1fa20b9c5770b4a04fc450889b02e622da0d8c44f1a7a06c212fc1f319c2069414181310962097c1da83290b4a10721dac1b707ae101c236432988720c7411a85a50b5608fc737431d8382055c775817700ce040212fc1f3096233840988439034a097c0608235063a376c2d288310fda0ed42b0891a863b06940f98ce104be03040988283046a10e42d2827b0b5639ba12fc1f3087233840d280fd04be1e74598425f83e63384141843904be03f45e0831d16610a0e2ff848d1535097e0f9843919c21694450889b100e0eec3dc41f3850607cc00185c904bd0a0e2da8282862b229c44d88b7114216840d54283800607cc12fc5a50a3d07ce0d2831504be07cc6bb84b91a2507ce12f83c10a1a07cc1d0832903a907ce12f83c10a120a0c0f942678dca1c3a0f9c1a50a06000c2d481f303360244133857b0d7a186c2d284e50a690f0612f8003034a144c17484f71aa202442d483c10b8a00140f9819b04ce169c2ba41f38b4a07ca12fc5b30bfe097c0ae8bf51df50e9e3d987ab0f821f7c1d387e0870f0fcc16283f1168203e2141c1a505060c5600984f70a261424204404d8ada01341674283800611642c2838709fe032c0ae8c1101fa149c29189c708b20a0c18a846b1872350a1c3c38708b735441d081d514260ba21c3c1a50b66116c28485a50006124c0f9c1a501fa04fc0f9835f163e2cd41c381df0a95116e00181a50a2613dc048849301fa169409f81f3163e2ca40008243070d05361e9814c86e7116c1b9433988b60ce22dbc0030d9108562b282148ae3077c2b845b38b6617242db8003034a16a22d5c68b0b55139627287af109a1ff40d0884289cb1a740a38005113622ac0e3821b09c916de2d985b70b9307541d08a128b6f0a6c2bd86bd0c36000c0d285b7053615ec35e868b000616942d5c5c7028e16aa2e3c89b116e04b444a45c580f2129c63245ab90ea16ac42c45b78b4a14d22d9c5b30b6b0ba46a845b3800606942d48be88b5704b442e45a989de03041ae45a78122123425380051b15152e2d0889a8a6b1fb441888b1034223d228bc5a51135124e1c983d308b606ba1f5c5a5027d0e9e0ef854a85730a841ab849d0d26188c6fb82b90a6a0aaa006c3a700190e4e1e983eb072510ce2a2858309f608c215ccc9b055604fc15c81c102a1106e1ab85170835107641888b1087225e4153842f12790e1e3d7884d10ba218c219841c83e723d44bc87ed10620bc40f985510af61af43308493070e262a2d0c35706a624ba216c8070106226a1a5c3d106950f5e22f82d70ae50d762d2827b84f610b421487d284f709ec3f2430b86ba0d6c1eb421f843e34d46a0833f061514ee1878e62872714ec1c94589836e087c23645758af61af430d85a50f5e)) (q (ReplayFast.packedGroup 6 0x339213dc9350b0209ea142c01d153909ee2d2893284b30054601425584f60ad41494243885a210a025c04b008908fe0ef8003110508e63d682230f910746208840b03a108d611f899280eb01d41bf4229834a358c10b420f847239d20e6c6730f59055e24281571806005c08e823905a5055e54d823905a6083c08e8067804a005c0fa4031800600c202ec2ad0f1500c60e6806700ee374c01782290ace08240e086ed02ba00c43e68b5506d608d41f2815718b23a5c77580d7050a0c640d2876900ba10340ee834f072a192c30d862f0552071c3888eb70df108d601882290412159c5aa824300cd08a603382350063057403386ed18a200540108031059e1de20e6c1cd0451090e0118c0c845308a403382358f9a1062114c0030062019c38e806700621b7417182cc80cf000c03340d5894a00ac1b88c7301a908161f5827e80cf0a4403341b19282108c4be416388be14b422b835b07e1019e0b180670bee06c40aa41e59c7a0d442924163890a075206ac29901a904fe22f82d480cf019c09f85f702c606941eb82f10363358c0cac5f5015504fe01880670afa17dc41788af027e25dc06f886f09622574041819501c204c407e8ded000106562be8031123224ec4bb882f05e206c43f589950862103a09fc13f02b5019e03381291dfa025c0558ead040a075473a40678962314401885f7105e262443788af1276019c4d1819512ee0f1c06f842307ce199432f86590cd62e7423289a918aa265422c842112ba0f6c1f0419598a200c449d898900ce268c1b685f7105e21bc457813f0fd603642158091032a25720c0c1810f5906f64a0898d12fa38f44b041958106000402c837f15c906063ea80fd04fe02441ba87a080cf08240338e7482c71da471c804b041209842528ec503e104a62b38769041208b2080cdcf0939037641b80df130102a64be80df1065027643080df0ff501e6000812904862c8203ac0590451015e03a801500f2008401a870b03ea1202018c00300ae027462880770202374c39e86e101521e2c6bb84790e4600bc24880350e16069c01880d701ba1bcc3af8311032902a60548151861e0c1a054c003005e01d400a80790042124438581f50009027614881010bee31440018057015209fc0ad8163013a0a8c0f2818118a2073411a80d9107220cc40c8827106e06f42828150846b1fbc3e884d3046908e610280aa846b1fcc01887a083cb1fec06c87ac81530a4408080570152058c04ec00318a221042588893039a22d4269889906a60272054c5f70962314408080570152213c40a81df02c624840c0890d1c020d5c48441818bee12c4628815b1222314425889230aaa240c0e6838302a22472054c10100ae08d42428c51015206040cc861f0d1e073424883db0969060662881dd03be04c442b81e510c221dc139841281530ccc0d6832d0b1a0a2462884b10bee000c248815b030208e405481990c3e188434785e904aa315c4cc8e4f126d09564198e4f103102a60ef8e7910ae2194054886908ee10941e586708473000c1c942358202058e2428009835612c416c85f7066602ac102846f05a6058c004874119ea0474228823883e7058464f41db9c66224a0e6c2091ce906062a28567052204c405f80b5007a16da0bac25504b207342b1415b8006056c57f824f029603e20adc5f70ae50546269834882970a6406183c08203052c017807b00ea007c00a802100ee000c02b84911ba63144376815d03821c8c39e86f3006a07d40c0828901ae04041ce81a7055206dc3b7851b0c3211940b08e3e829731440ad805702ba07040a8823505e206ec6a8859503aa0c9c2238175000612441ed814b112624cc4a089271032037c1e383be829707cc5e386910d26199c3118c29114a209c06f814a82eb000c496889f10c22434410803102ea260428184c303b50bc600185f7063908d6248806701c30384055403183be00c20f9c98d1cf210120bac97d113e21840ba896c83cb215c269887282970fa46e283c71cbd041e2118e4280cf000c2b38291041204c405f814b00ce041a0bac1df0979056e248813f88be17dc1cb815a820f07d426680291d79027645e81c7116a3a9418040578522015c24880150042000c0fa86ed02a9015e00185770bee015c0838291013a0a4408380570bee22742d282fd027e1f740ef84b10f961f4c1aa827c813b0b8c2d280fd05fa04fc0aa8ded085a000202bc577013a0b8c0838291092217dc17880570b4a229c17e8807111a07944558161079605d40e384f511350796248839302eb229c0f981ab112a171c44d835303c9015e22f854500ae2a7204ec5a509620a4408382fd0f72077c21c84910f960a242b785f705e21f9404e81750fd20f2c64387f10ace04c411a81f482eb12440aa81f5004a03e469a409d8f461f2c00c801700360f740ba87e902c21ee40ef84910fa60fcc779809d0fae020c1a98a9487e71f4c3f281310fe20dfc1b68b7087bb38240aa43c1841237d2083c003020d056e0e083b501c23b847754107892206ec08381c103aa0c9c770815502b6098a083c10708be0e5c1dac1c11cfd0e5e0e08151080d0c5602381f48603141434f42f1849e2bfc07c8025059f07d40aa42b9852e0e5a147c2230ae217b206ac3dd01a908d6012829704023ac20cdc5f7001d05ce1a7824082e3) (q (ReplayFast.packedGroup 6 0x1d408f8ecf15fe046c21885f704fe300c01f813b02110316000857d000601d42fb8031018a2a6c10b82190396059410380aa823f0ab4449411b82b6227a062c03105f206c404881090106003c0628aff026e052465f89ca821300c444c82dd11b10316018800f15fe32fc4ea81331511003e13f811a800f358c0d24001800601d42c0800105ba001c1488840800f000403a858105ba229408485f70062001c44f827f01fa109c0908af8800f160400082dd00ea17dc0d8800f114a0424003888b0516222c44c808308be08ec45280310356071c752852111520f4c090839308022a040c68228800f01d42c0800105ba1c8c257400180ea003c2fb8581036200c444180d9000e00c42fb829105f206ac46c80910106000402c811f018a0ce208fc8d911f623f447488ed075a11a41cf846d15d1001e01880750b02220c2fb81b111d20c0c472800711e6047c148884a823f1cac332868f047e23641ab836901cd001e2fb80fd006201d42c08883001e001c17c803100ea160400785f7036223a4472872b0cd2188c33286590606036459f811f03ba38ec1a780ad11b1047e0188199053e231203ac00305c600c4743400f8bee00c40e2800300ea003c1718881034a358c0c140758b0200c400181c5110617dc0d880d900ea03f4018830311d2010c467836d037901d62fb85810362000c01881c511060364474804308be233c03a836d023e2cec26988f303de172c601411f8b02010c0e2803111d2233c1b6842b0bee117c0018075023e2d94099812f14aa054c5d541c580060b8416e858111260b7417085810006229408480430bee06c4215836d038a117c03a800300620a440f782f91576048444c8083150d071613f80fd037b0df459c41b183620b741708003100906c6018880f05c6000c3ff4183806207ba0bec029003607d20bac3df04e105362308154824710f41d6410b887a301a066c00301f1031e21e846c815305d4196408b8a6616b2043cc990b31010e14885f7010e23dc00188b5050e010c4d18e790152022a061caff02460ad2054c043134602a44d58479000639e404388f7116a0a1c43985f71066258404180c313320e7c6f7834f02fa263426082410796035c12940c390e617dc419896108be010c4d180a9135611e40018e79010e23dc45a8287019a0f4c10f898d0802383418286070ad637640858d510fde048408486aa8153000c02189a31cf2021c47b88b5050e17dc054808b0186101c4cc40c38bee21cc4198003116a021c47b82870086268c73c89610116117c04180a9123a058461b87ef036206dc4c684650796310c18c81d481530c140018043134639e404388f7116a0a1c2fb8237011725f4054844b0552373c310849b0cce0d1a021c003116a17dc4198873010e150c0a684fd037a26ac2c1847f01162a7422f8961008602a404180c6811706f44d5847f09fa022c4cc814d131a0f2c2fb8833010e23dc00188b5050e21cc48e816112c2010c0418c370fde030c0db84650306310a061c999106624740b083cb116a25f40548d17000217942f081c90676198c61e80c31892110c1ff8a7c837b05344c6808b1332021c47b8003116a0a1c2fb883310e606f448e852112c106f643984fd029a26342fb8833011626642a18a9d08be25844be839f03ca25020a6c08b133205344b081bd074224720dec8730bee20cc0418003116a021c47b81610362117c4be8d170bc218b429589ae836317dc4198161010e23dc6f589af08ca0c7c29582bd0c6a25f42f48112829b17dc419808711ee000c45a87ef01b2022c4cc887312c2020c61b8161123a161c18284fd036a03f40e2408b800622d42fb883310e6021c47b84590116277c235815f1bd6258470f87ee8117021c43985f7000622d4045854309f211fc2c2883312c2010c041814d0152031e00080c7067505362fb80870116150c22c84f9153a11fc2c28783029a34d46a0856b070236ea0c1c31f135d022e0c18459000622d42fb883310e62584041821f015206c44ef844f07b2022c5ff832f000106c64be808711ee000c45a82870bee20cc4c684c1078e25040d8835101ce1abc0ee84751629060e22c8585060a363a0bec34f056a112a043c5f7096224744198961000622d41448087054a186431686210bd205f40b08999030621cc041815f0cce187c32c89df12c206f41e9857904c9021e2588833000622d40c1803101ae036405487ef012207046d98db1010d0a960c188730962247400188b5051200c415281dd03be06944d14183861e3544258891d000622d41448961106600c43f780d919421864310862d0bd205f40af81611332032c4be8b6d13be26320bec2ed0306061c0d680831b3621ca0adc03105ba23920a8c003112504763ce819b04fd040640780df11c901e606f810080af01e42404009823a00240018021002a007c01186ed0f9a03e40a881f518a20b241b181550a720fd436a80568013002418c8003096200c4628815d038204743e68021002a07d43768d6f08ce055439e80350de61dbc64a8722823b121400440e182fa2b5a004c00903aa083c00f811d1d120b22004c1d50012000c0108a9b0f9a00540fa801f0afa0144018815b0daa03e458e8155006900260708a9b0011027604e8840855b00c420a8031119e0b743e842a38afe3282149c3cb08d2) (ReplayFast.packedGroup 6 0x1c2fb848708e214f42578387007100160928005001206ac18981ef1ac6142c6018497042100160928e75002a04940024015802a085c05f82070f2a074c17940158522008c10c81ef042e080401280150abe3bf40fa4025804607bc092820e804704946b18125000a084200fc171008a000c64e803b00560094011801f0ad20f442a2870509960454015801f061e0f441fb8593008101161e880230a8a32746ac8025057501066e480a880770094011843b00760ddc15d403b8876151416b837b0b162d22015c02b0076045c0118569061e0f442a28d2b07e2164c2c5825704a2018c0ec80ee805700ec21d8025061e16fc5a082d1067a0b540158593008900ee57f84ff061e0104029802300961c141878025003e00ec1b3848e807700ec011804b0e0a014c24482be80a7008c025803b0ad21514031404b8076014c1e8804a80a700942b483d103f6107a01dc025004615a42a2803b0092327435c83628097162c1f8403b9ca60c3c0208119019900961878501011607ac12b802502320c2c25440258046022c15887048033006407c4023972a0a5c011801b002a0c3c1e882c50b26118c025834b1a563074046402385320a5c146802300562bfc09f81bf00b1008e0118537061e2bfc15a845f00a6384a00fcaff061e151415a83ef1d25005e00c8027002e007c0128543093e035200cc14b02ed0016002832d04b209d4055400599720064106800519c2165c18882e9065609dc02b803100aa02ac01d83f90071015e01883f1015600e607e802f0daa2cc200cc20d000a00c419a831105d209dc182830f02620ccc0c685b101563ab403b802f09ba03845ef8ad704562f62002c5810032015c1968275041a38e414880390986096c61580ab005e0012035c5650281006600c844100af165402b8019041609dc28940198032300a02bc2031d9e165c035803f061e0c140c68003041a015a01fc3f9007e13a202bc59519aa0c3c18885b1060a160408e8057023e2cbc1398010823f01d408f4005800a0522042c0850a360d620b2c4231bc901fe3a6813b128a224c4818927126e036403f415386ba0e840a9835d02b717dc0db821f08d9054e2b685a504690526380819b0e15051614382da827b16043e485a50f9504ee2c0829c8273029c13841378a8a08c209ac5f70b1102c61e48d911d7102962c080a4810304f4689407f873e058461a86c51942067430f86190c421a8461e862d0bd22fec2228d0f030e146c1e683cf044a089c040807f09c20f0c2e1403783be11e4144822319362b7c72b861f0c3200dc30486a10c5a1c6412284e309ce3214058817f075e09b41de81a30b7904ce14481df1936187c30c86a10c5a1b9c2ce8eb6825f169447a40f381e62bba095c4bf104d047e01882f882370aac1548031050e1f12082c1271c2503ee071838a819322742c087b6812f12c40cd4069855e0322003c4fd000e025c00384591a7201a427e851309060cca04bc3d30681001e2c08006810f311c13d4007810e01a46a58133012e047c07d811b0252000c0078007010e01a407e827f020a13cc0908135028a2fac58b843f15f5041608d811f000609fc07e809701f604a4003808700d2279c4f2812b02422fac21f89da81f713f404b8de3023e000c08d8007010e01a407d828101fa09fc4f140fb89fa025c6f1811f0006046c043806901f60a0407e827f162503ee04b80870236000c08f80fb09fa378c64e810500d204e40a2828101fa2cf2082c7d10fe61f543f387a10f6e1fd41c7838907220ec432b86550cc619bc34d81a904d237843ed87e30086085408240fb800e13f404b8de3023e046c0078069148e2f9c09480fb17d104a626787f2823f000c08d808700d206cc08f828101f9047e00380970026046c0438069023e04bc27782f4823f04a408f829b034a0774001811b001e025c09984ef002615ec22986bd0c3637a444e4133810e04be0348280823f021c034828109fa11f408f876906c2008c179412983663274001811b09fa150c099847d0252047c74c80f9025d04ce27e8097000e144c2af8194825f2bfc0dc41218fce25c42188936823f3174251411b810e01a423985971aa1001e04380690916354400340e1972e03845d3408788da13f42898087090601a419940878afa06cc04b81ed012213f42898e11153e000c1d58015003e008c043855f0ed20d8457f80f9074600bc01885a504cd04060808882810f00bc38586f30f161d6412f876e80d3046c27e8543181201a4043411b838213f404b85970236150c6b18a9d0a26047c3ca84b903dd047e2fa80bf0a1d046e0e08e3719720862043c54309fa11c404340978f9a13f404b851282131f545bb87a081a316442948c12818b15541e38e54816713f42a182848003049400040758062066c3da400f80ea00042fb81670b02000403a87d5052201d4000800f0b021eb2007c075000217dc04180030122160400780b30fd6000c3db80830fa20d4c0628cb91ac60b2a062c00304320eec0be82b515c6273c1c48c0d15b902ce2fb8003010601d4048800f08be151400086e1006213f477e85cb1c222a745f281e708ae00ac3e48c031cea32740f781ff03561da476980d10fe60dcc05981f680eb000c00080310ada1e6a000c003000215f40188075018a1c8c16e8730818b0314000857d0006)))) (q (q (ReplayFast.packedGroup 6 0x1c40c80590062011442b80a51292016c4818061826600244a2405b896201660228857014a077c4678011124e020c02c8df70c3e186430486251bb2086c02d83a10035016e1438c3702be23fc4ef8319010d016600883a1055901160a885f7054213fc2c2808108b2304418780cb0cee3544022400f8036003c72240579232077c4454015850600c42d2805700b2001c01e85f702aa37b456a800302aa07742d28243000a00543f64059800e00f42fb815500060eec12a403d800e070477585f702aa083401e806518b2073c0fa4057852200c421c80570b4a01642bd854f10ce016c00188a680b7077c00a40598012054a02bc0070b4a262c2a7857b08520292006c00d00fd0156001800480a700c4025c007002101062188e448077000401cc15d003500de49c803b000622ac0298039006e0104025405380620b7c477404b80b61af430d80031156012c6fb8c9b11de12c448a404b800622ac0ee81a5132e077c0ae886a8083004c26a81ab133500e600180050fd100de01c8037007716044d04037806e265c3b9842f085225cc4c381a5049e078c0b14037806e00e63f48e8b086a10ac4b989a103ae261a01bc0390b0200da01cc03918a2268201cc773085e10a44b98987057204fa01bc19b134100b6001801f02ad00a64ce883712423b2c4c8402792ee10c4052401b800600b40138181000e000c01c802d0082117c00d8027021204a43ea80370fe61fac0e684791bde2ac47108172804f0e9c01d401b875a00a4013801b07aa126201dc03b000e1faa01dc0410fce1f6c1e4802d000609fc3ea87a101920d5c1ac803b0cd204f4311800f0a763bdc3e24041805a000c2c28459000e01040e680cb038609fc022c0fd06be0f6c4de4041800e1fac22c8003019200b43d087d500721fcc70287db07a606bc1c9402d800e1f543f58041005a06fc18880451bfa023a022c02d00721fcc3f58479037e118418887d5000604a4022819300fa37bc0b881cc808b00e43f3802d037e1f543f9815f008a19fc32c83b0808b00e409487e7088a1194140402d808a035c3f581bf08c21f5401c87f30fb60d5c016807d0176057c02587e71d7230fc718404b837e1184016807d01761fac3ea87db06ae000c0228d1d01ae00e43f98479019205ac3fa813d0512031425087e2805b01140018d1d05d61fac3ea87db06ae035c0df81790072012c0b48e471e0a03fc55489cf005a027a025c7d500721f9c094826f1d71011601c87f30fd611e40df846106221f540cb819100fa057c022805302e21f6c1ab80550fce04a40254055827a06fc3fa85590faa1f6c00180c90fc60f1c2aa8ed50caa0eda029c31108c206fc0c8815f032e01f43ea80390fe6161c5bc87e70252012c0fc87da80970d5c69b8e30808b0c4423081bf0322057c0cb807d00721fcc3f584790faa000c06487ad039a0a3c09e8b79025237bc071838b01ed00ee0078142806f011401b80070072000c064803b0d1218b4025813d153617dc18c87a104fe327c1c984c68097011401b830f0006161c025833104fd012e2c3803b0d1230f43ea804501ae00dc01c87f308c206fc0cb806116f209340af87e70b9a38c43ed404583ba000c064803b0d26188c08d403b800e1fac01c87f303ba01146b0403780721fcc00387eb03ba000c06487ad007604f411c8289006e046c6e8861f0c121a8438c8d0b075e1f5201bc03b027a1eb400387eb00721fcc00180c90dbe00da01dc003000e00e43f987eb08f2077402580d7007609fc3ea810902e637bc69a81288097000c064800709621f1414380390f5a1fac3f98dd1008b1f54020c3530fa100de00680368077035c21b8196806f003c01b4039800e1fac00187d50fea06ac021800902761f1409686890c5a00e40ee81cd071a17fc19b813c8073001c3f587d5000600e43f384590356010c09d87f50aa611dc06480090f8a0a1c26983530da20f1427b803b027a069c2fb838704fd00ee00180c9060a023c3ed83c700f21f8c30287a0807300243fa800709ee160c00180c90f8a155c14381ab00861f543f5800302760b9c1e283c90fb6152422f8386805704e40554023913220140418840801b008c006806f00e200e40cd80970062169439f8adf00061c92011c007001a008c0ee800d0b4a338401c802b0e4900e600685a5000e1dea015c1dd19c200342d281df000a1b8c0ae870c8047066c011800c804b00240e340238b4a1dea006c581001a001c3bb400d804a00343c48d0d0d4a1a8c31b80230e120c3c020803b0e7609243ae4023807200aa006c02b0bee1bc4006870900da01c41508093008a0c1439d818f0c66182432c87190eee008c1238094808b003438480450b0617dc378806f00e601b42cc826b08be1db433c875c808b01b403885470b1e15142c885430e421d743bb803b0c161c62006c5f70de201b4038830f086613ec3ae803b0c6a010439d822f001a09ac2a380d1136e1c840b685c101be26ea006c7570de201bc039806d0eda342434185eb1a2e1c84006838d08ea11fc0ee877706ae37ba020c30f00de01c41778319065900ee2fb86f100de01cc03685e90d02345c68487210eda151c135403980da01c437f402b80061c82012c0030125008e1a780731bba1d5a00ac439006215ec18b85151b1100160028305065a0c9419a8001024a) (q (ReplayFast.packedGroup 6 0x58429586310d0e2f4c18d84b4805b00140038027000600944908877038e077c2fb804d001a25941a9855d043e260406e844904f900960018005004a39c441b4025800a12c447d8877004a12ac00289b10aae071c18280070742009c026801b12ca077c72680d90106187c3108c37195218242f4815f04360ee40c482ff016e0c645a181451ab6184a012c005096223ec0e388770086001c1d08027009a2594726861f0d1e04b4006401589a60032009c3d3001d001600284b10089001600680450bee005435e861b0872000c012815503ba001402f8078800b011400485f70026087c22f8005038200f473f4005808a00b40dd80730102005435e861b004a00140258c9b00b1012e0408005009500b6040800506de00b4009c007000a1e4c2fb801300fa01bc002802508720a9c075407d885e0032037c00500dd01e6012813d19360322037c00700b3169402c402580620112002c2910b4a01bc0cd80150d7a10e40188003000a051c01240058006066c00284b1002a1af430d8031108621443d78c9b037601ce0ee815480df066c21c80150d7a1a2c55181dd0bee0552032cdad001d016600188b080a302741868eb301be078406e40418846003201fc4d91d6d009e2fb807d004e24644d4882f007e25dc06f8041001e05841e4805100f2167c0cf405193520104007803f12ee20bc03e82a1004e2464018804d00a223cc2cb831f057a11946f5404188b2161401f8977004e246403e8289054201cc02c89890aba006c026800d056e010202cc86f105e01f401f897701be009c48c82891352016401888f3001a108c0b280e70cbe18b44ae83db06be02441cd8083047a2b2202cc82f00fa00fc4bb80df004e246476486210cce0594006403f807e0194007403f80fa0a8401f804d004e2464417801b01b2328431085e90c3230f44d481610d8a044c2cf8c33131100fe0138919105e0194007816102ba21bc0db80d30ef22574048803f069e0ad402c403f8106117c2f38a9501ae16fc01f826280cb101c013c0270742006c00188af1ce220bc06c886f060a257404184b111e6068431085e9031206b43bc829480a300046a887ea804f0c242c3833112ee0c242c380511b360c8c01388f280a313fc02840278b0e01bc0ae806508b2003c013807d800622ba013c82f0fd6036c1f182dd004e392a03cc0df0d89004600884da80ef0044082407580220742039c011038501c6008826a80df004469d406d8022049a032c0111a31018e008849480a7004454e405180223022026c0750002006a022c007002500ee0088e070b6d004e0068003033600ec02283290026169447a87ed12f20a1c2dd8040802701140cd800d002610d410e40138336000c02283290076169447a87ed009a0a1c2a884f7002615ec35e86bb0c36189458581a101ae20c457f805103d2262a026c011033623d42a880450fda117c001832900762a7448d805310620364172801303560132029c011193a39ea025c5a5123501160dd804b0076003402984290b4a000c025815502fa077401d819b001a011415d898a80a705546f6819b00a60b7c2d2883110e207f44af4053833604ba025c5a50022012c74680130336004474689a7061e13fc1358d3b001e0eac4af839f1389012e008830f0076066c006804b0b4a23d44d382df09fe09ac007815512be0eac0ee839f008a270409b404b80220c3c01d819b001a10cc749814d03ba1694022c8f5106225e44af82df085e043a01dc0030336376a007c5f7001d00de1a9800c801f16040228003001e0c3c6a880050035003e43480031152003c01884b1006e244c0038995001204cc4ce400f800e012c2c08053008a26542c0882b12e223b4143800f007621a40ef807900c30d54006403b8b0220ac06f88ed00763bdc30f86210d1e199c0428958801f20ac4b880df001a134c1aa8043035626746e8886902ba0484007405b86ae02f41ac4053808a0044003804b0b0220ac476899500a60c3c27f803b08be057468c80370036244c06c831f0546086c6e540538b0221a40ef88ed050e00dc2ab8053133a030c02c801b0002395c006835312b1016622f83b480a7004422f84f703562a7400680431226134c23b81a70a0e321a025c0030b0222a4022c5a5006d004635a804500621e5c00840458a8615042a2800d13860d7c4df8279056e142400940118b2203c2006c581000e0294006819b000e003400885a510b201541878d510275004600a86bd0872000c01880a5028e1e7a006c00d0962054402588cf000e25242ab8011126e0a841438053125a0f2402c85af0c323bdc40c81bb0089012e0258007014a003423c8477128a02840214059809600341848d510559014e006804b061213fc110404b800e029442b88cf1292155c00889370006224c14381df0096251423c892707da0a4c13d8053018624b2029c47907923962025c007014a13dc0d5804308ee00342c38305119e000c4498287000e25242ab8011126e06d41d0892d008b0f6c0ed80b0801b012c02288570102000c018804510ae00441878d5100a600342fb881880a7011442b830f1aa2000c44980311206004449b8433125a076c1ed8142808b240c001889300a6012c0038061014900460a880591ce2011442b805b014a014c481801100c301844a4405b80b211742c2818a80b3) (ReplayFast.packedGroup 6 0x18642d786bf08f2007602181ab0001006600380270542003c00c808300f2012c1e48357005a156a00cc005004e003c0ef8019050e01f41ab80508033009c0ef8005001e00641548a8d012e18842f48713031100661ab82a91b9e1884333805a802b000c00780391bce2adc00280131bf600dc75c86650cb202b2009c049014e37ac01d400f8026000c00c802f000e0f4400e8387000e15f400c8015001e026c001829119ce34a41dd814f0431004e003857d003200540098463189a01ac007401980060064626857d000e009c009829115fe0ad422f82bb1bd638541a780a7003e216c0398c4b074201dc16385650002010c2828402803f0014013801f009a077c6f383a10bce058402b401f893a1a44349865b0c46007c3b180ad00463754012401f810a37546fd40198bee001c060400f800e003a009c0070006117c2be8013189a005a009cd29002600646734013803e004c0188ce708760d3c19e802105720eca010c027005e1ba401a8111011d004e2fb8d2919ce056400c400f87a20b14327400b80760e8401d81bb001607042c08005002600c40048c21164601740074013807607043ca800f866a120c174400b801600fc01e400b808a388401d845f0016031c09a80290026003c19282f7090d002e01d80e5008e000c0058021000e0c52005c03b08be339c00581c10b02000c24180ab097631ec0518075039e0ff402180f300660d12022c0031b6e001c033403f8006031c08582b5058236dc091825d00cd00f601d81d5008e35441258305038235bc00180a7005201ec24180ab007a0394049815a807b0b046db83a91dba019a014c3050206003c09a8068800b018c2fb8003000a07042c08204800b160402780630bee000c102815d007a01fc0148081007e00040028007004e07546fe8479063201942328ddf1ca2033c35085190d9e168a01fc5f70006379c031800901420c7c145806508ca0af405380070356022c01380430082018422640298bee000c027803d00fe018c102815d013a037c0228289000e009c0ea8d6f00c2077c18c803f000200240d580a1008600542ab800d190e00a41e4806c807b016406f803c80ff000c03185f707420812027c5f70006018c102815d013a2adc003802703be354454680d7014a02441af8095015e2ab4033804e80db029c6f5406381ae00ec008c011036d00ee2c0801780aa006a008caff021a36ca005c07f00160acc10384468017005c005803b00fe1594001800706c6004413082c3193100ee03f856507a200bc01d835b08fa0e1201dc07f005e0d8c25c80988017001c03f85bf168212b4001845f1b4e02e4005803b070e0e840b78e7c807701fc003845f1b4e02e40058003036e0e1a00bc00b00fe02d401d82090ace00bc00b8da7045a13241b28b410a1a325c0314017841200bc13083631c72005c0f8403b84120aca005c00b011203d407d400b805e01fc01d82070412080c005853101d20cfc12d8171046613ac188848705f5002e03f803b041206cc001806d06c6002c04c406d80fe00ec1018209000600bc6d380e900160d0c262400b8a22002c64e806c807701fc01d852f0a720f44734403b8366118c054833d1b4e0de40b88c4d1972327401d8212815301fc264850d0a22325c2a4407f8b02001c00ac043002a009a01bcdfb000e00dc0134065852201fc01c8de7000e01640138dfb0046024401b80ad0cba17ac0c4818501ae057c032820506be0704057406582be023c57f8065011605842348081094e2b6a03fc007004e0a440118dfb00b200e46f3808f012200dc05686570caa1a1c331862d0d360d3455b835f15b22b8425384850b36020403f86e70a560e6c0bd8ac90ba6016a007c455001d029e235800e8093116400740198092006204dc5650135024e053817480df37ec14380930552077c059802680a3373c75c849b0cd214746eb404d9bf6077c42d400d83be0fec23b84ab09220a24150800d012a0d7c72784d306da041c3448111034e18b401885f7009a01f4546837d038201bc295817b175100160028050804f00140134057800a015a011c0050045029600280ec81430014080401b800a006a04fc00502550276002809c808700140214097800a13b202ec00500b9025600283da806b001401a4093800a1d62047c0050e450236002896c811700144524087800a2532042c00511b1020e00287fa81030014445407f800a220a03ec00511c901e6002886080e7001443d4071800a25a2037c0051309017e002890c80b3001445e404b800a212a022c005102900f60028838807300144204029800a209a012c005101d000600280250102000c0e38001124200a4007830f0bee20dc016803d01b200e201ec161186a3674362402d9aa20132000c005007a26040028029001e0f240128003038e00b4143830f1aa2006c0008d7f001900f62c38025061e0cc2016c00511f60c8c54d80248053009418784ff00e1009601285f70052003c10f8005004a248443b8003038e001c01381df0bee00b464d86210cce187c347898101ba016c4b24029800a000c0e38877000e009c0ef8025124200b464d86210bd2186461e85f7106e26c421e81611912167c014844302260e92016c005004a248443b8003038e001c01381df0bee20dc4d88031009a23ec6a88595001a25941a9802d001e))) (q (ReplayFast.packedGroup 3 0x9c0008007156e01e404681df000a0e840ea805f06320a240cc86190c5a3adc006801c800f015400d81a5000206ec00381a5004e0184148809106be2f0c5568041013d001e02a801b1aa216540ea8003052200d424185128003015400d81bb00060a440d28027000e01840028d51038207542ca859708e602441af8465014e123475c865f187a338c1cc8013006a0134241839f09e20002009caad00a2008a003c291000e06ec0018027156e01e4546805f03be00146a881c103aa06642cb847306321864053862d03e5001e7388007004e12c400a82a1001e0c1400280130032021442d808700e201bc14383c90aae) (q (ReplayFast.packedGroup 1 0x3c1d0815a800713dc00b80010012117c008805303aa1e54190802a80030a440008055003635440e081d50b2e002c239400180060a4402a81a50036) (ReplayFast.packedGroup 0 0x160400180010076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21432 : (runProg 6 (evenMask 217) (s21432,get4 s21432 0) p21432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h64 h79 h84 h92 h96 h104 h108 h112 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s21432 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4946,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z945 84),(R Z6768 u88 88),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2198,Z3506⟩,⟨⟨Z265,Z5321,Z265,Z265⟩,⟨(R (R Z1206 u32 32) u56 56),Z6905,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,(R u121 Z2541 121),Z3739⟩,⟨⟨Z491,(R Z5524 u100 100),Z491,Z491⟩,⟨Z1498,Z7059,Z1498,Z1498⟩,(R u126 Z2816 126),Z4232⟩,⟨⟨Z663,Z5784,Z663,Z663⟩,⟨Z1821,Z7336,Z1821,Z1821⟩,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128),Z4703⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5019,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,Z6805,Z1030,Z1030⟩,Z2241,Z3569⟩,⟨⟨(R u7 Z315 7),(R Z5381 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1288,Z6932,Z1288,Z1288⟩,(R Z2607 u116 116),Z3806⟩,⟨⟨(R Z544 u79 79),Z5582,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1574 u32 32),(R Z7107 u88 88),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4307⟩,⟨⟨(R u7 Z716 7),(R Z5837 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,(R Z7421 u116 116),Z1893,Z1893⟩,Z3231,Z4749⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5206,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R Z6833 u88 88),Z1082,Z1082⟩,(R (R Z2316 u46 46) u61 61),Z3642⟩,⟨⟨(R u1 Z405 1),(R Z5420 u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,(R Z6978 u108 108),Z1358,Z1358⟩,Z2657,Z3862⟩,⟨⟨Z561,(R Z5700 u100 100),Z561,Z561⟩,⟨(R u65 Z1694 65),Z7176,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4420 u127 127)⟩,⟨⟨(R u112 (R u96 Z803 96) 112),(R Z6548 u92 92),(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨(R u7 Z1996 7),(R (R Z7529 u92 92) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3382,Z4804⟩⟩,⟨⟨⟨Z163,Z5275,Z163,Z163⟩,⟨(R u7 Z1137 7),Z6886,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 (R u112 Z2390 112) 126),Z3708⟩,⟨⟨Z462,Z5468,Z462,Z462⟩,⟨Z1404,Z7013,Z1404,Z1404⟩,(R (R Z2740 u54 54) u61 61),Z4044⟩,⟨⟨Z609,(R Z5745 u102 102),Z609,Z609⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z7253 u92 92) u108 108),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u121 Z3047 121),(R Z4588 u127 127)⟩,⟨⟨(R u84 Z892 84),Z6741,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u121 Z2128 121),(R Z7740 u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3451,Z4871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4954 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z952 84),Z6773,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2213,Z3531⟩,⟨⟨Z290,Z5335,Z290,Z290⟩,⟨(R u57 Z1242 57),(R Z6913 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2548 121),Z3775⟩,⟨⟨Z503,(R Z5540 u102 102),Z503,Z503⟩,⟨(R u126 Z1535 126),Z7068,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u120 Z2852 120),Z4247⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5805,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1828,(R (R Z7349 u88 88) u108 108),Z1828,Z1828⟩,(R u126 Z3197 126),Z4715⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5028 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,Z6811,Z1044,Z1044⟩,Z2250,Z3583⟩,⟨⟨(R u71 Z328 71),Z5395,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6938,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2612 u116 116),Z3824⟩,⟨⟨Z548,(R (R (R Z5662 u100 100) u102 102) u127 127),Z548,Z548⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z7126 u88 88) u116 116),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u121 Z2953 121),Z4336⟩,⟨⟨(R u7 Z723 7),(R Z5862 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1920 u102 102) u103 103),Z7461,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,Z3318,Z4774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5217,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6850,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2325,Z3651⟩,⟨⟨(R u65 Z422 65),(R (R Z5443 u100 100) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R Z6984 u88 88),Z1378,Z1378⟩,(R Z2662 u116 116),Z3875⟩,⟨⟨Z566,(R (R Z5707 u100 100) u127 127),Z566,Z566⟩,⟨(R u65 Z1701 65),Z7185,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3018,(R Z4494 u100 100)⟩,⟨⟨(R u1 Z823 1),Z6713,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2089 57),Z7604,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3390,Z4824⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z5290,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u7 Z1146 7),(R Z6890 u88 88),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2413,Z3715⟩,⟨⟨Z473,Z5479,Z473,Z473⟩,⟨Z1461,Z7024,Z1461,Z1461⟩,Z2757,Z4064⟩,⟨⟨Z632,(R (R Z5752 u102 102) u127 127),Z632,Z632⟩,⟨(R (R Z1764 u100 100) u102 102),Z7295,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R u121 Z3060 121),(R Z4620 u127 127)⟩,⟨⟨(R u84 Z902 84),Z6748,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z7764 u92 92) u108 108) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3456,(R Z4882 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4965 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),Z6786,(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,Z2232,Z3546⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5358 u100 100),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u121 Z1270 121),(R Z6922 u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2560,Z3782⟩,⟨⟨Z518,Z5557,Z518,Z518⟩,⟨(R u126 (R u96 Z1542 96) 126),Z7074,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R u120 (R u104 Z2907 104) 120),Z4260⟩,⟨⟨Z701,Z5812,Z701,Z701⟩,⟨Z1838,(R Z7356 u92 92),Z1838,Z1838⟩,(R u126 Z3206 126),Z4734⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5046 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,(R Z6818 u88 88),Z1070,Z1070⟩,Z2257,Z3593⟩,⟨⟨(R u7 Z337 7),(R Z5407 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1336 u92 92),Z6953,(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2623,Z3835⟩,⟨⟨Z553,(R Z5676 u100 100),Z553,Z553⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R Z7135 u92 92) u116 116),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,(R u121 Z2957 121),Z4364⟩,⟨⟨(R Z779 u32 32),(R Z5871 u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z7488 u116 116),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3326,(R Z4787 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5234 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u88 88),(R Z6859 u108 108),(R Z1124 u88 88),(R Z1124 u88 88)⟩,Z2344,Z3665⟩,⟨⟨(R u65 Z430 65),(R (R Z5453 u100 100) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,(R Z6993 u92 92),Z1386,Z1386⟩,Z2668,Z3974⟩,⟨⟨Z577,(R Z5720 u102 102),Z577,Z577⟩,⟨Z1723,(R Z7204 u88 88),Z1723,Z1723⟩,(R u57 Z3022 57),(R (R Z4509 u100 100) u127 127)⟩,⟨⟨(R u65 Z847 65),Z6724,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2112 121),(R (R Z7641 u88 88) u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3425,(R Z4847 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5302 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),Z6894,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u112 (R u104 Z2495 104) 112),Z3722⟩,⟨⟨Z482,Z5494,Z482,Z482⟩,⟨(R (R Z1472 u30 30) u61 61),Z7037,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2769,Z4115⟩,⟨⟨(R Z647 u79 79),Z5766,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1788,Z7313,Z1788,Z1788⟩,Z3080,(R Z4646 u127 127)⟩,⟨⟨(R u84 Z906 84),(R Z6754 u92 92),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z2183 u108 108),Z7822,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3471,(R Z4897 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5000 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),Z6799,(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,(R Z2236 u108 108),Z3563⟩,⟨⟨(R u7 Z306 7),(R Z5371 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z6926,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2584 u58 58),Z3799⟩,⟨⟨Z535,Z5575,Z535,Z535⟩,⟨Z1553,Z7083,Z1553,Z1553⟩,(R u57 Z2941 57),Z4283⟩,⟨⟨(R u7 Z707 7),Z5830,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,(R Z7361 u92 92),Z1871,Z1871⟩,(R (R u126 Z3210 126) u128 128),Z4742⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5056 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R Z6825 u108 108),Z1075,Z1075⟩,(R Z2265 u48 48),Z3609⟩,⟨⟨Z387,Z5413,Z387,Z387⟩,⟨Z1341,(R Z6969 u116 116),Z1341,Z1341⟩,Z2651,Z3854⟩,⟨⟨Z557,(R (R Z5686 u100 100) u127 127),Z557,Z557⟩,⟨(R u1 Z1668 1),(R Z7154 u108 108),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2961 121),Z4408⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z6080,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u7 Z1990 7),Z7511,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3355,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5257 u100 100) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u88 88),Z6871,(R Z1128 u88 88),(R Z1128 u88 88)⟩,(R u126 (R u112 Z2377 112) 126),Z3675⟩,⟨⟨Z452,(R Z5462 u102 102),Z452,Z452⟩,⟨(R Z1391 u92 92),Z7001,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2689 u20 20) u56 56),Z4012⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z5730 u102 102),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1731,(R (R Z7238 u88 88) u92 92),Z1731,Z1731⟩,(R u57 Z3032 57),(R Z4548 u102 102)⟩,⟨⟨(R u65 Z854 65),Z6731,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2121 121),(R (R Z7650 u92 92) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3433,Z4862⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5309 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z6899 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2512 57),Z3733⟩,⟨⟨Z487,(R Z5502 u127 127),Z487,Z487⟩,⟨Z1487,(R Z7049 u108 108),Z1487,Z1487⟩,(R u126 Z2803 126),Z4192⟩,⟨⟨Z652,(R Z5778 u127 127),Z652,Z652⟩,⟨(R (R Z1813 u100 100) u103 103),Z7329,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z3091,Z4688⟩,⟨⟨(R Z938 u20 20),Z6761,(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z2188 u108 108),Z3500,Z4927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4947,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z947 84),(R Z6769 u92 92),(R u84 Z947 84),(R u84 Z947 84)⟩,Z2207,Z3519⟩,⟨⟨Z267,Z5325,Z267,Z267⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R Z6906 u88 88),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,(R u121 Z2542 121),Z3741⟩,⟨⟨Z492,(R Z5530 u100 100),Z492,Z492⟩,⟨Z1499,Z7060,Z1499,Z1499⟩,Z2825,Z4236⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5785 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1822,Z7337,Z1822,Z1822⟩,(R u126 (R u121 Z3155 121) 126),Z4704⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5020 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z6806,Z1032,Z1032⟩,Z2244,Z3570⟩,⟨⟨(R u7 Z316 7),Z5382,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1302,Z6934,Z1302,Z1302⟩,(R Z2608 u116 116),Z3808⟩,⟨⟨(R Z545 u79 79),(R Z5586 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 Z1580 96),(R Z7108 u92 92),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u121 Z2949 121),Z4308⟩,⟨⟨(R u7 Z719 7),Z5855,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1897,Z7428,Z1897,Z1897⟩,(R Z3237 u61 61),(R Z4750 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5207 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R Z6841 u92 92),Z1088,Z1088⟩,(R (R Z2318 u46 46) u61 61),Z3644⟩,⟨⟨(R u65 Z415 65),Z5426,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,Z6979,Z1363,Z1363⟩,Z2658,Z3864⟩,⟨⟨Z563,(R (R Z5701 u100 100) u127 127),Z563,Z563⟩,⟨(R u65 Z1695 65),(R Z7177 u88 88),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4472 u100 100) u102 102)⟩,⟨⟨Z811,(R (R Z6562 u92 92) u116 116),Z811,Z811⟩,⟨(R u7 Z1997 7),(R Z7542 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3384,Z4807⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5276 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),Z6887,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2393 126),Z3710⟩,⟨⟨Z469,Z5469,Z469,Z469⟩,⟨Z1410,(R Z7014 u116 116),Z1410,Z1410⟩,(R (R Z2741 u54 54) u61 61),(R Z4047 u127 127)⟩,⟨⟨Z620,(R (R Z5746 u102 102) u127 127),Z620,Z620⟩,⟨(R (R Z1761 u100 100) u102 102),Z7264,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u121 Z3048 121),Z4608⟩,⟨⟨(R u84 Z894 84),Z6742,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2136,(R (R Z7750 u92 92) u108 108),Z2136,Z2136⟩,Z3452,Z4874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4955 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R Z6775 u108 108),Z969,Z969⟩,Z2226,Z3533⟩,⟨⟨(R Z294 u72 72),Z5338,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u57 Z1248 57),Z6918,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2550 121),Z3776⟩,⟨⟨Z514,Z5546,Z514,Z514⟩,⟨(R u126 Z1536 126),Z7070,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u120 Z2855 120),Z4248⟩,⟨⟨Z679,(R Z5806 u127 127),Z679,Z679⟩,⟨Z1832,(R Z7353 u92 92),Z1832,Z1832⟩,(R u126 Z3198 126),Z4716⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5034,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z6812,Z1046,Z1046⟩,Z2251,Z3585⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R Z5396 u127 127),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6949 u92 92),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2613,Z3825⟩,⟨⟨Z549,(R Z5668 u100 100),Z549,Z549⟩,⟨(R u96 Z1635 96),(R Z7130 u92 92),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u121 Z2954 121),Z4340⟩,⟨⟨(R u7 Z725 7),Z5864,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1921 u102 102) u103 103),(R Z7470 u108 108),(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,Z3319,Z4775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5220,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z6855,Z1107,Z1107⟩,Z2334,Z3653⟩,⟨⟨(R u65 Z424 65),(R Z5446 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R Z6986 u88 88),Z1379,Z1379⟩,(R Z2663 u116 116),Z3880⟩,⟨⟨Z569,(R Z5712 u102 102),Z569,Z569⟩,⟨(R u65 Z1703 65),(R Z7186 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3019 57),(R Z4500 u100 100)⟩,⟨⟨(R u65 Z840 65),Z6714,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2095 57),Z7612,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3413,(R Z4825 u127 127)⟩⟩,⟨⟨⟨Z194,(R Z5291 u127 127),Z194,Z194⟩,⟨(R u7 Z1148 7),(R Z6891 u92 92),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u112 Z2428 112),Z3716⟩,⟨⟨Z476,(R Z5480 u127 127),Z476,Z476⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7025 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2761,(R Z4076 u100 100)⟩,⟨⟨Z635,Z5757,Z635,Z635⟩,⟨Z1765,(R Z7297 u92 92),Z1765,Z1765⟩,(R Z3069 u127 127),Z4636⟩,⟨⟨(R u84 Z903 84),Z6749,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7799 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3458,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4974,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z6789 u108 108),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,Z2233,Z3547⟩,⟨⟨(R u7 Z302 7),(R Z5361 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1271 121),Z6923,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2576,Z3783⟩,⟨⟨Z519,Z5564,Z519,Z519⟩,⟨(R u126 Z1544 126),Z7076,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),(R Z4271 u102 102)⟩,⟨⟨Z702,(R Z5816 u127 127),Z702,Z702⟩,⟨(R Z1839 u40 40),(R (R Z7358 u92 92) u108 108),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u126 Z3207 126),Z4735⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5049,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,Z6820,Z1072,Z1072⟩,Z2258,Z3594⟩,⟨⟨(R u7 Z339 7),Z5408,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1337 u92 92),(R Z6955 u108 108),(R Z1337 u92 92),(R Z1337 u92 92)⟩,Z2632,Z3837⟩,⟨⟨Z554,(R Z5678 u100 100),Z554,Z554⟩,⟨(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R Z7148 u108 108),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128)⟩,(R u121 Z2958 121),(R Z4368 u127 127)⟩,⟨⟨(R Z780 u48 48),Z6030,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z7502 u92 92),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3351,Z4790⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5248 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1125 u88 88),Z6863,(R Z1125 u88 88),(R Z1125 u88 88)⟩,Z2345,Z3670⟩,⟨⟨(R u65 Z431 65),(R Z5454 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1388 u92 92),(R Z6994 u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2669,Z3976⟩,⟨⟨Z583,(R Z5723 u102 102),Z583,Z583⟩,⟨Z1724,(R Z7228 u92 92),Z1724,Z1724⟩,(R u57 Z3029 57),(R Z4531 u102 102)⟩,⟨⟨(R u65 Z849 65),Z6725,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2115 121),(R Z7643 u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427,(R (R Z4848 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5305,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z6895,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R u112 (R Z2503 u108 108) 112) u128 128),Z3727⟩,⟨⟨Z483,Z5497,Z483,Z483⟩,⟨Z1475,Z7038,Z1475,Z1475⟩,Z2770,Z4116⟩,⟨⟨(R Z649 u79 79),(R Z5767 u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1789,(R Z7316 u108 108),Z1789,Z1789⟩,(R u64 Z3088 64),(R Z4648 u127 127)⟩,⟨⟨Z910,Z6756,Z910,Z910⟩,⟨(R Z2185 u108 108),(R (R Z7828 u108 108) u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3472,Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5001 u100 100) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z6800,Z1023,Z1023⟩,(R Z2237 u108 108),Z3564⟩,⟨⟨(R u7 Z308 7),(R (R Z5372 u102 102) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1279 121),Z6929,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2585 u54 54) u58 58),Z3801⟩,⟨⟨(R Z540 u79 79),(R Z5576 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1564,(R Z7084 u88 88),Z1564,Z1564⟩,(R u57 Z2945 57),Z4291⟩,⟨⟨(R u7 Z710 7),(R Z5831 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1873,(R Z7366 u108 108),Z1873,Z1873⟩,(R u64 Z3219 64),Z4743⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5196 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z6826,Z1076,Z1076⟩,(R Z2268 u48 48),Z3610⟩,⟨⟨(R u1 Z389 1),(R Z5414 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,(R Z6972 u92 92),Z1346,Z1346⟩,Z2652,Z3858⟩,⟨⟨Z558,(R Z5696 u100 100),Z558,Z558⟩,⟨(R u1 Z1672 1),(R Z7156 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2962 121),Z4415⟩,⟨⟨(R u96 Z796 96),Z6122,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u7 Z1992 7),(R (R Z7512 u88 88) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3357,(R Z4801 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5266 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R (R Z6879 u108 108) u116 116),Z1129,Z1129⟩,(R u126 Z2380 126),Z3677⟩,⟨⟨Z453,(R (R Z5463 u102 102) u127 127),Z453,Z453⟩,⟨(R Z1392 u92 92),Z7006,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2691 u20 20) u56 56),Z4016⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5738 u102 102),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1746,(R Z7241 u88 88),Z1746,Z1746⟩,(R u57 Z3033 57),(R (R Z4552 u102 102) u127 127)⟩,⟨⟨(R u65 Z856 65),Z6732,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2123 121),(R (R Z7690 u88 88) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3443,Z4866⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5312 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6900,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u57 Z2518 57),Z3735⟩,⟨⟨Z488,Z5504,Z488,Z488⟩,⟨Z1495,Z7053,Z1495,Z1495⟩,(R u126 Z2807 126),Z4196⟩,⟨⟨Z653,Z5779,Z653,Z653⟩,⟨(R (R Z1814 u100 100) u103 103),Z7331,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R Z3095 u58 58),(R Z4691 u127 127)⟩,⟨⟨(R Z940 u20 20),Z6765,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2189,Z3501,Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4950,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z948 84),Z6770,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2210,Z3527⟩,⟨⟨Z268,(R Z5326 u127 127),Z268,Z268⟩,⟨Z1235,(R Z6907 u92 92),Z1235,Z1235⟩,(R u121 Z2544 121),Z3756⟩,⟨⟨Z493,(R (R Z5531 u100 100) u127 127),Z493,Z493⟩,⟨(R u126 (R u96 Z1530 96) 126),Z7061,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,Z2836,Z4239⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5788 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1826,(R Z7339 u108 108),Z1826,Z1826⟩,(R u126 (R u121 Z3156 121) 126),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5021,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z6807 u88 88),Z1038,Z1038⟩,Z2245,Z3572⟩,⟨⟨(R u7 Z317 7),Z5388,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6936 u92 92),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R Z2610 u116 116),Z3809⟩,⟨⟨Z546,(R (R Z5658 u100 100) u102 102),Z546,Z546⟩,⟨(R u96 Z1581 96),Z7111,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u121 Z2951 121),(R Z4311 u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z5856 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1914,(R (R Z7449 u92 92) u108 108),Z1914,Z1914⟩,(R u64 (R u62 Z3265 62) 64),Z4768⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5210 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z6844 u92 92) u108 108),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2319 u46 46) u61 61),Z3645⟩,⟨⟨(R u65 Z418 65),Z5429,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,(R Z6980 u116 116),Z1364,Z1364⟩,(R Z2660 u116 116),Z3866⟩,⟨⟨Z564,(R Z5703 u100 100),Z564,Z564⟩,⟨(R u65 Z1698 65),(R Z7178 u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4480 u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z6668 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2083,(R Z7550 u116 116),Z2083,Z2083⟩,Z3385,Z4811⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5283,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),Z6888,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2401,Z3712⟩,⟨⟨Z470,Z5471,Z470,Z470⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z7018 u108 108),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,(R (R Z2743 u54 54) u61 61),(R Z4048 u127 127)⟩,⟨⟨Z625,(R Z5748 u102 102),Z625,Z625⟩,⟨(R Z1762 u100 100),(R Z7274 u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z3058 121),Z4616⟩,⟨⟨Z897,(R Z6744 u108 108),Z897,Z897⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7755 u92 92) u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3454,(R Z4875 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4961,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z999 84),(R Z6777 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2228,Z3534⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5339 u127 127),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u121 Z1265 121),Z6919,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2551 121),Z3778⟩,⟨⟨Z515,Z5549,Z515,Z515⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z7072 u92 92),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R u120 Z2858 120),(R Z4251 u127 127)⟩,⟨⟨Z680,Z5809,Z680,Z680⟩,⟨Z1833,(R Z7354 u92 92),Z1833,Z1833⟩,(R u126 Z3199 126),(R Z4720 u127 127)⟩⟩,⟨⟨⟨Z35,Z5042,Z35,Z35⟩,⟨Z1049,Z6815,Z1049,Z1049⟩,Z2252,Z3589⟩,⟨⟨(R u7 Z335 7),Z5403,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1322,Z6951,Z1322,Z1322⟩,Z2619,Z3830⟩,⟨⟨Z551,(R Z5670 u100 100),Z551,Z551⟩,⟨(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),(R Z7131 u92 92),(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128)⟩,(R u121 Z2955 121),Z4352⟩,⟨⟨Z758,(R Z5865 u127 127),Z758,Z758⟩,⟨(R Z1923 u103 103),(R Z7472 u116 116),(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z3321,Z4782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5221 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,Z6856,Z1121,Z1121⟩,Z2336,Z3658⟩,⟨⟨(R u65 Z427 65),(R Z5450 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R (R Z6988 u88 88) u108 108),Z1384,Z1384⟩,(R Z2664 u116 116),Z3881⟩,⟨⟨Z573,(R Z5715 u102 102),Z573,Z573⟩,⟨(R u65 Z1704 65),(R Z7192 u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3020 57),(R Z4505 u100 100)⟩,⟨⟨(R u65 Z843 65),Z6715,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2100 57),Z7622,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3415,(R (R Z4838 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5298,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z6892,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R Z2453 u79 79) u103 103) u127 127),Z3718⟩,⟨⟨Z479,Z5486,Z479,Z479⟩,⟨(R (R Z1470 u30 30) u61 61),Z7026,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2766,Z4084⟩,⟨⟨Z644,Z5759,Z644,Z644⟩,⟨Z1773,Z7298,Z1773,Z1773⟩,Z3071,Z4643⟩,⟨⟨(R u84 Z904 84),Z6752,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2171,(R Z7801 u116 116),Z2171,Z2171⟩,Z3469,(R Z4893 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4977,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z6793,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,Z2234,Z3548⟩,⟨⟨(R u7 Z304 7),(R (R Z5362 u100 100) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1274 121),Z6924,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2581 u54 54) u58 58),Z3784⟩,⟨⟨Z522,(R Z5565 u127 127),Z522,Z522⟩,⟨(R u126 Z1545 126),(R Z7078 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u57 Z2939 57),Z4275⟩,⟨⟨Z703,Z5826,Z703,Z703⟩,⟨(R Z1841 u40 40),(R Z7359 u92 92),(R Z1841 u40 40),(R Z1841 u40 40)⟩,(R u126 Z3208 126),Z4737⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5050 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1073,Z6822,Z1073,Z1073⟩,Z2262,Z3595⟩,⟨⟨(R u7 Z340 7),Z5410,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1339,(R Z6957 u116 116),Z1339,Z1339⟩,Z2634,Z3840⟩,⟨⟨Z555,(R (R Z5679 u100 100) u127 127),Z555,Z555⟩,⟨(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128),(R Z7150 u116 116),(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128)⟩,(R u121 Z2959 121),(R Z4376 u100 100)⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z6032,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7508 u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3352,Z4793⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5253 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u88 88),(R Z6865 u108 108),(R Z1126 u88 88),(R Z1126 u88 88)⟩,Z2346,Z3671⟩,⟨⟨Z436,(R Z5459 u102 102),Z436,Z436⟩,⟨(R Z1389 u92 92),(R (R Z6997 u92 92) u108 108),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2674,Z3988⟩,⟨⟨(R Z593 u92 92),(R (R Z5724 u102 102) u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1726,Z7229,Z1726,Z1726⟩,(R u57 Z3030 57),(R Z4539 u102 102)⟩,⟨⟨(R u65 Z851 65),(R Z6727 u108 108),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2117 121),(R Z7645 u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428,(R Z4857 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5306 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z6897 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2507,Z3729⟩,⟨⟨Z484,(R Z5498 u127 127),Z484,Z484⟩,⟨Z1484,(R Z7043 u92 92),Z1484,Z1484⟩,Z2771,(R Z4120 u127 127)⟩,⟨⟨Z650,Z5774,Z650,Z650⟩,⟨Z1791,Z7320,Z1791,Z1791⟩,(R u64 Z3089 64),Z4679⟩,⟨⟨Z915,Z6758,Z915,Z915⟩,(R Z2186 u108 108),Z3473,(R Z4903 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5015,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1024,Z6803,Z1024,Z1024⟩,(R Z2238 u108 108),Z3566⟩,⟨⟨(R u7 Z309 7),Z5376,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1280 121),(R Z6930 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2586 u54 54) u58 58),Z3803⟩,⟨⟨(R Z541 u79 79),Z5579,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1565,(R Z7085 u92 92),Z1565,Z1565⟩,(R u57 Z2946 57),Z4292⟩,⟨⟨(R u7 Z713 7),Z5833,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1876,(R Z7368 u116 116),Z1876,Z1876⟩,(R u64 Z3220 64),Z4745⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5198,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R Z6827 u116 116),Z1077,Z1077⟩,Z2295,Z3613⟩,⟨⟨(R u1 Z392 1),(R Z5417 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,Z6973,Z1347,Z1347⟩,Z2655,Z3859⟩,⟨⟨Z559,(R (R Z5697 u100 100) u127 127),Z559,Z559⟩,⟨(R u65 Z1689 65),(R Z7159 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2963 121),Z4416⟩,⟨⟨(R u112 Z797 112),Z6138,(R u112 Z797 112),(R u112 Z797 112)⟩,⟨(R u7 Z1993 7),(R (R Z7518 u88 88) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3372,(R Z4802 u102 102)⟩⟩,⟨⟨⟨Z141,(R (R Z5267 u102 102) u127 127),Z141,Z141⟩,⟨(R u7 Z1132 7),Z6884,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2384 126),Z3679⟩,⟨⟨Z456,Z5464,Z456,Z456⟩,⟨Z1397,Z7009,Z1397,Z1397⟩,Z2719,Z4028⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5741 u102 102),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1758,(R (R Z7244 u88 88) u108 108),Z1758,Z1758⟩,(R u57 Z3034 57),Z4583⟩,⟨⟨Z864,Z6733,Z864,Z864⟩,⟨(R u121 Z2125 121),(R (R (R Z7693 u88 88) u92 92) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3445,(R Z4867 u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5315 u100 100),Z247,Z247⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z6901,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,(R u121 Z2535 121),Z3737⟩,⟨⟨Z489,(R Z5508 u127 127),Z489,Z489⟩,⟨Z1496,Z7054,Z1496,Z1496⟩,(R u126 (R u120 Z2809 120) 126),(R Z4208 u100 100)⟩,⟨⟨Z654,Z5781,Z654,Z654⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z7333 u92 92),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z4692 u127 127)⟩,⟨⟨(R Z942 u20 20),Z6766,(R Z942 u20 20),(R Z942 u20 20)⟩,Z2194,Z3503,(R Z4936 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4951 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z950 84),Z6772,(R u84 Z950 84),(R u84 Z950 84)⟩,Z2212,Z3530⟩,⟨⟨Z269,(R Z5328 u100 100),Z269,Z269⟩,⟨(R u57 Z1239 57),Z6910,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2547 121),Z3763⟩,⟨⟨Z496,(R Z5537 u102 102),Z496,Z496⟩,⟨(R u126 Z1533 126),(R Z7064 u108 108),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2848 u56 56),Z4240⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5795 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1827,(R Z7346 u88 88),Z1827,Z1827⟩,(R u126 (R u121 Z3157 121) 126),(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5027,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,Z6809,Z1041,Z1041⟩,Z2246,Z3574⟩,⟨⟨(R u71 Z325 71),(R Z5389 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6937,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2611,Z3823⟩,⟨⟨Z547,(R (R Z5661 u100 100) u102 102),Z547,Z547⟩,⟨(R u96 Z1584 96),Z7112,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u121 Z2952 121),(R Z4328 u102 102)⟩,⟨⟨(R u7 Z722 7),(R Z5859 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z7451 u92 92) u116 116),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,Z3317,(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5211 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z6846 u92 92) u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2320 u46 46) u61 61),Z3649⟩,⟨⟨(R u65 Z421 65),(R Z5430 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1365,Z6981,Z1365,Z1365⟩,(R Z2661 u116 116),Z3868⟩,⟨⟨Z565,(R (R Z5704 u100 100) u127 127),Z565,Z565⟩,⟨(R u65 Z1700 65),(R Z7184 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4484 u100 100)⟩,⟨⟨(R u1 Z817 1),(R (R Z6694 u108 108) u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2086 57),Z7569,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3388,(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5284 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1143 7),Z6889,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2412,Z3713⟩,⟨⟨Z472,(R Z5472 u127 127),Z472,Z472⟩,⟨Z1447,(R Z7020 u116 116),Z1447,Z1447⟩,(R (R Z2744 u54 54) u61 61),Z4060⟩,⟨⟨Z631,(R (R Z5749 u102 102) u127 127),Z631,Z631⟩,⟨(R Z1763 u102 102),Z7293,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z3059 121),(R Z4619 u127 127)⟩,⟨⟨(R u84 Z901 84),Z6745,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7757 u92 92) u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3455,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4964,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R Z6783 u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,Z2230,Z3545⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z5354 u100 100),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u121 Z1268 121),Z6920,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2556,Z3780⟩,⟨⟨Z517,(R Z5550 u127 127),Z517,Z517⟩,⟨(R u126 (R u96 Z1541 96) 126),Z7073,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R (R Z2877 u103 103) u127 127),(R Z4252 u127 127)⟩,⟨⟨Z683,(R Z5810 u127 127),Z683,Z683⟩,⟨Z1834,(R Z7355 u92 92),Z1834,Z1834⟩,(R u126 Z3204 126),(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5045,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1058,Z6817,Z1058,Z1058⟩,Z2256,Z3591⟩,⟨⟨(R u7 Z336 7),Z5406,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1331,Z6952,Z1331,Z1331⟩,Z2620,Z3833⟩,⟨⟨Z552,(R (R Z5671 u100 100) u127 127),Z552,Z552⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R Z7133 u92 92) u108 108),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,(R u121 Z2956 121),Z4356⟩,⟨⟨Z769,(R Z5868 u127 127),Z769,Z769⟩,⟨Z1931,(R (R Z7484 u108 108) u116 116),Z1931,Z1931⟩,Z3325,(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5233,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u88 88),Z6857,(R Z1123 u88 88),(R Z1123 u88 88)⟩,Z2342,Z3663⟩,⟨⟨(R u65 Z428 65),(R Z5452 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,(R (R Z6990 u88 88) u116 116),Z1385,Z1385⟩,Z2665,Z3884⟩,⟨⟨Z574,(R (R Z5716 u102 102) u127 127),Z574,Z574⟩,⟨Z1712,(R Z7198 u108 108),Z1712,Z1712⟩,(R u57 Z3021 57),(R Z4508 u100 100)⟩,⟨⟨(R u65 Z845 65),Z6723,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2102 57),(R (R Z7639 u88 88) u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3422,(R Z4843 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5301,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),Z6893,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u112 (R u104 Z2489 104) 112),Z3719⟩,⟨⟨Z481,(R Z5487 u127 127),Z481,Z481⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z7036 u116 116),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2767,Z4108⟩,⟨⟨(R Z646 u79 79),(R Z5760 u127 127),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1787,Z7299,Z1787,Z1787⟩,(R u64 Z3078 64),Z4644⟩,⟨⟨(R u84 Z905 84),(R Z6753 u88 88),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2180,(R (R Z7813 u108 108) u116 116),Z2180,Z2180⟩,Z3470,Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4978 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),Z6794,(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,Z2235,Z3550⟩,⟨⟨(R u7 Z305 7),(R Z5368 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),Z6925,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2582 u54 54) u58 58),Z3793⟩,⟨⟨Z529,Z5572,Z529,Z529⟩,⟨(R u126 Z1546 126),Z7079,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2940 57),Z4276⟩,⟨⟨Z704,(R Z5827 u127 127),Z704,Z704⟩,⟨Z1842,(R (R Z7360 u92 92) u116 116),Z1842,Z1842⟩,(R u126 Z3209 126),(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5052,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1074,Z6823,Z1074,Z1074⟩,(R Z2264 u48 48),Z3596⟩,⟨⟨(R u7 Z342 7),(R Z5411 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1340 u92 92),Z6965,(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2637,Z3841⟩,⟨⟨Z556,(R Z5685 u100 100),Z556,Z556⟩,⟨(R u1 Z1663 1),Z7152,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2960 121),Z4404⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z6054,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z7510 u116 116),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3353,Z4797⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5256 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,Z6868,Z1127,Z1127⟩,Z2347,Z3674⟩,⟨⟨Z440,(R Z5460 u102 102),Z440,Z440⟩,⟨(R Z1390 u92 92),(R (R Z6999 u92 92) u116 116),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2680,(R Z4004 u100 100)⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z5727 u102 102),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1729,(R Z7234 u108 108),Z1729,Z1729⟩,(R u57 Z3031 57),(R Z4547 u102 102)⟩,⟨⟨(R u65 Z853 65),Z6728,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2119 121),(R (R Z7648 u92 92) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430,(R (R Z4858 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5308,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),Z6898,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2509 57),Z3730⟩,⟨⟨Z486,Z5501,Z486,Z486⟩,⟨Z1485,Z7046,Z1485,Z1485⟩,(R u126 (R u120 Z2800 120) 126),Z4191⟩,⟨⟨(R Z651 u79 79),Z5777,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1805,Z7326,Z1805,Z1805⟩,(R u64 Z3090 64),Z4687⟩,⟨⟨Z917,(R Z6760 u108 108),Z917,Z917⟩,Z2187,Z3498,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5016,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R Z6804 u116 116),Z1027,Z1027⟩,(R Z2239 u108 108),Z3568⟩,⟨⟨(R u7 Z314 7),Z5380,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1282,Z6931,Z1282,Z1282⟩,Z2596,Z3805⟩,⟨⟨Z543,(R Z5580 u127 127),Z543,Z543⟩,⟨Z1566,(R Z7093 u116 116),Z1566,Z1566⟩,(R u57 Z2947 57),Z4299⟩,⟨⟨(R u7 Z714 7),(R Z5834 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,(R (R Z7393 u108 108) u116 116),Z1879,Z1879⟩,(R u64 Z3221 64),Z4747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5203,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R Z6832 u88 88),Z1079,Z1079⟩,Z2310,Z3620⟩,⟨⟨(R u1 Z398 1),(R Z5419 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,Z6976,Z1349,Z1349⟩,Z2656,Z3861⟩,⟨⟨Z560,(R Z5698 u100 100),Z560,Z560⟩,⟨(R u65 Z1692 65),(R (R Z7168 u108 108) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2964 121),(R Z4419 u127 127)⟩,⟨⟨(R u112 (R u96 Z800 96) 112),(R Z6538 u92 92),(R u112 (R u96 Z800 96) 112),(R u112 (R u96 Z800 96) 112)⟩,⟨(R u7 Z1995 7),(R (R Z7520 u88 88) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3373,Z4803⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5272,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),Z6885,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 (R u112 Z2386 112) 126),Z3707⟩,⟨⟨Z459,Z5465,Z459,Z459⟩,⟨Z1398,Z7010,Z1398,Z1398⟩,Z2735,Z4041⟩,⟨⟨Z599,(R (R Z5742 u102 102) u127 127),Z599,Z599⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z7251 u92 92),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u121 Z3046 121),Z4584⟩,⟨⟨Z882,(R Z6738 u92 92),Z882,Z882⟩,⟨(R u121 Z2126 121),(R (R (R Z7695 u88 88) u92 92) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3447,Z4870⟩⟩,⟨⟨⟨Z262,Z5317,Z262,Z262⟩,⟨(R (R Z1205 u20 20) u56 56),Z6903,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u121 Z2538 121),Z3738⟩,⟨⟨Z490,(R (R Z5521 u100 100) u102 102),Z490,Z490⟩,⟨Z1497,Z7056,Z1497,Z1497⟩,(R u126 (R u120 Z2813 120) 126),(R Z4211 u102 102)⟩,⟨⟨Z657,(R Z5782 u127 127),Z657,Z657⟩,⟨(R Z1817 u103 103),Z7334,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R (R Z3120 u92 92) u108 108) u128 128),Z4696⟩,⟨⟨Z943,Z6767,Z943,Z943⟩,Z2196,Z3505,Z4937⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21432 ok21432)
