import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s34237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 918839889180065844) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 6051207670890045292552) (lf 4765294659) (lf 4765294659)) (node (lf 6376071201) (lf 7453250305681208459296) (lf 6376071201) (lf 6376071201))) (node (node (lf 81000834017453136398098442) (lf 3440987) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1044936280432230536) (lf 1035947773948379226) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535120453701) (lf 6124985642184786214924) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 7305703380186586021930) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7822230220957885309074) (lf 981883680853491723) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282405043) (lf 1103475376589717516) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301387) (lf 7453340366678639755276) (lf 121510062301387) (lf 121510062301387)) (lf 1958119)) (node (node (lf 102814874558611) (lf 1117002668951797784) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719513) (lf 134701315194918) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653250196) (lf 6493974572352735019030) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16040845503))) (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 1117019163505508404) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 7010483398720960593928) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 8191237162221244547104) (lf 15504023779) (lf 15504023779))) (node (node (lf 2214731789) (lf 3309929) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 1117009269511323724) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 6493929530858903093260) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712016103) (lf 7674728341350577111096) (lf 16712016103) (lf 16712016103))) (node (node (lf 14429642899) (lf 125357211287563) (lf 14429642899) (lf 14429642899)) (node (lf 11363446580124630417428) (lf 1103490770289606676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8707800064226900869260) (lf 6125012668180596998164) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 811091)) (node (node (lf 1279039888305586188) (lf 1116991674103791644) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814563866) (lf 1103503966308384816) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1108007568553853078) (lf 6494019608349008805910) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3260681))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 900825491073204282) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840344261) (lf 6494019600652427411464) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603336999258325028) (lf 7305703376888051138596) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14161191059) (lf 3473779) (lf 14161191059) (lf 14161191059)) (node (lf 103915460010125) (lf 1117019165787209814) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249747652) (lf 6272613637970259607564) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1630363545428901930) (lf 8560181070686570725444) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 48930482233365) (lf 136354072313867) (lf 48930482233365) (lf 48930482233365)) (node (lf 9002857885867424645268) (lf 1103478676064174106) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396576851988690042896) (lf 6272631656766815633428) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2007269)) (node (node (lf 6936696433977169445004) (lf 1117010365801742364) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559197) (lf 1103512763743715396) (lf 12953559197) (lf 12953559197)) (node (lf 1558297154224275530) (lf 6051252716781923729434) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227925))) (node (node (node (lf 9740205138888510980100) (lf 3211601) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880999) (lf 1026930679088971848) (lf 15637880999) (lf 15637880999)) (node (lf 56630687899719) (lf 7674728314962298044424) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616103) (lf 7305739406784581795878) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117108257235091) (lf 810733698323546123) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 1103475376321282056) (lf 7449600047) (lf 7449600047)) (node (lf 129207314768067) (lf 8560036924712169029644) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726093) (lf 8781695128555888640080) (lf 15906726093) (lf 15906726093))) (node (node (lf 101715094446217) (lf 7527046284777389129752) (lf 101715094446217) (lf 101715094446217)) (node (lf 100617327796375) (lf 1103473179177041956) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569923) (lf 8560117993903508357140) (lf 14698569923) (lf 14698569923)) (lf 16577650871)) (node (node (lf 1318945) (lf 136352328155180) (lf 1318945) (lf 1318945)) (node (lf 1581247) (lf 5903588682303826657288) (lf 1581247) (lf 1581247)) (node (lf 999919527894007962) (lf 7453277323980437848090) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440925)))) (node (node (node (node (lf 548869) (lf 3522861) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 1053947878001426484) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 7010438362724686807048) (lf 13624713411) (lf 13624713411)) (node (lf 729169) (lf 8560081971703559094304) (lf 729169) (lf 729169))) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831877675) (lf 136354744238180) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852103) (lf 7010429357724455305228) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076843046387410583718) (lf 7305739408983605051434) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1237015) (lf 136351521865735) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 1103496267310956556) (lf 12550856883) (lf 12550856883)) (node (lf 112713566560397) (lf 7453376395475658784780) (lf 112713566560397) (lf 112713566560397)) (lf 16040960177)) (node (node (lf 14698111123) (lf 7896161310237346398232) (lf 14698111123) (lf 14698111123)) (node (lf 12953526453) (lf 1103478677137915946) (lf 12953526453) (lf 12953526453)) (node (lf 48934106488855) (lf 7453205264187376533526) (lf 48934106488855) (lf 48934106488855)) (lf 15973728446))) (node (node (node (lf 1409359877) (lf 3440955) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 918839889314283574) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 7674566185375712411656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772475619) (lf 936836689329520672) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288473609) (lf 3441003) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 8486529206778466173004) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877828) (lf 7674521151578461880332) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908965) (lf 8560181064089500958776) (lf 1908965) (lf 1908965))) (node (node (lf 18143619768341) (lf 1026930672914726923) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740197) (lf 1103472078725873686) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465227) (lf 693635712381304852) (lf 5436465227) (lf 5436465227)) (lf 2023669)) (node (node (lf 86322065875085) (lf 900825489059938332) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 134702523154488) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106603545) (lf 8560054944608236683286) (lf 48934106603545) (lf 48934106603545)) (lf 3195149))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 1053947878404079674) (lf 12282290339) (lf 12282290339)) (node (lf 125907571875973) (lf 792708307113869320) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 7010591500505180471332) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707655931444491223180) (lf 1117019166055645274) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249747592) (lf 7231844329804901122060) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407546245291) (lf 999906875724726340) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 31338296188937) (lf 1053968763756265483) (lf 31338296188937) (lf 31338296188937)) (node (lf 31339772698647) (lf 134700509888538) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 738671708655091732) (lf 5839167571) (lf 5839167571)) (lf 7986798679)) (node (node (lf 8117414155484147122316) (lf 1117021360918183964) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7084401006900703232156) (lf 1103509465343000646) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122610379350219) (lf 6789122479731647971354) (lf 122610379350219) (lf 122610379350219)) (lf 3211543))) (node (node (node (lf 13490004101) (lf 3391829) (lf 13490004101) (lf 13490004101)) (node (lf 15637815461) (lf 1026932878112227404) (lf 15637815461) (lf 15637815461)) (node (lf 98531217785703672605851654) (lf 891787498916200456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 8191183122324250886182) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 86321931657349) (lf 1053928081825431563) (lf 86321931657349) (lf 86321931657349)) (node (lf 1369121227842879504) (lf 1103489669972656136) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1053962173263995074) (lf 7453250294686092181516) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1941677)) (node (node (lf 828750302635278484) (lf 8412526029114077249560) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651925158) (lf 1103486373316771876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 46734814781461) (lf 882786896731209748) (lf 46734814781461) (lf 46734814781461)) (lf 1121531563521933496)) (node (node (lf 10805813401) (lf 1117009267363840044) (lf 10805813401) (lf 10805813401)) (node (lf 1564855) (lf 6789032397843495747592) (lf 1564855) (lf 1564855)) (node (lf 14832804045) (lf 855768597501820954) (lf 14832804045) (lf 14832804045)) (lf 3244321)))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 1117004869854134324) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161600707) (lf 8559964864919107715080) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 7674674284960909033504) (lf 1859683) (lf 1859683))) (node (node (lf 112161730035853) (lf 3424613) (lf 112161730035853) (lf 112161730035853)) (node (lf 129204227498147) (lf 1117004871196311624) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933166964745) (lf 7674512144379207122956) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498697) (lf 882798991359115306) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10256777044238889312262) (lf 105565598990347) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12550824083) (lf 1103464382010146836) (lf 12550824083) (lf 12550824083)) (node (lf 130306155323589) (lf 8781559983183671934988) (lf 130306155323589) (lf 130306155323589)) (lf 15906709713)) (node (node (lf 1286173) (lf 1117012564556595224) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 1103490771766001706) (lf 12953526425) (lf 12953526425)) (node (lf 103367511405016791359471638) (lf 6272631657866327261206) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293443))) (node (node (node (lf 2483134469) (lf 3162431) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 1117002670965063734) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115943860034904068) (lf 6493992579054663139336) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772442787) (lf 6789167521225479897124) (lf 15772442787) (lf 15772442787))) (node (node (lf 5436219409) (lf 3162479) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292645) (lf 8634040113371674230868) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 6789095450437302304780) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016073) (lf 8191291218610912624696) (lf 16712016073) (lf 16712016073))) (node (node (lf 18143619768329) (lf 1053954470104891403) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447589) (lf 1103486372377247766) (lf 103916265447589) (lf 103916265447589)) (node (lf 5302214727) (lf 6493974571253223391252) (lf 5302214727) (lf 5302214727)) (lf 2023651)) (node (node (lf 121506572230797) (lf 1026926278626541596) (lf 121506572230797) (lf 121506572230797)) (node (lf 846779546229620890) (lf 134702925807678) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 5973385289) (lf 7453313350578433622038) (lf 5973385289) (lf 5973385289)) (lf 3326221))) (node (node (node (lf 73735) (lf 3408201) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 1117009268303364154) (lf 11879637157) (lf 11879637157)) (node (lf 125908377182341) (lf 7453313342881852227592) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041039229092) (lf 8560181053094384680996) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 1117021365884239974) (lf 3288719403) (lf 3288719403)) (node (lf 58829979639883) (lf 6272631652368769122316) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207851638955) (lf 936857580050448454) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84628054252200188107210772) (lf 6641530511643681980440) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 65425170161687) (lf 1103478676466827296) (lf 65425170161687) (lf 65425170161687)) (node (lf 5839151123) (lf 6789167512429386874900) (lf 5839151123) (lf 5839151123)) (lf 16712130791)) (node (node (lf 1564833) (lf 6863008545114027376684) (lf 1564833) (lf 1564833)) (node (lf 174826577149998) (lf 1103509466014089296) (lf 174826577149998) (lf 174826577149998)) (node (lf 122610245066955) (lf 720660608680460314) (lf 122610245066955) (lf 122610245066955)) (lf 3326231))) (node (node (node (lf 221195) (lf 3539285) (lf 221195) (lf 221195)) (node (lf 12416589961) (lf 981901279884951636) (lf 12416589961) (lf 12416589961)) (node (lf 127008023060679) (lf 8560226073697495678984) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 7453376409769309945894) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117108257235077) (lf 105564659351563) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460909) (lf 134699301928968) (lf 12953460909) (lf 12953460909)) (node (lf 44535388921869) (lf 8781415867995595816972) (lf 44535388921869) (lf 44535388921869)) (lf 1957999)) (node (node (lf 1269787) (lf 864793393237540888) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 134701180977188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531270608053633044) (lf 909808494495481876) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007229)) (node (node (lf 105563922071704) (lf 1117019162968637484) (lf 105563922071704) (lf 105563922071704)) (node (lf 106115691389089) (lf 5903624711100845686792) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826911) (lf 6272631663363885400096) (lf 1826911) (lf 1826911)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 1117012566435643444) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 6051252706886319079432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806307) (lf 855771896036704288) (lf 6778806307) (lf 6778806307))) (node (node (lf 647185) (lf 3359079) (lf 647185) (lf 647185)) (node (lf 128654404575394) (lf 1117012567777820744) (lf 128654404575394) (lf 128654404575394)) (node (lf 44535120437257) (lf 8781316788803793485836) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608659657) (lf 828759094365454384) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12282175639) (lf 136351924568075) (lf 12282175639) (lf 12282175639)) (node (lf 31339638579221) (lf 1103475377126588436) (lf 31339638579221) (lf 31339638579221)) (node (lf 121509793800333) (lf 6493929535256949604372) (lf 121509793800333) (lf 121509793800333)) (lf 130857723297968)) (node (node (lf 18143888187405) (lf 864785696924467228) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 1103486374122078256) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951430) (lf 738672808166719510) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 1117012566569861174) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 6789149491433807593480) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139264549) (lf 7674611236765148987428) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 103915460059277) (lf 1117019165652992084) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107132035269) (lf 7453178237092054122508) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 8781695115361749106744) (lf 1925227) (lf 1925227))) (node (node (lf 48929945346057) (lf 1053958868151468043) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857885867424759972) (lf 1103503964563554326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7449731143) (lf 7453205263087864905748) (lf 7449731143) (lf 7449731143)) (lf 1859763)) (node (node (lf 103914654638221) (lf 1117002669220233244) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107373) (lf 1103496271069052996) (lf 12685107373) (lf 12685107373)) (node (lf 12691760790363645214744) (lf 855766398478565398) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260687))) (node (node (node (lf 1122313) (lf 3440973) (lf 1122313) (lf 1122313)) (node (lf 12416589991) (lf 1117019163908161594) (lf 12416589991) (lf 12416589991)) (node (lf 8412670170696942895236) (lf 7231979435594699227144) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 6789167522324991524902) (lf 1892455) (lf 1892455))) (node (node (lf 83418980732527781374738436) (lf 981868287690473483) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 1103466580228128776) (lf 3154468903) (lf 3154468903)) (node (lf 99740291233317385788735498) (lf 8560027917512914272268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1062978719843958954) (lf 1044943972181147718) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 88520954929289) (lf 8043483061248158040088) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104703966975552176150) (lf 1103496268653133856) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 7231952420594004721684) (lf 14295916691) (lf 14295916691)) (lf 2023639)) (node (node (lf 1826971) (lf 954868685662224428) (lf 1826971) (lf 1826971)) (node (lf 12953575611) (lf 1103509466953613406) (lf 12953575611) (lf 12953575611)) (node (lf 999920078253867210) (lf 7231889373497756303386) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162395))) (node (node (node (lf 42334217805837) (lf 3490135) (lf 42334217805837) (lf 42334217805837)) (node (lf 828759099600830600) (lf 981902379396579414) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035945575462789314) (lf 5534689831825006821388) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 131407143526599) (lf 8781559997477323096102) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117110136348821) (lf 837768490630152203) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 1103463281961631756) (lf 1466419) (lf 1466419)) (node (lf 1495239061920104460) (lf 7453313345080875483148) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1648378493358686254)) (node (node (lf 10404368996933625331722) (lf 1035933477612863512) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 106115288719541) (lf 1103483074916057126) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653364932) (lf 1044916484390453268) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 134156258083004)) (node (node (lf 2886000675) (lf 1116992775226048564) (lf 2886000675) (lf 2886000675)) (node (lf 869299194305052832) (lf 6789068426640514777096) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1827035) (lf 8560027928508030550048) (lf 1827035) (lf 1827035)) (lf 3309863))))) (node (node (node (node (node (lf 90117) (lf 3375405) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 954868686199095348) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 6272568599774962565128) (lf 5033730115) (lf 5033730115)) (node (lf 778321) (lf 8560054950105794822176) (lf 778321) (lf 778321))) (node (node (lf 95118293049477) (lf 3473755) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936280432214152) (lf 136354073149530) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 48933166964805) (lf 6272559594774731063308) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394310) (lf 7453277332776530870314) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7822230218758660702340) (lf 1026919677798285323) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550840499) (lf 1103478675124649996) (lf 12550840499) (lf 12550840499)) (node (lf 130306155323595) (lf 855760900920426508) (lf 130306155323595) (lf 130306155323595)) (lf 16040943847)) (node (node (lf 120407060603027) (lf 8043699234030272217112) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639129) (lf 1103503965637296166) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 6789122477532624715798) (lf 1761367) (lf 1761367)) (lf 16510730462))) (node (node (node (lf 1597603) (lf 3277113) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 1117021362528796724) (lf 11611185315) (lf 11611185315)) (node (lf 55530505183301) (lf 7231844327605877866504) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772459235) (lf 7674737335355692335136) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288473613) (lf 3342697) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 1117010369022967884) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 6789077436038792790028) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257865) (lf 882806687940509752) (lf 15638257865) (lf 15638257865))) (node (node (lf 14429905047) (lf 126456722931723) (lf 14429905047) (lf 14429905047)) (node (lf 1387137825643986964) (lf 134700107235348) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8707854109071898132620) (lf 6789095454835348815892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811059)) (node (node (lf 88521223397525) (lf 1116992773615435804) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414162721943142426) (lf 1103489673193881656) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798001593970114710) (lf 6789167513528898502678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 954868686601748538) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342661) (lf 6789167505832317108232) (lf 112713432342661) (lf 112713432342661)) (node (lf 1603338648727093284) (lf 7453277329477995986980) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 10403111059) (lf 3506547) (lf 10403111059) (lf 10403111059)) (node (lf 130303739076749) (lf 1117021364810498134) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 6493974566855176880140) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1630361895557480490) (lf 936856480538820676) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 31337759285257) (lf 1035953265466703883) (lf 31337759285257) (lf 31337759285257)) (node (lf 1499191) (lf 1103486372645683226) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 6493992585651732906004) (lf 14027432137) (lf 14027432137)) (lf 2007253)) (node (node (lf 8117288054694580748428) (lf 1117012564825030684) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685058221) (lf 1103496271203270726) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224275482) (lf 6125039693076896153626) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293461))) (node (node (node (lf 9740205143286557491204) (lf 3244369) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637733513) (lf 1053952276853243976) (lf 15637733513) (lf 15637733513)) (node (lf 56630687883331) (lf 882780299661443080) (lf 56630687883331) (lf 56630687883331)) (node (lf 65427989127207) (lf 7453313359374526644262) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 99516339626131) (lf 837755296490422283) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 1103478674856214536) (lf 1450033) (lf 1450033)) (node (lf 119860459299010) (lf 6789167508031340363788) (lf 119860459299010) (lf 119860459299010)) (lf 15906726061)) (node (node (lf 101715631349897) (lf 7822194189957278826520) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015642742935) (lf 1103475378200330276) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569875) (lf 855765298966937620) (lf 14698569875) (lf 14698569875)) (lf 136905708437736)) (node (node (lf 2214830105) (lf 7822320301741961707564) (lf 2214830105) (lf 2214830105)) (node (lf 12819325111) (lf 6051162634893771505672) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 7674674281662374150170) (lf 14832853205) (lf 14832853205)) (lf 3473693)))) (node (node (node (node (lf 155659) (lf 3178801) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 136352328220724) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 7231799291609604079624) (lf 14161584323) (lf 14161584323)) (node (lf 5973352481) (lf 7231952427191074488352) (lf 5973352481) (lf 5973352481))) (node (node (lf 94568470126724) (lf 3514795) (lf 94568470126724) (lf 94568470126724)) (node (lf 90067113590792198824411146) (lf 1053968769527660646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874311) (lf 7231790286609372577804) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 828755795830571050) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47832447000599) (lf 136351521865739) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 134699570364428) (lf 12282388643) (lf 12282388643)) (node (lf 121509793849485) (lf 8560181039900245147660) (lf 121509793849485) (lf 121509793849485)) (lf 16040927441)) (node (node (lf 14698373275) (lf 8412670144302153367576) (lf 14698373275) (lf 14698373275)) (node (lf 106115288703129) (lf 1103483075184492586) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232641372183) (lf 7674566193072293806102) (lf 52232641372183) (lf 52232641372183)) (lf 135255903944894))) (node (node (node (lf 2483101701) (lf 3473723) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 954868686333313078) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 720650713075810312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 6789149506826970382372) (lf 15504007363) (lf 15504007363))) (node (node (lf 5435957257) (lf 3457387) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510458404) (lf 1117018065604477004) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99135754527527676485861384) (lf 675616915825278988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899593) (lf 8781541992974418231352) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13745439023113) (lf 1035937872303685643) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973740181) (lf 1103473178237517846) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465223) (lf 6051252713483388846100) (lf 5436465223) (lf 5436465223)) (lf 2007267)) (node (node (lf 103914386186389) (lf 918839887569453084) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221098) (lf 1103503966845255736) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 5973401673) (lf 792716003695263766) (lf 5973401673) (lf 5973401673)) (lf 3244301))) (node (node (node (lf 13221666949) (lf 3260743) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 136352328269882) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 8560081958509419560968) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474179749) (lf 828752497295687716) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486540) (lf 1117021365078933594) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249731208) (lf 7305631306099873546252) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407411962059) (lf 1044942872669519940) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 48930482233353) (lf 136354877718539) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307680279) (lf 1103503964831989786) (lf 34638307680279) (lf 34638307680279)) (node (lf 6107603027) (lf 6789149498030877360148) (lf 6107603027) (lf 6107603027)) (lf 7986798647)) (node (node (lf 8117414157133615890572) (lf 864790096044785708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564735) (lf 1103512763877933126) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 7010483408616565243930) (lf 122610379350171) (lf 122610379350171)) (lf 3227927))) (node (node (node (lf 13490135177) (lf 3424597) (lf 13490135177) (lf 13490135177)) (node (lf 12416491657) (lf 1053954475876499532) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821732469624815622) (lf 8560181037701221892104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 8560118003799113007142) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 99516339658901) (lf 136349911056391) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369121227842879504) (lf 1103490769484300296) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 128657491845314) (lf 7674611223571009454092) (lf 128657491845314) (lf 128657491845314)) (lf 15906676941)) (node (node (lf 828746454143238280) (lf 1116991673835356184) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 1103489671851704356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 891794095985967124) (lf 48933972254741) (lf 48933972254741)) (lf 136905574121656)) (node (node (lf 12953329821) (lf 1117010366875484204) (lf 12953329821) (lf 12953329821)) (node (lf 106115691421881) (lf 7231754255613330292744) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832803997) (lf 8560145018799807512602) (lf 14832803997) (lf 14832803997)) (lf 3277089)))) (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (node (lf 55528357404707) (lf 8412670159695316156468) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235342531) (lf 5903651732698609958920) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 828750298272432160) (lf 6913040483) (lf 6913040483))) (node (node (lf 918828892453707908) (lf 3457381) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 129205167038635) (lf 7896161336625625464904) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259986953) (lf 666609716570521612) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 891806190613872682) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10256777044238822162438) (lf 954865381221548043) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 6863008549520194945170) (lf 1103469879568367636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724033677) (lf 8781695091172493295628) (lf 114912724033677) (lf 114912724033677)) (lf 15906513073)) (node (node (lf 18143888236565) (lf 1117018062114816024) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 1103496269324222506) (lf 16711688377) (lf 16711688377)) (node (lf 122609976631495) (lf 6493992586751244533782) (lf 122609976631495) (lf 122609976631495)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 3277119) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 1117004869988352054) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342723) (lf 6789140484234552836104) (lf 112713432342723) (lf 112713432342723)) (node (lf 8634112179769926238370) (lf 7010528450110397169700) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 103915728511147) (lf 1117010369559838804) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107132035271) (lf 7010456379322219577356) (lf 128107132035271) (lf 128107132035271)) (node (lf 2040041) (lf 999900278654959672) (lf 2040041) (lf 2040041))) (node (node (lf 31338296188951) (lf 136353132675083) (lf 31338296188951) (lf 31338296188951)) (node (lf 103916265447573) (lf 1103489670912180246) (lf 103916265447573) (lf 103916265447573)) (node (lf 6375989323) (lf 6789122476433113088020) (lf 6375989323) (lf 6375989323)) (lf 2023635)) (node (node (lf 88521223348365) (lf 1053947876390813724) (lf 88521223348365) (lf 88521223348365)) (node (lf 855786745484361882) (lf 1103509464806129726) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385241) (lf 7674674279463350894614) (lf 5973385241) (lf 5973385241)) (lf 3162383))) (node (node (node (lf 188423) (lf 3490121) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 1117010367815008314) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172896167502018) (lf 7674674271766769500168) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003056068993060733092) (lf 7674755351953225105444) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 46732801155093) (lf 105563317010439) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 1103458883646619656) (lf 3288719399) (lf 3288719399)) (node (lf 58829979607107) (lf 7305649320498383061004) (lf 58829979607107) (lf 58829979607107)) (node (lf 1071986469458690250) (lf 8560226107782356140102) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 88520954929301) (lf 864776900562878488) (lf 88520954929301) (lf 88520954929301)) (node (lf 65424633159703) (lf 1103483074513403936) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 765693306419363860) (lf 14430150867) (lf 14430150867)) (lf 16712130775)) (node (node (lf 1826977) (lf 1116992774689177644) (lf 1826977) (lf 1826977)) (node (lf 174826577117230) (lf 134705073340504) (lf 174826577117230) (lf 174826577117230)) (node (lf 122610245066907) (lf 7231862351899992031258) (lf 122610245066907) (lf 122610245066907)) (lf 3408153))) (node (node (node (lf 352267) (lf 3359063) (lf 352267) (lf 352267)) (node (lf 15637881009) (lf 1026937276158738516) (lf 15637881009) (lf 15637881009)) (node (lf 127008023044291) (lf 999873890375893000) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 7674737338654227218470) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 117110136316053) (lf 900814488306286603) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450157) (lf 1103503963624030216) (lf 1450157) (lf 1450157)) (node (lf 42336231399437) (lf 792710506137124876) (lf 42336231399437) (lf 42336231399437)) (lf 61030076833871)) (node (node (lf 32437539397651) (lf 7527109335172172431384) (lf 32437539397651) (lf 32437539397651)) (node (lf 1515577) (lf 1103503965503078436) (lf 1515577) (lf 1515577)) (node (lf 1531272257522401300) (lf 936830092259754004) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1941725)) (node (node (lf 1335331) (lf 1117021361991925804) (lf 1335331) (lf 1335331)) (node (lf 106115557171361) (lf 6051198663690790535176) (lf 106115557171361) (lf 106115557171361)) (node (lf 6376087639) (lf 6493992592248802672672) (lf 6376087639) (lf 6376087639)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 1335429) (lf 1335429)) (node (lf 55528357404677) (lf 8634103146174271488052) (lf 55528357404677) (lf 55528357404677)) (node (lf 1613893) (lf 6272613635771236352008) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 7453367399271520305184) (lf 7181492323) (lf 7181492323))) (node (node (lf 647215) (lf 3408231) (lf 647215) (lf 647215)) (node (lf 128655344107691) (lf 1117018065336041544) (lf 128655344107691) (lf 128655344107691)) (node (lf 57730333745221) (lf 5903633720499123699724) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257893) (lf 882802289893998640) (lf 15638257893) (lf 15638257893))) (node (node (lf 14429659287) (lf 116561118134283) (lf 14429659287) (lf 14429659287)) (node (lf 31339638464533) (lf 1103478675661520916) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 6789077440436839301140) (lf 130305886822541) (lf 130305886822541)) (lf 130857723101360)) (node (node (lf 1279039888305635348) (lf 1116987276057215004) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576050203) (lf 1103489672657010736) (lf 34638576050203) (lf 34638576050203)) (node (lf 999917328870719638) (lf 8560027923010472411158) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1117018064128081974) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 7305658325498614562824) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 765702102512386084) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10134659219) (lf 3359091) (lf 10134659219) (lf 10134659219)) (node (lf 130303739125901) (lf 1117021364676280404) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 693631314334793740) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076604459) (lf 8560181067388035842110) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 48932092846103) (lf 136353669611531) (lf 48932092846103) (lf 48932092846103)) (node (lf 9002857885867424759956) (lf 1103509462121775126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7449862223) (lf 7674566191972782178324) (lf 7449862223) (lf 7449862223)) (lf 1728691)) (node (node (lf 121506840682637) (lf 1117004868243521564) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107357) (lf 134703328460868) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 7674728322658879438870) (lf 1794139) (lf 1794139)) (lf 3293455))) (node (node (node (lf 40133852209157) (lf 3457357) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879637129) (lf 1117021362931449914) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172895966150788) (lf 855758701897170952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273482279) (lf 6789194543922755797030) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 83418980840614172431630340) (lf 1053925882802143243) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228243499) (lf 1103469878763061256) (lf 4228243499) (lf 4228243499)) (node (lf 120410282221763) (lf 6789149493632830849036) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071985919098699946) (lf 1071965570348023878) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 101715094462601) (lf 8412417942723020161048) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957927) (lf 134700912541728) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698602707) (lf 7453313349478921994260) (lf 14698602707) (lf 14698602707)) (lf 2023607)) (node (node (lf 1564823) (lf 963875884916981804) (lf 1564823) (lf 1564823)) (node (lf 12953575611) (lf 5460866824533992112136) (lf 12953575611) (lf 12953575611)) (node (lf 999920078253867162) (lf 7453250302382673575962) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195163))) (node (node (node (lf 80999653353768227677749252) (lf 3178841) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044936280432230564) (lf 1053959973434638422) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 126458200129735) (lf 5682263784414951669772) (lf 126458200129735) (lf 126458200129735)) (node (lf 131407143526567) (lf 8560226090190170095654) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117110136283269) (lf 105565196288011) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421747) (lf 1103466580496564236) (lf 3691421747) (lf 3691421747)) (node (lf 1495237412451287052) (lf 7674674273965792755724) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 13503516619794991923246)) (node (node (lf 10404369013426299748362) (lf 136352327991320) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12416639157) (lf 1103486373450989606) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364884) (lf 8560289130689348747284) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16577847519)) (node (node (lf 11208532131) (lf 864793395116589108) (lf 11208532131) (lf 11208532131)) (node (lf 869299194036617376) (lf 7231790284410349322248) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1827031) (lf 6789149504627947126816) (lf 1827031) (lf 1827031)) (lf 3326247))))) (node (node (node (node (node (lf 155653) (lf 3440941) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 981890283963367476) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 6493929528659879837704) (lf 5033746499) (lf 5033746499)) (node (lf 6376005665) (lf 7010555469509138186272) (lf 6376005665) (lf 6376005665))) (node (node (lf 112710479093893) (lf 3490139) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 1035953271506518116) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 6493920523659648335884) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 792726998811541546) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7822230220957683957892) (lf 1035926877187244043) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 1103489670241091596) (lf 12148170915) (lf 12148170915)) (node (lf 114912724082829) (lf 7453367388276404027404) (lf 114912724082829) (lf 114912724082829)) (lf 16040960233)) (node (node (lf 120409073885339) (lf 8633995044390051610648) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622839) (lf 1103509463195516966) (lf 16711622839) (lf 16711622839)) (node (lf 52232775721031) (lf 7010483406417541988374) (lf 52232775721031) (lf 52232775721031)) (lf 16510730430))) (node (node (node (lf 106663500726404) (lf 3309881) (lf 106663500726404) (lf 106663500726404)) (node (lf 12148056227) (lf 864793395250806838) (lf 12148056227) (lf 12148056227)) (node (lf 55531042054213) (lf 7305631303900850290696) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 891800693055733792) (lf 15369789635) (lf 15369789635))) (node (node (lf 5435957261) (lf 3359083) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131661) (lf 8486484170782192386124) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874249) (lf 7231799293808627335180) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016101) (lf 7674737348549831868472) (lf 16712016101) (lf 16712016101))) (node (node (lf 963870386017198226) (lf 16644571143) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1387139475112755220) (lf 1103509461987557396) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8707854107422429315212) (lf 7010456383720266088468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 679987)) (node (node (lf 88521223397517) (lf 864793393505976348) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916399648923) (lf 1103490772705525816) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401685) (lf 7305676347593705472022) (lf 5973401685) (lf 5973401685)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 963875885856505914) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377215173) (lf 7305676339897124077576) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474425541) (lf 792723700276658212) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 12013723795) (lf 3539315) (lf 12013723795) (lf 12013723795)) (node (lf 6936768500368374268044) (lf 1117018066544001114) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 6789122472035066576908) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13355938164155175485482) (lf 8191291225207982391364) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 48929945329673) (lf 136354743484423) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638441930791) (lf 1103489671180615706) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027423944) (lf 6789140490831622602772) (lf 14027423944) (lf 14027423944)) (lf 2007221)) (node (node (lf 8117414157133615939732) (lf 1117018062383251484) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058205) (lf 134703462678598) (lf 12685058205) (lf 12685058205)) (node (lf 1558297154224209946) (lf 6272613645666841002010) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326229))) (node (node (node (lf 9740205143287027277830) (lf 3342673) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589989) (lf 136352865189960) (lf 12416589989) (lf 12416589989)) (node (lf 56630687948871) (lf 8560172030501967134728) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 7674674288259443916838) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117108525670547) (lf 105563585478667) (lf 117108525670547) (lf 117108525670547)) (node (lf 1369121227842879504) (lf 1103483072902791176) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 128656552321218) (lf 7231889365801174908940) (lf 128656552321218) (lf 128656552321218)) (lf 1941733)) (node (node (lf 6789122479188201341064) (lf 1116987275788779544) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135801968320663) (lf 1103478676735262756) (lf 135801968320663) (lf 135801968320663)) (node (lf 8043744303020015894674) (lf 7453367392674450538516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1121531563521933496)) (node (node (lf 2214830097) (lf 1117002670293975084) (lf 2214830097) (lf 2214830097)) (node (lf 12819325111) (lf 6272523563778688778248) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 8560117997202043240474) (lf 14832853197) (lf 14832853197)) (lf 3490077)))) (node (node (node (node (lf 286731) (lf 3211569) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 1117002670830846004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 7453160220494521352200) (lf 15235326147) (lf 15235326147)) (node (lf 729121) (lf 7305739403486046912544) (lf 729121) (lf 729121))) (node (node (lf 112160656171140) (lf 3375461) (lf 112160656171140) (lf 112160656171140)) (node (lf 90068884532267569981440010) (lf 136354878455910) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120453641) (lf 7305577262904345001996) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 7305793452179133595690) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10256632912558071889926) (lf 105565330522123) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388627) (lf 1103503963892465676) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871693) (lf 909804096448970764) (lf 130305886871693) (lf 130305886871693)) (lf 16040927409)) (node (node (lf 120409073868947) (lf 1117009266021662744) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622745) (lf 1103486373719425066) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151174) (lf 720658409657204758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3506491) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 1026926280371372086) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 8560009900915381501960) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007331) (lf 7010510435711887654948) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288604689) (lf 3506539) (lf 3288604689) (lf 3288604689)) (node (lf 1351104630041640972) (lf 1117019165116121164) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455614661) (lf 6125012663782550487052) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016101) (lf 7674755362948341383224) (lf 16712016101) (lf 16712016101))) (node (node (lf 31337759301653) (lf 1026932871938015243) (lf 31337759301653) (lf 31337759301653)) (node (lf 103915996995733) (lf 1103478675795738646) (lf 103915996995733) (lf 103915996995733)) (node (lf 6376005711) (lf 6125039689778361270292) (lf 6376005711) (lf 6376005711)) (lf 2007251)) (node (node (lf 121506572230805) (lf 954868684588482588) (lf 121506572230805) (lf 121506572230805)) (node (lf 855787295844221082) (lf 1103509464403476536) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5973401625) (lf 8560081966206000955414) (lf 5973401625) (lf 5973401625)) (lf 3260685))) (node (node (node (lf 13221798021) (lf 3293511) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 1117002671233499194) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289221) (lf 7231952413996934955016) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497435301) (lf 7453367401470543560740) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709974640019669132) (lf 1117019166726733924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 7453205258689818394636) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 8560199086184591867974) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 48932092911641) (lf 136355146186763) (lf 48932092911641) (lf 48932092911641)) (node (lf 30239992635415) (lf 1103472079396962336) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107619411) (lf 747678907909849108) (lf 6107619411) (lf 6107619411)) (lf 7986667575)) (node (node (lf 1319067) (lf 8633886968994110799916) (lf 1319067) (lf 1319067)) (node (lf 34638576148527) (lf 134703731114058) (lf 34638576148527) (lf 34638576148527)) (node (lf 121510733439179) (lf 7231844337501482516506) (lf 121510733439179) (lf 121510733439179)) (lf 3277079))) (node (node (node (lf 109961364447364) (lf 3473749) (lf 109961364447364) (lf 109961364447364)) (node (lf 15637880997) (lf 136353133625420) (lf 15637880997) (lf 15637880997)) (node (lf 98531217821735768159698950) (lf 8781541966586139164680) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798886) (lf 8781478932684030279718) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117108525703317) (lf 136349911056395) (lf 117108525703317) (lf 117108525703317)) (node (lf 167129056133136) (lf 1103492968507588616) (lf 167129056133136) (lf 167129056133136)) (node (lf 1679437) (lf 765688908372852748) (lf 1679437) (lf 1679437)) (lf 15906676909)) (node (node (lf 828750302635278472) (lf 864791194214252568) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076626847213796245654) (lf 1103490771363348516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531272257522516036) (lf 8560181044298291658772) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2007277)) (node (node (lf 12953329817) (lf 1117012565898772524) (lf 12953329817) (lf 12953329817)) (node (lf 106115691421857) (lf 630578720528236552) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832738461) (lf 7674728324857902694426) (lf 14832738461) (lf 14832738461)) (lf 3195173)))) (node (node (node (node (lf 548899) (lf 3391797) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 1117009267900710964) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 6789095448238279049224) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 8191183119025716002848) (lf 7181475939) (lf 7181475939))) (node (node (lf 139275) (lf 3506533) (lf 139275) (lf 139275)) (node (lf 129205167022243) (lf 1117009269242888264) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933703852101) (lf 8191020978444014092300) (lf 48933703852101) (lf 48933703852101)) (node (lf 197919140249672) (lf 909820589123387434) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 100615582834835) (lf 1035930175722176523) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 1103472078591655956) (lf 1482805) (lf 1482805)) (node (lf 121510062301325) (lf 5903633724897170210836) (lf 121510062301325) (lf 121510062301325)) (lf 15638077617)) (node (node (lf 18143888236557) (lf 1117019161626460184) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 134701583630378) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068487) (lf 6789140491931134230550) (lf 135804653068487) (lf 135804653068487)) (lf 3326211))) (node (node (node (lf 2483200005) (lf 3309887) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 1117009268034928694) (lf 15369281669) (lf 15369281669)) (node (lf 117111478853827) (lf 738665111585325064) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 7305676355290286866468) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3309935) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292621) (lf 1117012568583127124) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 7231817308207136849932) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908937) (lf 1044936275599753272) (lf 1908937) (lf 1908937))) (node (node (lf 48930482233367) (lf 1026937269984591883) (lf 48930482233367) (lf 48930482233367)) (node (lf 101716973625493) (lf 1103490770423824406) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449731147) (lf 7010483405318030360596) (lf 7449731147) (lf 7449731147)) (lf 2023603)) (node (node (lf 103914654638229) (lf 136352328024092) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559227) (lf 1103490773510832196) (lf 12953559227) (lf 12953559227)) (node (lf 48933972287513) (lf 828744800714293270) (lf 48933972287513) (lf 48933972287513)) (lf 3211535))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 1117012566838296634) (lf 11208532105) (lf 11208532105)) (node (lf 7822338331541218279556) (lf 828737104132898824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074083391570215076) (lf 909817290588504100) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 46732801187861) (lf 105563317010443) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 1103463281693196296) (lf 4228259887) (lf 4228259887)) (node (lf 99739700883462732043010058) (lf 7453223273088327909388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458690218) (lf 8781587036667273412678) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 84122774184073) (lf 7526974227183351070744) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855654) (lf 1103486373048336416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698586323) (lf 6789194534027151147028) (lf 14698586323) (lf 14698586323)) (lf 16712130743)) (node (node (lf 1269911) (lf 1116994973712465964) (lf 1269911) (lf 1269911)) (node (lf 1432179320012849198) (lf 134705744511064) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 122610245001371) (lf 6789149501329412243482) (lf 122610245001371) (lf 122610245001371)) (lf 3490073))) (node (node (node (lf 614411) (lf 3408215) (lf 614411) (lf 614411)) (node (lf 15637815433) (lf 1053958873923010644) (lf 15637815433) (lf 15637815433)) (node (lf 117661167575234) (lf 1044909887320686600) (lf 117661167575234) (lf 117661167575234)) (node (lf 135805324288199) (lf 891803991590617126) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 99516339626117) (lf 918828887084204043) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460909) (lf 1103509461182251016) (lf 12953460909) (lf 12953460909)) (node (lf 44535388872717) (lf 8560081960708442816524) (lf 44535388872717) (lf 44535388872717)) (lf 61030076833839)) (node (node (lf 50031738724379) (lf 1116994972370288664) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813337) (lf 1103509463061299236) (lf 31339772813337) (lf 31339772813337)) (node (lf 117112149942421) (lf 8191291198819703324692) (lf 117112149942421) (lf 117112149942421)) (lf 1941693)) (node (node (lf 2617548835) (lf 864791196093300788) (lf 2617548835) (lf 2617548835)) (node (lf 869299194305118384) (lf 6272559592575707807752) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14967070935) (lf 7010501426313609642016) (lf 14967070935) (lf 14967070935)) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 1117018063993864244) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530236715075) (lf 6493974564656153624584) (lf 55530236715075) (lf 55530236715075)) (node (lf 6913024067) (lf 7674728328156437577760) (lf 6913024067) (lf 6913024067))) (node (node (lf 9961593105863934033926) (lf 3457383) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1053944578930204834) (lf 1117019164847685704) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 48933166948361) (lf 6051207673089068548108) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 7305793459875714990136) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782161559) (lf 117660629778443) (lf 118209782161559) (lf 118209782161559)) (node (lf 1387139475112869924) (lf 1103483073708097556) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8707854109071898132676) (lf 675621313871790100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130857454665904)) (node (node (lf 1279039888305635340) (lf 864790094971043868) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414164371814629418) (lf 1103490772168654896) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108007568553951382) (lf 6789149499130388987926) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1117019163639726134) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 8560036922513145774088) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727339076) (lf 8560054952304818077732) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 10403094675) (lf 3391859) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 1117012568717344854) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 6051252709085342334988) (lf 128106595131529) (lf 128106595131529)) (node (lf 1630363545429098570) (lf 7674737355146901635140) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 18143619751945) (lf 136353803845643) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002839869819446395028) (lf 1103469879971020826) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1712209) (lf 720657310145576980) (lf 1712209) (lf 1712209)) (lf 1108019663920054450)) (node (node (lf 103914386137229) (lf 8412670146501176623132) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 1103503967650562116) (lf 12953559221) (lf 12953559221)) (node (lf 52232909840411) (lf 882787996242837526) (lf 52232909840411) (lf 52232909840411)) (lf 3178773))) (node (node (node (lf 9739988966106397196292) (lf 3490125) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815463) (lf 963880284305670216) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172896167501956) (lf 7305793433487435923464) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65428391796839) (lf 7010591501604692099110) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 86321931657363) (lf 136349642588167) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 1103472077786349576) (lf 4228243495) (lf 4228243495)) (node (lf 129206375243971) (lf 7453232280287582666764) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941739) (lf 8781695125257353756746) (lf 1941739) (lf 1941739))) (node (node (lf 88520954912905) (lf 8633778871607937433624) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107859607) (lf 1103503965234642976) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 7674674278363839266836) (lf 14430134467) (lf 14430134467)) (lf 16577781975)) (node (node (lf 1826967) (lf 1026926279700283436) (lf 1826967) (lf 1826967)) (node (lf 12953575607) (lf 5534653800828964536328) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253801626) (lf 7674611231267590848538) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244315))) (node (node (node (lf 81000833945388945089052676) (lf 3342681) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044931881714614408) (lf 136353804714070) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 126458200121538) (lf 5903624713299868942348) (lf 126458200121538) (lf 126458200121538)) (node (lf 135805726941383) (lf 8781587019075087368230) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 6641530511650192507012) (lf 918833285130780683) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 1103469879031496716) (lf 3959857203) (lf 3959857203)) (node (lf 1495239061920055308) (lf 828739303156154380) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16040943847)) (node (node (lf 12550643867) (lf 7822320290746845429784) (lf 12550643867) (lf 12550643867)) (node (lf 101717107974297) (lf 1103490771497566246) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098995421161226388) (lf 7453178242589612261398) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577847487)) (node (node (lf 11476967587) (lf 1116994974249336884) (lf 11476967587) (lf 11476967587)) (node (lf 869298094524989600) (lf 666607517547266056) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 6376071249) (lf 6494019613846566944800) (lf 6376071249) (lf 6376071249)) (lf 3162411))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 1026926280237154356) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 6789077433839769534472) (lf 13356277955) (lf 13356277955)) (node (lf 778273) (lf 792721501253402656) (lf 778273) (lf 778273))) (node (node (lf 112711552835717) (lf 3539291) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827026571307) (lf 1053967670016032868) (lf 58827026571307) (lf 58827026571307)) (node (lf 40136939708425) (lf 6789068428839538032652) (lf 40136939708425) (lf 40136939708425)) (node (lf 8781695141208057757862) (lf 8560081977201117233194) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7822230220957885309060) (lf 1053941275965161483) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 1103490769752735756) (lf 12148170899) (lf 12148170899)) (node (lf 121509793849541) (lf 882782498684698636) (lf 121509793849541) (lf 121509793849541)) (lf 16040960209)) (node (node (lf 12550627475) (lf 1117004867975086104) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297241) (lf 1103512761730449446) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232775720983) (lf 7231844335302459260950) (lf 52232775720983) (lf 52232775720983)) (lf 16510599358))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 1116994974383554614) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 7453205256490795139080) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 909815091565248544) (lf 15369789603) (lf 15369789603))) (node (node (lf 2214731785) (lf 3391851) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 1117012568046256204) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 7453160222693544607756) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 891813887195267128) (lf 15638241481) (lf 15638241481))) (node (node (lf 1253401) (lf 16644571147) (lf 1253401) (lf 1253401)) (node (lf 103916265447603) (lf 1103469879702585366) (lf 103916265447603) (lf 103916265447603)) (node (lf 8707854109071898083468) (lf 7305604288900155785236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1666396739890462770)) (node (node (lf 121506840682651) (lf 1116994972638724124) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015911276715) (lf 1103496270263746616) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106603593) (lf 765694405930991638) (lf 48934106603593) (lf 48934106603593)) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 981890284366020666) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 8560054936911655288840) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425509) (lf 8560081973902582349860) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486564) (lf 8634112174264247173210) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044945627757707400) (lf 7010483400919983849484) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407546245323) (lf 8560226106682844512324) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 48932092846101) (lf 136354743484427) (lf 48932092846101) (lf 48932092846101)) (node (lf 34638441930775) (lf 1103490770692259866) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728595) (lf 7453223277486374420500) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 8117414157133615939724) (lf 1117019161894895644) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 1103503967784779846) (lf 12684992669) (lf 12684992669)) (node (lf 1558295504352788506) (lf 6493974574551758274586) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162391))) (node (node (node (lf 10268778629) (lf 3375445) (lf 10268778629) (lf 10268778629)) (node (lf 11879620745) (lf 954875284074168396) (lf 11879620745) (lf 11879620745)) (node (lf 98530627489893313900199942) (lf 7674737322161552801800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365607) (lf 828753596807315494) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 117110136283283) (lf 1035913683047514123) (lf 117110136283283) (lf 117110136283283)) (node (lf 167129056133164) (lf 1103486371437723656) (lf 167129056133164) (lf 167129056133164)) (node (lf 128657491853515) (lf 7305676342096147333132) (lf 128657491853515) (lf 128657491853515)) (lf 1941709)) (node (node (lf 720660063086346376) (lf 864790094702608408) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7010591510958326464662) (lf 1103483074781839396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 7674728321559367811092) (lf 1744981) (lf 1744981)) (lf 136905708437688)) (node (node (lf 1297054836503805968) (lf 1117004869317263404) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1564859) (lf 6493884492663606050824) (lf 1564859) (lf 1564859)) (node (lf 14832853149) (lf 7453340374375221149722) (lf 14832853149) (lf 14832853149)) (lf 3522845)))) (node (node (node (node (lf 548875) (lf 3244337) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 8633995059783214399540) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 675614716802023432) (lf 13624729795) (lf 13624729795)) (node (lf 663585) (lf 7453313356075991760928) (lf 663585) (lf 663585))) (node (node (lf 112161729912964) (lf 3391845) (lf 112161729912964) (lf 112161729912964)) (node (lf 102815948431523) (lf 136355146891370) (lf 102815948431523) (lf 102815948431523)) (node (lf 57730333745223) (lf 7453151215494289850380) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 7674728333653995716650) (lf 1908841) (lf 1908841))) (node (node (lf 10256777027746147745798) (lf 136351656099851) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824099) (lf 1103509461450686476) (lf 12550824099) (lf 12550824099)) (node (lf 121510062301381) (lf 8560199054298754662412) (lf 121510062301381) (lf 121510062301381)) (lf 16040730801)) (node (node (lf 981886983818403986) (lf 1117010365533306904) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622837) (lf 1103489672254357546) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151126) (lf 6125057705276382412822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195139))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 136352328237110) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 6272631650169745866760) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772442819) (lf 6494019616045590200356) (lf 15772442819) (lf 15772442819))) (node (node (lf 5436088337) (lf 3539307) (lf 5436088337) (lf 5436088337)) (node (lf 1351106279510409228) (lf 1117021364139409484) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 128106595147973) (lf 6272586616372495335436) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 936849883469054008) (lf 15638241481) (lf 15638241481))) (node (node (lf 48929945346069) (lf 1035940071326973963) (lf 48929945346069) (lf 48929945346069)) (node (lf 99517816152213) (lf 1103483073842315286) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449747535) (lf 6272613642368306118676) (lf 7449747535) (lf 7449747535)) (lf 2007219)) (node (node (lf 103914386186381) (lf 981890282352754716) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844155546) (lf 1103489673596534846) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 48934106505241) (lf 7231952421693516349462) (lf 48934106505241) (lf 48934106505241)) (lf 3293453))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 126456052375714) (lf 1117004870256787514) (lf 126456052375714) (lf 126456052375714)) (node (lf 125907840311429) (lf 7305739390291907379208) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229124) (lf 882795692824231972) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488437388) (lf 1117021365750022244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 58829979623499) (lf 720652912099065868) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 8781560015069509140550) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 48932092846089) (lf 6346382606463792283672) (lf 48932092846089) (lf 48932092846089)) (node (lf 34638307581975) (lf 1103473178908606496) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151171) (lf 6494019607249497178132) (lf 5839151171) (lf 5839151171)) (lf 2040055)) (node (node (lf 1319063) (lf 1116991675177533484) (lf 1319063) (lf 1319063)) (node (lf 1432179320012849198) (lf 134704133767248) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 121510733373595) (lf 7305631313796454940698) (lf 121510733373595) (lf 121510733373595)) (lf 3293463))) (node (node (node (lf 106507) (lf 3490133) (lf 106507) (lf 106507)) (node (lf 15637717129) (lf 963886881375436884) (lf 15637717129) (lf 15637717129)) (node (lf 118210990497987) (lf 936823495189987336) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214755541699262988326) (lf 882796792335859750) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 99516071190661) (lf 810742494416699403) (lf 99516071190661) (lf 99516071190661)) (node (lf 167129056116752) (lf 1103496267042521096) (lf 167129056116752) (lf 167129056116752)) (node (lf 44535388921925) (lf 8560054939110678544396) (lf 44535388921925) (lf 44535388921925)) (lf 15906480301)) (node (node (lf 828750302635262088) (lf 1116992773347000344) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076653869361651826838) (lf 1103496268921569316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531272257522515988) (lf 7674755343157132083220) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2007261)) (node (node (lf 106113677893785) (lf 1117018063456993324) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691389105) (lf 5534689829625983565832) (lf 106115691389105) (lf 106115691389105)) (node (lf 995415378645057692) (lf 882790195266093082) (lf 995415378645057692) (lf 995415378645057692)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 1117010367412355124) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235375299) (lf 7231817306008113594376) (lf 15235375299) (lf 15235375299)) (node (lf 6778806339) (lf 8560118000500578123808) (lf 6778806339) (lf 6778806339))) (node (node (lf 385041) (lf 3539301) (lf 385041) (lf 385041)) (node (lf 102266125508770) (lf 1117010368754532424) (lf 102266125508770) (lf 102266125508770)) (node (lf 57729796874309) (lf 8559955859918876213260) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257893) (lf 8191264189316566958122) (lf 15638257893) (lf 15638257893))) (node (node (lf 118207768879251) (lf 1053944574500093963) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638579237) (lf 1103473178103300116) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 6051207677487115059220) (lf 130306155323533) (lf 130306155323533)) (lf 130857723298000)) (node (node (lf 15944730714125) (lf 1117021360649748504) (lf 15944730714125) (lf 15944730714125)) (node (lf 9150449853405433594008) (lf 1103509463463952426) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122609976533143) (lf 7010501420816051503126) (lf 122609976533143) (lf 122609976533143)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 1117010367546572854) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571876035) (lf 8560027915313891016712) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139264581) (lf 7453250307880231714852) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1812111379) (lf 3342703) (lf 1812111379) (lf 1812111379)) (node (lf 103915460059301) (lf 1117018066141347924) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595147913) (lf 7305604284502109274124) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016073) (lf 1071957873766629432) (lf 16712016073) (lf 16712016073))) (node (node (lf 31337759301641) (lf 1035944469373550603) (lf 31337759301641) (lf 31337759301641)) (node (lf 103915996881045) (lf 134700241453078) (lf 103915996881045) (lf 103915996881045)) (node (lf 6375989319) (lf 7305631310497920057364) (lf 6375989319) (lf 6375989319)) (lf 1859795)) (node (node (lf 121506840682645) (lf 7822320292945868685340) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685107381) (lf 1103492972534120516) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 8560117995003019984918) (lf 5973286937) (lf 5973286937)) (lf 3244303))) (node (node (node (lf 581639) (lf 3375437) (lf 581639) (lf 581639)) (node (lf 15637733541) (lf 1117018064396517434) (lf 15637733541) (lf 15637733541)) (node (lf 8412634141899923931268) (lf 8560117987306438590472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 1071946878650351652) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46732801122309) (lf 918817891967762443) (lf 46732801122309) (lf 46732801122309)) (node (lf 7449485359) (lf 1103464381204840456) (lf 7449485359) (lf 7449485359)) (node (lf 99740291179273090748661770) (lf 738667310608580620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458493610) (lf 999907975236354118) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 101715094462613) (lf 7822122132363240767512) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104730989123407855638) (lf 1103489671583268896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916739) (lf 792714904183635988) (lf 14295916739) (lf 14295916739)) (lf 2023655)) (node (node (lf 1564827) (lf 918839888643194924) (lf 1564827) (lf 1564827)) (node (lf 106115691405495) (lf 134706147213400) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410684874907) (lf 6789167515727921758234) (lf 120410684874907) (lf 120410684874907)) (lf 3522841))) (node (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 15637880969) (lf 136353670496340) (lf 15637880969) (lf 15637880969)) (node (lf 126457260597442) (lf 8781695088973470040072) (lf 126457260597442) (lf 126457260597442)) (node (lf 128108608413863) (lf 8560199068592405823526) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117108525670533) (lf 136350984929291) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581233) (lf 1103512759717183496) (lf 1581233) (lf 1581233)) (node (lf 1495239061920104516) (lf 7231952416195958210572) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 13503516619794991923246)) (node (node (lf 10404224881745549475850) (lf 963875883574804504) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 171527639580696) (lf 1103478676869480486) (lf 171527639580696) (lf 171527639580696)) (node (lf 121510330671253) (lf 999880487445659668) (lf 121510330671253) (lf 121510330671253)) (lf 1810621)) (node (node (lf 2885984291) (lf 7822239241346715402292) (lf 2885984291) (lf 2885984291)) (node (lf 869299194305118368) (lf 6493920521460625080328) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 14967070935) (lf 738678305724858400) (lf 14967070935) (lf 14967070935)) (lf 3260711)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 8634112153373526245428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042021443) (lf 6789122469836043321352) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913024035) (lf 882793493800976416) (lf 6913024035) (lf 6913024035))) (node (node (lf 1140957193) (lf 3228009) (lf 1140957193) (lf 1140957193)) (node (lf 128655344099490) (lf 1117021363870974024) (lf 128655344099490) (lf 128655344099490)) (node (lf 57729259970569) (lf 6272568601973985820684) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908967) (lf 7453367412465659838520) (lf 1908967) (lf 1908967))) (node (node (lf 12282159251) (lf 119859653066763) (lf 12282159251) (lf 12282159251)) (node (lf 1387139475112869908) (lf 1103489670777962516) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8117504253868195217548) (lf 8559964871516177481748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 129757943038128)) (node (node (lf 1279038238836817932) (lf 8412526031313100505116) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629402) (lf 134701986283568) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108003719927611542) (lf 747680007421476886) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 1117021362663014454) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747322053) (lf 8781397851398063046664) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603338648727339044) (lf 7010555471708161441828) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 12013707411) (lf 3424627) (lf 12013707411) (lf 12013707411)) (node (lf 130304007577741) (lf 1117018066275565654) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035209) (lf 6125039685380314759180) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630363545429098538) (lf 891820484265033796) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 31338296188949) (lf 1035947767908483083) (lf 31338296188949) (lf 31338296188949)) (node (lf 9002857884217955877012) (lf 1103473178505953306) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436448841) (lf 8191075026037589147668) (lf 5436448841) (lf 5436448841)) (lf 2040053)) (node (node (lf 121506572181645) (lf 1117009266290098204) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 1103509465208782916) (lf 12953559213) (lf 12953559213)) (node (lf 50033349713947) (lf 891795195497594902) (lf 50033349713947) (lf 50033349713947)) (lf 3195157))) (node (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416508041) (lf 981894682815184968) (lf 12416508041) (lf 12416508041)) (node (lf 1630279) (lf 7453367386077380771848) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 7231952430489609371686) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 99516071190675) (lf 136349642588171) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 1103473177297993736) (lf 7449468967) (lf 7449468967)) (node (lf 129207314784459) (lf 747674509863337996) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726117) (lf 1044949469739286608) (lf 15906726117) (lf 15906726117))) (node (node (lf 101715631349909) (lf 1116978479695626264) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642841255) (lf 1103509462792863776) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134419) (lf 828743701202665492) (lf 14430134419) (lf 14430134419)) (lf 16577781943)) (node (node (lf 1827007) (lf 1053947877464555564) (lf 1827007) (lf 1827007)) (node (lf 12953575607) (lf 5682227753418909384712) (lf 12953575607) (lf 12953575607)) (node (lf 990912328639266970) (lf 8191120065332397817882) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375389))) (node (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044936279761125512) (lf 1026940574693621850) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646665) (lf 6051198665889813790732) (lf 1646665) (lf 1646665)) (node (lf 135805726941351) (lf 6789194546121779052586) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7822122132367603810436) (lf 954862082686615563) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959873587) (lf 1103472078054785036) (lf 3959873587) (lf 3959873587)) (node (lf 114912724082885) (lf 8560117989505461846028) (lf 114912724082885) (lf 114912724082885)) (lf 1958123)) (node (node (lf 14698127515) (lf 7896107267041817853976) (lf 14698127515) (lf 14698127515)) (node (lf 12953526455) (lf 1103496269055787046) (lf 12953526455) (lf 12953526455)) (node (lf 9003002017000365523092) (lf 6051252714582900473878) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577716415)) (node (node (lf 12013838499) (lf 900825490670551092) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 5903633718300100444168) (lf 1597507) (lf 1597507)) (node (lf 778329) (lf 6789167519026456641568) (lf 778329) (lf 778329)) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p34237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e440447e790721f9a3ebc8390fad2216445888490f3222c43c486f911621ba42ec88b10b9214e44588528fcb222c3f248ab917222aa44ec8b91139216e45c885a912722e4449479591a21e52452c8d1114922664688898906f20dc45b48a3906e228a43ec83710f9219641b8864908720dc4214889911222d2450c889114120964448824904722cc41147eb91661faa3c7c8cd0f1d20f6466883c8fdb23343f64727918a1c9a460c8c30e4d22ee46087268f2b22ec39340178f2a005a3c8c791002d1e3e3c780168f1b1e3400b4fbb814e01447dd501580a202a409e802903263eea809c6ff20230f6c14f500f81720436029810c8ecf1d4c3b34f158e7e3c52796c0491e5919463a08650867b1d1419e433f8e8a0cfa3b1c73f0ec515ee3a1857a8c9f1d0432746578e82195a329c7410ca519563a086548b031d0c2c0457d8e8615f22bcc7430af115fe3a1857e86771d1419d43418e8a0d0219cc74506711da639f876884031d14100500d881e11d2160c2c10ef13eee7dd805ca01718bc0124831919620c41e9479f8f3e231c40782eca0130ab4803c819100f22e440350058dba1c7a0e1c3bf058d07060e187770381400e3a987629a7334e40ca8193191d34e666681971a713e8616a82eb815a0baa3ffcfa10ffd1fa63f481e69f9b01541a78fcca0031bfc3c44fff9f4a20d644488348ff302a409b87f89ffb1ddc1fa4ffb8a8614723ecc8cb0fb13fe605a812902193fde010845a9e07008c22d47b980823c0a120c055048102763dc809c9feb01447c44ff38d6a1c7a7f8c8450f353fbe259867708f53fb645e889a9fd7211c42ac8cd10a91ece028809d0f66232c3cd8061000e233a7cac09d1f2a043a7f4c34f0ff13f9e013807e9fcb02743d988cb0f3601827f1c0510262043a7f0cfb910c53f7e15182e49fbb1ecc04e4f8d85ee0fe2467cf8d048122f646788bd0e4d3f560288fd49fb73ee44074fd982623f5e053806580a201927eac02b00b93e6609880a705a61fe60288fa511121fe411f8011000e3e627d2c0510f461f3c7d24833916620ca7e9c7cb0fb91ed600b809d0f6a1e3a41fc8c7107d213e41b884e9f773eec0f34fd180a2027c03d805f1f9f3ee43d54fcd81720432145c39b05153f2e2a685f30b853f26039828a8fd31f2c3f44fc790ca20dc3d84801900222243d74fc5857a3ec23ddc7bb013921a646788689f870bf418f4fc185fa0e7a7dfc37f07e93ef617e831c8f7f1efc466879c8ffb232c3fe47f5918e1fd27ddc7e91f73231c3cf4fb780a602747ca81129f6b202c176482791a2209a78bc03d1e2d1ea646687a89f6718fc7c8c7271f2222327d8c04501153e9e02a8fa69f5f027403e87b311961e9a7d6c0a305520ba27d5c03b01153ea601d803d03911ede3db809c9093231c4244fa783f209027d2c05d000a04327d1c07b05ca1ea47d0c8cd10192046408809c8f97231c3e54f9f815a3e2a7cac7cb118e1eda408c7b90b3604323c9c79310211f1e46587c69f13017404e8f890f351fc67ca87f09f3b232c3f847db919a1f6a7cdc1fd053d211646588448f6b23343da47cd8f9a22cc3fb4f99821a01747cbc7c71f2b232c3cd4f93919a1efa7c8c8d111753e3e3c987f8914f233c4534f8d8ff202743c987ba9f170b9404e880b1f13232c3d94f878086022a7c2c7010f093e0e3a1843f0bd215e27bacf75104d1d9e3a187669f030814103873c9eff04741b64f7d82ea066a40ac8cf10293dee3a484610b193de60ff8024903f234440f4f778e86154c2f580ed0af53dd646888129ee7152c2b74edb8b56118476d435782160d5a7b7c73f1edd3d8639f874f1ec122fe45f87269ee31f84435c8c910d521fe43f88d10fbd1f563a787848ecb1cfc35987648f2f1e5c3ea4f6f87261d9a7b6c3931e1d1e663cc887f0b813dae2e1839f1ed32214445882c9ecf219c7b2c8d110fd3d8e39f8f618d661d8a7afc73f0d621d8a7aec5c31eb71c9c44088c9117d3d662c68f5790ce21ce46888729eab0eb41d7830f05313d4e7a4873c9ea30c7c7a7c7e1102f232440b4f4d8a9a170a7a5c7050ef13d2600f80210c653d1e10582989e8b1d342d6810b0b1d3d0e1e087789e831d0432787730af13cfe2d38f3d8a9215b279dcd0705523a6a79cc3b11e6f07f414c4f3583fa0adc14b4f3387b60eb2798c77703e23cbe0e883f49e5b0cbc05f80fc800314ac0004f2b881e138a794c40f09d53c9e05d80fc9e4b3c94637848b18d13c9678d8c71091e319a791c2e90fe2232c4054f2187720ec21e8c2d505d60f444058f1f919620c278ec3bf0ef13c6e250848918d53c6623b875d08e93c5e0ae806c90bf212c2cdc8b30f9908061db8303067107fe0ff82010e7900263ae84770b35000600480010916119c42f85409e2b1d443b44f1382a602ec07f4f1193c20ee4525476b8e7e1daa787c73f0e9e1d9a42fc8451196217a2d0c5a10e66166a786c7450466195a780c4091e013c2e2568f09880e11da783c4b508ed3c1620784071ac93c0e25d806c9e0313fc2714eff896a11d277ec6ef0e5a3bee2f683c70ef13be62f687788d931b2414d4ef784060a5a77ac4cf0d81223e467888e9de7133c2e34ef18d023bb2777c5570ab20092776c203049d3bae2f98ee98a9a1702773c5ab0a7e3b8a772ca7d0b562992771c4610951) (ReplayFast.packedGroup 6 0x1540fa878ca2ab101c837515381723e528a8c4e509d6453e2f28106a29b01d4299888a9d930b743db4e219d9217f43058e209d933b243028e1ea2973a8c24c8eaea2930ac48a3c1fd052d451601f806ca28715742ca84130e7945062ad90d4a27f1854320513d89e213bc645513b992604e463c51398db61b8427151378092040a89ac681049d44ce35d84d69fc33f842a051318dca193a818c037206144be37086d48f7f12742b587bf00bd44b605a80b918f51efe3df80d8a257145c374808e9fa71e3c3ce4f9580a63e520bbc1771fa6043a7e4c04d00491ffe16882e50ffe3f22894c301078a0cea893c3a9052d0afe15f808ea24b17b404481caa247184c31f51218a9216942b7511f913222327d9c6131f654476075833aa23703cc1c5833a820f156c2ed4101820e006408051198e6e193a88bc5551f0544562aa8578a2271b743bc5111881e11da887c6ad0ec5443631e910b912222a222ec6e50e3d114e229801d08b944260238509220f102422a5105903a0c72881c7390ca944062f185550af543fe2aa857ea1fb1a9c32750fb8e161b4a87cc185039143de119833ca1eb1d841b550f385ee1c62878c5530af943be2a9857aa1db0ef43bc50eb86020cf2874c8a51005439e2258654a1cb3dd47e150e385263c82870c6230da5437e2f284df0bb143762f390d4a1b701ac26550d9914a215a86bc761023a167286ac1850bb5434e2228f40a1a3189c01250cf80e201d4426854b219b2204435856ea1970bdc1fe48cf8c4e233a864c5550bb1431e1dc8778a18705fc2ed50b98eb242ce0eb8786929703e419f494981da15ea4a1c807105524fe06a819e926f0bd41fc492b904e1f7a491c2930da9245642d8882920b0bd438d43efa1860fbc4a488e78dfe42f21f7c94b0e7e248c495807100e60fbc457882f11ce1de41da83bd122a2414497c2fd0745239e1f788ad110a01c403a90c7126e213449f85e70bca239c85c892e87df248c4a5892b218642cc862878512861a943b483ef0e31431e49190c300e201d403985e30bd217ac49f892f11ce42e485986c30f061e1439087230be20f2c1ed8f6b122942e6038807500de22bc45687e710ba067430784f89257430c03a806f21721b9c456892f10ba13e429f892b1ebe252a862c07500e642da861c74f1295430617883f4a17f1dfc1d650bd8f0642ee0ef8784a16701d403990b2a17301d403986e50dba250c4a490b78c2a1b0a85ac3930ed142ce37886c10dfe2522858c6e91e3921362a585c69093015442688491f1e1edc0068240a15f01d429a888aa15b17942ef4fed9fda19b2855c047011942a63d48846a14f101424984691fe201827fcc02f00a602848538ff90f8e1e9a853c19900f5429601680a9093e0182851c6290da5428616a87bb106a0f3a84fcd110cd2342284ec03b0119426e3778524a1331d643c25097868e043284ac70d04fd424e1a7810ca123101c2cb8474a11f1e6c030500b8b0e044a33ec631201519e601080bf018211f433c867d0e7916462a690170b214236319873ca1171dd438b50898bd61de2843c41308221cf2842c3c50671420e249866500c61fc63f88240a1030d3c7e687cd047d40ce819839ca0ff14540dd808ca0fb06ec0dc905ca0f70b0c22a50798aa615e2810c2bf204141de45888810b8141d60fa8fd50fe208fa839c301067141c680382aaa0df12bc23b506d80be41ae7e7807ca0d3012405d833520cf055c07e50658dc21b62831c6230c9d418636e86ff0dad417e25a806ca0bb1c4c3bc505b8c26190282cc09f004e01720bdc5bb02f5415e07f8107017e0ce282ac5531f05414e2008466a0a30b0c22c504f8692403a826c6dd0db1412e3ec81789fbb3ee43e087cb1fba017a824c2fd0739411e27a807c9a1b050468650458bd215ea821c7110ef141060de8778a07f06fc28a808ca07b19343bc503b8046115a81cc73f0ef140de3ba871ea06b1f1c3de5033905e1c9a818c56b01b140be0878fd302f140b6203847ca057165c23e50298bd21de2813c1ff047540967dc8060a0471d1439f8396a043145c04742c98eb21e0a162c2c90eea0b1280fc0c11f0540762a1871ea037101c2578458a0331b9c3bc501790f223023cfc79f00b9400e289808e9fcf101c22c4fdd81b2169c0874fd18f461e4c1744fa3837206ec3bc42c3881a102c39e42c185860b02798c05d1f2e403a792c52f0a813c6e40f881291a30b4c05180310552232a467c62500492336098900e86df1e4c176436786ce1cd41b748319062202a465c06f1f45232602a88ce801300242ce428b80e60a2a463c2d505d923160378fd0800302c400048c38d1e3c9245fc5ed1e6122e62f58f30916f01bc7f348b589463c6a030c05100c10176028805c80c70144031405f80a2017a0bbc07102ed08fe02a823e80ff01bc03f417980e205e20bdc07102f511ae02b846a88d3015c234407b80de01ea26bc07509ad119e02b846688db015c236424380aa090a123c055048d091602a82448227014c089410f80a6043a088c0530221135603a84d480fb01bc03e408180de0202146c0730519136603a84d891671cfc80148b1919222fa43bc8c910ed22464648890913f231c44f47ef918e1fba3e0c8c70f81222e4658fdc8f1b232c3c64839919622c2417c839105d207641c881c9013)) (q (ReplayFast.packedGroup 6 0x22a444886150dce23f431e88ad110a1dcc03880750836109c47f85790a8e15542e38900a55b0f7c8f352ab8ad6036a954c3ad07660ee47a352a788b248e422b52a586924972951c6230dbe194289cd1390da94a86098868aa53f3e5c02f529d86060edc1d6529b880211aa94cc2a31f41493e3ac855b0bea16628b1c5f5020d37a602481049ba3109c89f4d359a6a37a265dccbb22c637420a3c14717dd4906246926c9187490446148b5a48231c445a8c74a483493c92052979572109c55652958cca090c3fb859b02211fa609980b9032a02843f4529383ea0b7411f52918aaa176a316c62d00494a3e2038474a51b19c423b528b8d9e4542933c14924cd00e601c84970c7610aa3f4c7e9212d440e1e19102a5131b8431784dd0da54a1e2d28a76a50b07ec1275283808e022a68ecbfd026e3472940c49509ea00cc29584010b5a47e4423883d0b6610a225ec041097a01b28fac66923e949fe2f681caa4fb17a42bf527b834a023293cc54b0ad949de3f98240a4d709cc9354f95815a3e5266ec06f00ea3372817c5bd205d32ee0cc8193197549d6821905d050149ce2c5810ea4e313fc780926fa2021152936d26d0932127c769526d9d7a1294760526b84ca1942934c49f1769499e053805c8f1f01cc0fc878e805f00bc0cb80d88f831f043ee526589e601f2931c64f24c31cdc2bf523d891648f27ccc34f1f31497e154807ea4bb07d411f4e9da4ba313c24e8e9ca4bb12442418c4c800b02a4169888b1f2a1e6c002805ca4b7123c24d8c5ca4b31234757525789463a9292ad2551d7e129c7605255893a127c76c5253890e124c2488ecaa4a32f0c24c8bb4a49f124424684931dbd493610c83252322190a925c7810e313e9e16c8fa6a4931c0c851480d814e009c79847ed8fda2032923cc6b09063192922c6e90ef1490e3a78762a483490425184a51db1490676884a71da548fe2468d72a47b1214630523b8e6e1cc42cf4ef98e8a3be2345c2dd1fd11a1e34587310d0d48e62f490eea46f1bbc78e4dcf804e3e226d7cdaf0262382a665c4871d4132de65b8dcf032e332a65bc199032632da8cbc741232d48d60988d1c9827137c36944d5880a13525efcbdf17c2065c6094bdf8332064c5ef52338dce1b742725231a446313a917c613240548361c2920ca45b00b402f922b885648a641e879ca44f184c31e5225877e0bd41fe5223891a126474e50a9a15201f2910c6ed0ef1487e0988e24a43b366461a81311bed486e41e8428a4330e54787521797fe04ec60f521582662fba909c129180d48469088149026204f468d5211a42234cc09b8d14a42304ac0a18d828227091c3e68112a41f1c3c140520d8eaa1da2892c3c722493be61e28ef8a4170f6c1da83f8a413179c3bc520781a63f0c40d886f22fd48168ba8fc2a2071bb411b91030671480e3a490171ef53d5e2a492011eae3d12900c0d322411b4636786d10d0547fe39b873b041947f614f8299061247ee1dc83aca3f310042418466a3ef07d48fac2df048147ce08180fd23e317ac2bc5025a04a218a8f7c03b00d947b600e80231dde15f28f5c40909c547a605b819702f1479e3ad8784a3cb022c04791e387763be21eac2e107a9478602987baa3bf02d40969096a3bb105c39e51db84060a62817c0b9032604a481751d988a2012432a51d78e7a1b2e365841709c9284e45586bc937b3bd44cfc8ab1105262e452881292d325a44c5895b01a626f24c5c0cf01aa262a4b4c969133e03445094f5d85fe05d47ae4aa98c2a186c55451d58b86474e43f819ca3a30ed43bc51cf8e0247363ab8782a39711f426351c98eaa0e143b24321884a15cc43688711126207432087230641471e21291c58c2a18f21bec37d2251470e3ad83df0f0d47062ad85d92222168a8dfc7210ad219028dec7750ee6071c0e28043011d1a663108698a3771a44309863d09ee46e642e8894a20f1944327804d220d46de3b08598a21b185488686bca36b18548d9c88d114a1af28d8c3c70dde022416551af886e112401251ad871a01ac0b54ff780323fda8d5c047012546a661c8e5f090e39828d3ce591cc61aec73651058c2a18fc8828896a34b106c2be47f18fe201828d1c06b050538b61a38e2ca34303448bf46998d32193a7c2c7571f0936ee1e5878499530ef419c4ca59b7632a42778ca49b7713c42798dbaa33f109c8cec8c1233721bc2b6519990de23028cbc6e50ef146562f68522a3271bf438c4d239a66348c0ca8c86a323224c40c518f85f6033c18f518d85f60c7a8c5c0cb039142be37c88890f753ed68578fb4a3130f2c1fc51878c2a18fa8c2c4cf0d79460e30a82890d7d460626785c0a2e7178c8b943578e9a0d5a8bfc5490b5215ba8bec615051245ee26786c2a2f3152c2d980d30ade45de18f9175903a21c28b9c5550bbd45c62f88786a2df0e548b0516585120e8c35f90a7915620aa6e5c8930c79331e29890a69967331c6594d359ac6065c6814cc7a2ca34d40cb8cc6996732cc6e550ed8e8a43b28b6c02700be3f3c45b516b878245a60f783f6a2cf1ddc1fe4d258dfe1c6a659cd25033232ca8b2c193032a32228b1c197199d45863a98764a2bf156c2fa85e0a2bb1d643c3515b808e023a104c20904161cf28acc73d04160ec226cc08f078e0232236c531080a11b47f584d8a2af) (ReplayFast.packedGroup 6 0x4bb67b89120a5d717a427f85790aae155427552e9839e1682973c7590e794b7e1df92dea5c710242bc52c9915222448e2400980123b9677292cea0273da41d14ee5a5923b948098a76a5933b9496492e29ec71d4c7b152c9899a404c8e792e50e8e1d643ad8a8f15062a3453e8a2f0a964b22972c3e70f0d4b8e8098a0aa5c3008400e8102a5bf0bc416752dd8aba009296dc5730ada0c6c8df52d98e521e0a96bc86f11294b564cf85c6a5a71d5c34652d1853e082c0fe8650a59f0a7c01184eaa59b110434c52cb83aa0daa964ceeb05f6186c7ad4f679dd63d9c89052c78d5a08bc32b514b87c60daa158c281056209fa4bfc5b312fd404e39f84eb082a105c80948c38abe1cf245ac8c31169442e2a5884d1ece15b2524c615149218f2819c0d501a6254a809c74f0e7a0e9c3c34d73a296315269dcd3b1ae521fe43f893e9eeb1ca43bc4ee5851e0ee417a8ee520660b3c7ba85010e36404c17a871f077209b41fa50338a163dd678e83d91dfb1cbc8fd4ee5875234fa004c17f00111b0602482ce82ff05fc2f286c0925f24bc7ba8fbc9493442c36146c19dfa176a004c009149217942ed872d0e66497c2f284cd0d810ace38d82b30ef11b0678e82850f0e1e0c1e586f114ea280c36088af105e41245214a498012041c5244a45916222a436149f583fa1952083d25f13ea13342f281070bb61cb43998f1d050a1e1c3c183cb0de21b0445488af10d620bc8248a45134a035489049f5899a17942ed872d0e66497c4fa4a7b884a3cfa4facf1d0f0e1e0c37882850d8222bc41783cb050a27ec1ce82ff07d227d2524c00924be17942ed8107258e158c39b87330e5a151c5244a6386e61d92524c5e51e3a136c14287790f0e1e0c15b83cb053e006c082870108fa292432a865108821a9453d89b315163b9453180d508c235aa524ca4914f62a1c54582fd0e92184c81952c78e5a179478e8a08a4bf1794929c5db0e5a431a8c4c04d0a4d35de40e918c9ac722c44544d4d905e0e8a2ebc5b115350796212913e801317940eb800921661ca43bc83bf256229da004d2532586497c8c492af03ae07542eb85e509b60a842a190b30e523c643bc83bf0566073496392b1001226d406a8d3d1a9a35dc6b18d571ad6079402a82dd0a6e3e2a963d2b114154b1635486568013002495552c384060a7a95fc1d725614ad64379120a4bf006c14f51898bca075c8c487410ef20adc92f52b18e9e1e1a957c0bd02094aae2d885a5152d25fe2d885a512fd4aa62308e24a4bf1e1c39891cd8d5219428c4d1cd0bca149c8c482b309b6116492ac6b51e65494e2f283b924830ea48dd51cd8bca0ae48c4c1d723753b168e685fd0c162d72710c1e1231138763a087789ae734f46b986051aed34fe0e683f89a7734ec2fe860b1c4215ac69f4d3b9a763b143008e1ca47b169450b51cd96b618145e951bb8ef2450639487869aeb2d5c3028bbc9a7715ac6ba86011a75232e05188caa23b00dc955511b884646ea764c0551d91420616e90808ff30b4c3fc50e18e724aa284fc53d248100be05b802ea08f00c492f478f80aa1e3a81fc4932479407692992549e8f02948234177817205da799c6e720390a2e16d828a9d2f02b446348c5804e2312480c5e3120134461e2911c9a1f0ef488d4d098bce450245bc09f116d34061da8f3299e31b7c870437d81d60df2653c043207d1b363668f46926b24e449a8913256e429c86243d58dba0f52479c04504750f5674b88f307a923be399878687ab01d403786e900e633a41ea86c980460a621eac06f00ea33c468486e900e633a4477909f00de01cc03a8ce90dd2476c66e807119721b2468890d51a1e19848fb829b03aa075c3fb8399194e3404419834f07a9435634f86b508ed33c6037807300ea33a437491db11de33c484fcf3719a933c622f8cdd00ea01bc364909f07de1a7c34346c98dca1ba4038806f00ea32e40398ce90eea1c2436483a9039a4aba47ac4e709ca1554204857e91e73a5c039806f00e21dcc47788f509da4ac437488f312d232bc0bf84e692d3139c2728023082a435414e48f39d2e23bc95888f509da1dd43b9876d00de01cc95a88f30e0e410c6788cef09ca103c673865f239a0fba479c8ef11ea13b495f8e9711de1ba447a84ed00de01cc6758071195e1b94477877309ce13942eb802300421024207823b19ca339c668848111e64ae435a806b19de03f431d8c830afe25a2479c929043223ca95ac8ef0dd223d427682990046139274bc8ef25624b0c37488f509da0244038807500e64ad474b8ddb034a181c70052c391de23d427686e92583023c95fc01d09c94af60c285db0e760ec295cc6b509894ade0388073125d4ac695892b725714aee022808ea57301c403a807303b2376a95bc8ef0dd24ac495b92b8a55f0fe495788f0a57301c4037807503b232e295bc8f5256b13b4047801b05314ace39a8784a56323bc47a86e909da01c4037807309ca139c011801d0baa0a640478caea55f086449050b58e6a0eaa498c219055924b635b90b49203061494848f58dca23d4373892c91eb1b9c374806f00e623d436e821912620ab487490c491ff0c241b448fd8d421daa477c6dd120e1b9448190c5115a217403a806f0dce23f427d86e911de01cc457880911fe18ec15648ff8dca240c36e8907218a))) (q (q (ReplayFast.packedGroup 6 0xeaa9b0cab30b562a529afc233067d4d761dd85eb232d4d562e0817126a94d6e1fb826507f14d669a483aca6af25942d689eaa6ab17c447c5353932216b455e53518aa64b9a9a7c3bb269200940c0931ca69b0eec0be9332a69727b47e589eaa6930c3c188802491f323e499d534787b60fda9a1d343145d4d161e58786a6870dd44bd534189d6149299fc3db1ea94cf61d586cd0e794cee1ed8786a5df1b9497753398e820c3c313873ca57b03b495e49cb8c9e272c32b533788ea1a22966c6eb25994cd63a086eb23c5462e03b918aa6670c241f283aca6631ab43b4532f9f561312996c6ad0ed521de44088771e894cae20484e8a62b1634971c8771101002698a84e7262a4b8c004532983c6066a993c6e9218d4b8e2f484eb082a4b8a64dc10b19354c962f1911493b308644ec5323889615e2990c61b15994c7e2ab84eaa63b0a641d8531b8e861b9c2f491d0a63301ac95c53178942126c2478ebca62b00242aa85e30316176a989c2fb06ea0c72978c81711220c8c97886409ea30bec06783751ea2067a988c5e30aaa15e488084090096115a987c627044e194234bc6e50c421a5c327530d883615e24ecc9d9227d4bc620d80cb0afd28a60659100941f0134024857e820f1b949784009941e002408349f593ea0a62482c6e91209041e0838a768d930c241d94107941e28a45478009820e1b2400484e6a617152c984519ba3364712984c425238e466e8cd8894a60f109c53053058a964bee2a48abc95171b945454a29941e041c7948a290eb213ac20a859894534c1c08392fb00121b2447491cf099a4c143788a2f14522a32983d2fb020e002450586c9876a0f6c0bf86c909d500263738008a5f7041c27352bd83de072a8d9c0d30add27d631389f4a2ef152c2d884250ad9434602684589aef01ac2644a8ba5e213aa543c74123a129d64c5831c94e7162c64a4107820e1dcc4774a6b850a42da534c5b50641299e8bb857294c303546bb913e926f24dc44a4a2d8ea6298a515c2f707220ff2083c1070bca23be0c583e711de176a514c2fb0c361d2c35e88a91162287e2a48a7c8d4b1a949214a1b8c36284e17d874b0f29277e32b8651089e43424eec2fb0639276e17b83f493b3464419249d78d521c7a4e5c7391e7126ce352920c93631d4c887496985ee3cca49cc077034122b68bb92008faf042c43887d702a1173e34891c6820f041c2e7896925f622b449c89ac93571d3c3c14939820e173c97d88ad135629d42e788e9099a29cc4ec8a671456086403c82fb1272206418e83731e1e29da49cc6151126216c455863f127213e24d5c5cf25f6280c456c10712d2173c45689cb136625a42e784cd136226d44cc89ab0c2a1d3c10c87831ba21bc48d949cb92d2173c4ce49698bce25a495e48ad8b9e473c08384cd139622b453589df150e2a2c213821900f2184c27d91b90c8122b608389cb01aa173c47482b3099a22b44eb842713ba206443685710e4a152492783230432276a4ebc61514da28a44eb874f05f608643c183230de2284c40c49dd8c2a224c42d88ab238a13dc49cc9390d7922b6266810711d2173c4e591cf15122a143a7861b0f061bc435e88a9115a205c42e89dc941f0f9c95849dd81aa29a44ee807909f610845448a2d14c246343588a0186e61daa4e6c74f1ebd272e2e791cf099a272c4e645cf876a173a4e6ca0f139a286c50f842700f2184c27d8859112218f434792431445272e2668a070c2a280421389cb00f213ec42b88a50d7a1bc4982c3e70f114c0e3c186f10d794c0629e86f10e354bfe0228092a5fb0bdc38d52bd8bce0eec95e51dd882a47721d3c427074d4bee97884e4a5f31aa438b52f78d1e1bc487952f580f213ea979c21900f20ab2978c41708124bbe354864ea4bf195432886a708a9494e022808ca48314f427c41078772041c1f3817e9e370d5478d918ca3af46441914d77912a225c40e886f1aee0c8a8ddc2f3058d42d61798ee5845e0b1a6bbc7250ae124e6378853d0d1e1c5a49bc86f0ae50e9e6e891b909f5041e00483b9020e0e9c1dc85cf14ed041e00483b9074e041a48bc4170c65041e1dc81070b9e2a3a083c9370012245c08383b9099a173c1428a0b11d23bb44da80d5151a28bc30d82fb0d8622a440b918d06460dcc10782f30d5209ea49bc2850012041c1dc84cd0b9e2a3c5058a6d126e03544da4937951242dc21388a9115a21ac42e85730c13182427b4935850624ae84e82ce922f188434b864f1227102427249078c421a5c32849038a7e446a2e7c3db23761e1c2e788f98e6a34022e6c0d51aed0e9e39f874f256240e43c183a70b9a475a474c3e511c31d6c3c346c585e61c7a1d0c5a5157d0ade2138f3c8567103c27241078bce0614929400980120f9c1dc83ab0e5e431c285810682ff42d43c3410785e60b2a004cee502fe041c3a080090d8a23a477285e5099a0acc27f82b6820f0024362828511d20e8449a8ee50bca041c0eb91bb25620efc49343a180e201bc470890311f2431445787e7105e06741d081e1079623ec471c3bf126d1b1677285e50772490492f42b78e821de415b86550cae1cc41f7c70b0f050ace78e807100de0a148e782b307de1bc430d86c5115e1f9c41788fb256e238c49f891291d301c4037890711d224e448b893f12564ada43fc87f1099) (ReplayFast.packedGroup 6 0xc247b083bb030a177c99e80ed26864a1a99ec5eb0afe072428488f4a50f17ac94353038e460c0c9fc5287a7ca0c728bdc75d0e7a18b6315862c9ff71b9c21f8ffa94eb10e42bf490186fe276a391ca6b14ea1c8c1dd874326791c8e5358a750aa61d0c1dd87230ec205f48ac472394d629d42a98f77120217ac3a18f6127ee0eec5059343151e18543ac91e313c24564536821902e2133c391888111524c0c2e250718be24d3a391c891102e0c9418e80cb0e464f142bf4a75a69a4fec48085bb14d63d849fb8d0102e24ffc53a89f313a627ac9a586150a9a4a1a53ac171077608648bd8ac3146e18541ed82fb26360eac8388aa3050a07bc267898f0d860dd453a517b87763f2c4408883102e22ac8bd8a3f271221dc4cb517b8a9a18549e683db26360eac519828522f54ffe4fc8a1710ee0f6c9c2896aa7f74d347b093f712024fec54753fd843227829fdd3f914d61d0c7b0861523c629f45178a6d05f64f829fccf6114154cf62a983db0eb24cf484c4901920205f4680490194d63d84541818507760eb43a1855512021dfc8ac53f794d60eec07c833f0bd608c411293f59dde15ea9f5c22504620092838c28507520fdc1fc837305c641c418e53b98c1e2dba542c6e70a4d29ae535860987764d543048f61151129ae1f38a6b27d64e3c5424d0983a60fda542d3f50a963d8468487590c120eec54787850f0e3e1437885f11eaa05c42e193b911061cbc45583ab050a2a129facf611a124e3c54153f3884e374496b9278a7e3077c8e753ef9eca4dda9dcc6151506478c3c28a6d0de24ee2964d2c927854fae7b083bb26aa29da9f3c6f10d7d29ae9c78a6aa50f4f344404a6b94d63d849f68a8f1416185453e92870a924fac541934d145e0bec9e693d71102133c7e58a6d02e24f9a9f5c549077606149f5933314da28bc21382fb0e9a46729f3d1e30e5e4f9a9f6cf6114ed4fae8f193e98e5e06149f3c3bb07ce0eb2535d3e706061d147b083bb14ee478c5418a7d151e29b49438a6aa3c71b9c8f153e7830a0f9c94e53e59032224c986913ea72b4e5440953e38e9a0bec46053e1899e4f5a9efc2fb06ea22b29eed2d71ba14b8e2a692e2a7b7464489f52e3a5c6170a9ecd2d7227d245648a84f6a7af1d349e4c54d27911e663cc888c8ae346642b853b9899e4ee2534c0d314d14f563ca888d230d49fe042927ea7a710948ce53d185f60dd4069831ea79f151c97853cd85f61d3445853cb90a622529e4cf5b1dd54f1e2f59078a78b106c32053c38c2a1afa98ec219055a401c1925159a2b24c729e0c2ad277f202444b53bd843244129c9c42527252a1635f86150c362a123e9c8150fa54b8e971858ea777477427553b9909a4ede4cf86bca76b008c2b253b38ae24b5c8e253b185f60dd48bc5393a7264dda9d7c69122454eb626784f6a75708644ee53a98d1e490a255c89510a612aa885c38f1e1d29ae267842724f2442c4368171115629ac1d8535f8b624c2235bc6b7116521de2a685f310ee3f2a9aecf651119131638f826709894cd6843847ca337109c93c92d70c85272e213919a8c130eec352860906064cd49ae9197139606b49af53a7838a071c9d2c04302054e8e0698a6695271d244c4c549233925f64c48a930b5a25f279cc5b71529272e37289cb0d4e3ce29d0c6ab11654e7e0638124a73b1574973539ba5c63baa9ccc4cd083614729cbcf93108d4e567b285c2931316ac2db8988a72722044359278a6eb4dd49c8c04703914e2e2a685f31e894dce8d7864e915b034c4564609a6e618228b4c373079645a29b9c5e70776465a4e5d3730761182630489cb14154c0e2f89302a69f1bc43c1516b8dca43f2304c3bb0c124d545414609a66a45ac9a6860913970f6c8b59391089210dc0be934e8c134d741dd8a7714da2a3c517854b0d4e272c26782fb02e23bcc441885b2716106c304910aa7171b9434b938b0e962a324e5c6a70dca3ce44e5830f062246ba9c8c3db07761b948cb86a71396195c0d3935aa71f0eec9aa538d87764d54547538b9396193c0b886111eb63bca9c4c2fb07760c74547837307b645a29c3c6e5120d4e0e37885c526fb17c43c1537b8dca195a8b5d33526ba45ac9b28a151422283450c8a230a964df29b4c759267545ae9a69335270645ac54c8a3915962a0c55385b108420bec1ed8f8515921d2c30d919d0a924e0455e516b8776152c9c3936922d616c4532935582fa4cfa8b5c2fb0a9645ac267937b14ca0f6c7c28a9d0e96186c9aa516b85f62a3c54f83db08423e142b68ad110ce21c43a58795103a18449c4831d06e60dd48b58996a7131b9410791cca6d3152c51f8a3126d24df29c3ca6d155e2a4451983db0b620bec7c28aad0e96186c3ca88670ade034c4c39385872245aa9c1d335269a4d7453b8a35156a2aec55083db05f63e1455c874b0c364d542a6938115654d5626788b111024d529c0c7590bf64cea9bfc54b099e16c49bdc4210a7e4dea9aad3551de54df6210853f099e4dee2b684f710b621b29bcc0d313014dde2a585c2a6eb023c0e4537393ea0a649b3c01b0046115279cd3671e7219429b8c6a926df08d432b4d098bea34229b6c5b326c14dae22090fca6d316c451853678e72189c98e534f87760eb4187934ea6cb28342d88a14a6c326042d8898ca5574aac9b05363a692)) (q (ReplayFast.packedGroup 6 0x484a1aec36306ba0feaa83c07300e232ba3ffc1f705461ffaa82c02108ad540e011802106260b0aa80c1290266321aa7fc2d105d953f6289909c9b1f36541a28d8ea9f70f841fd54f99f8a0ad41064f27807a3c9aa7bc31b027e06644a854cd807a040a464c40f08f921264248469001e005446454b18dca533293bc6df29611bee29d86fa8f1f1e3c93b54f5877e4302a79d1ef04f1070e37481c2a9e30efca77c39113b553b626f90aca9d7055ca74c0bb0249539e06a918ca9cb178c8b154e3823a05b29d4d3a913cd53860f783c11455537e2948540a9bb013411d4f0d871a3c32a6dd41d004a037c19d54d9876e0cfa786c6e504664c3c7868651067a103402580df0049535e39d87350b3953564f485b312c9534e2f48526a9a33bbc2bc54cf83da0f741fd54cd85ee1aa438c54cb8abe167aa64c3b51a7e0ebaa04c5f528113da67b485c29d5319a43308ea8816302c42a04017909e005a7f2c0511fc9531e33b9154a8b700a405b8193014e05e4a2d805ea98b13bc01c54c38b0e50d2a60c53723f152fe295858923f152f6298840508cd41b624e84f320d952ee14d829704161b4a3dfc0290f7d52e61f68778a96f1004241856b085152d6282808d003a138a68cc13d02623462a59c6e30d5e188c1178650a963188c36a54af8dfe1c62a56c6ff0da94a462f1929090d30dcc787485190d22142a55c20f04f952a60988d98a94f3f0ca52d1752241528e1e59170a1bb3d3c0cd50bf8e6a1ccc0c290dd077642faa50c1751f95527e9938608a93b121c7634f438bd63d0aa4dc44522d5455e17e8794a11f00ac8ab908e9fa73f4c0305499911e229c89193c3041e0a1416354978dfe33c2a4ac6e905ea1c62a49c08d059d524639c837092471b8c4914699888a1a623fcc3490ff1523e0949434a8ab1b74a21540b8112502aa09c3c528254e3e1de938e929317ac4a449698d6a25a27fdc5e91ff54dc63729370a59f1b3c96752c78dda4b1a873c6eb21cd411e05190468307179c0c154398dda515294ac3b728713f760978fdc9023162494a452180a6204228fc5210ee6147aa46c3452525231e3c988c6a9171264016805ea2a701c48a9462b8c5611d2a44c03d00d9521e1e1822b06714fc69f88f84a90b193c98791aea90703547e1548187861de2a3fc04b08a951f67be8f4f1f8551ee0e88786a39b1b948e6547984da0b3a7b8c54b01a215bc7b88f7ca8ef0f84a3acd090f0d4d1e1da9346a8e734746af8c55025636d2a38c6d51dee1a32a37ce991c9633f44688e66a84f4074631942718e943d61b5825306e1045608a836ca1af047486b873b21e951b639987350191113e372844f26e151ae3af824d266d51a6312843d0c9d519e32b86510c4a1152a32c13d02523012a31c6e508a24dc2a30c36704a21944a2fc7390e620daaa2ec2490419516e3ed879ca8b319fc39e5457823605b2a2ac62704521942a29c3c71c3b1b942f68e1ca8a3072c0e380bd226d513e0258102a89b189c92f4181804a06049ac544b822e0322a24c29f05990aae14482aaa427484460f921317f1262e4c586bea88f03b48805445887a155c2bf54438dfa1b52461c75d1185390e66a8e43054a38da92fc6e524bd39fe73f8e310552338a742ce8b1d320a9467e4e4583be0eb271dccd71d0a33cc1538e4499af335c15182a919d9335e66b82a51c75060e0c19400a883041c272543f85120e72a1ece4b19fa0aa474c4f4780663d1aa1dc1fd053950e6181833a9a3b34740a1812d181d50de2a2871aa8671024012525f8036008c92f5235a86634f491a8bfca86b02d40875433a862303c09e8d8ca86304a40958c2aa02b387c6318e9b1ad240546f7542fa846273aa16c41509c550ae1b681db06d14f8639d873927c150a62d092aaa84f121463452fb8bce158c0c18e569de73bcc97d8ab4a84b3a6472582a31d15508e4fe82891445508614b86d8a83f038c012541d860a0c1c012536d86164db2801c0472005506e4f285b113d150660ee816ca813156ca04536d861a00929b0c5450e3d001602a80049e734db479c9360a82f03e41a054158bd63bbc01280e50af53dfe3b08f7ea32b02248ca541381d60d02a08c73b06d125fe53285b114ed25f64bf897c88db16f4236540f817e030439e540d8dc61de2a05c5ed213550262f385d8a80f03142cf54018ac6176a9ffd40714ed16a6a0093ff0b6a16a454b540794fa16a44bd54058a061de2a01c75d0d095006559898d0b5e2a529ffc9810b4e263a9fec9e913d616a44b253fb8b3e07742cc53f783aa07129f2c7330af1395e27285de9cab27c410c8a208d7738ec72a86bb1cad4f8620c9348a7b3101c23c5343a686282a9eac6150d794f16140914504f54e3e1c490caa71b01ac0b75389a7d60ce253cc54b0a9229e299ec42726790c860698320a6ab0a149645279a7b249e279dcf3b1c9d4d3e17d919ca69b185410c82fb27a94d2e1dd83e702fa0eb299ec42515213bce2a5854d1565267e2f5857a8e47267c77946098e461822981c2fb27ad4a1e9ed831c8e471c8c7b0938ca3af08648eb913e8e470eec9aa872294d71af44cf85c48e4729ac99e8f770e460c2417c873b1ec24c0c9a193fd250d4cf69c78a6b0c2a1c8c184872f05f23d849818a7d13c228bc8f18a6d267a4f84541533d8e461cec2f582f90432) (q (ReplayFast.packedGroup 6 0xc4e011802106252e4e375864e96df08aca094b598dd240e246ec54d099e4f3445486bc8f1f17ac331c3c1232d18de2f4844b24c2439a30cc56121590b3604682cc883f189c11490e685b30f0c11582c6815f17d4164408385b20c6c041955906e6032c3b787410ee21cfc3a1876d0e8a02bc1fe8a8914ee03544da81cb271a2994212841f008a18645dc910908b2008c479919508a518663b8876f0396011439f874307fa29dc3a08a8914ca10943b687450a7e29b4892871f11e609bc011816503ba11646ba441fa7722d32057c0832ab202bc1b980cb083d02be05782d8883f099c0b743198e821d0c5cd901b17390b6639f87452ab20dcc3b890cb141504fe57a957f17a102be18d954116e1020eaac954101961dbc3a087710e7e1d0c3a2813f12d626344c988df11ba0c6c18c954701ae03340e580771f9e0b8c5ac861905b2029c0578b6f057a259447981f303f607f413482af16fe2e4c02e8bd1100a1e6c448878d083e020a30cc26716e10b66171877101961dbc3a2873f12d6551c0e580770e86263406680d70e82264c56e82bd12ca23cc0f981fb03fa09a41578adf15c22bd440282d9112246fc041841f0c6e1e3c33188b081070b6439f87411326020c320865b0f1d02beaac813f0e8a1cfc4b5831b0e86263406b80cd0ee2032c3b7954703963f3c5ac80af0ee2032c3b787450e7e25acaa381cb0e86263406680d711ba237c3a089932a82186424c841f084e3f4c4c381f3224a23cc5b846198e8a1cfc4b58743131a035c02e879b05c61dc4065876f2a8e072c03b80cd11ba237c3a089930106561c3c6847f0c324efc4b29125057a114c5b5558781961d1439f896b2a8e020c17187710ede072c03b8743131a033406b88dd11be1d044c98fd30c324efc4b282bd16e1020e17187710ede072c03b873f0e82264c3a183ff0c2e4efc4b29125057a020c22d8b6aa77f0abc9df864096b30b8c03b873f11ba237c3a089930e8626343a28b59169a099c15e826915b625944798b5f01560abc0f984a5100a3f4c4488617083e19027e7c7712ab21d1439f813f12d60dcc1fe8fce827f556409f954116b5551e39f954701a603544af4fcf8e7e1d0c4bd80d314ed22de7e788b6aaf355e450a55858eda1c7aac1c4b70e3d56063b68ff2aaff12345e45559aa9a1cfc3a29559142d55f60e7816aaab31cfc3a18ab301a629f439f898f03de5562abdc48d178955e62138a10aaef09d456e464389fa46e4321487b908a21eaabac7292ae7076c3c355719fe252f2ab7c6b505e63ccaab6cf910c7955ae24e84a3177155a61698240aacf144c22955659fe2018aab1c8451075558628990aaaabf184c50950a9814a52f427890a8aabb1d0439f8745143a03544e2548b8156522aaacc73f0e8a5562aadc0d51371556650b873f0e862acc06a89c0aaaf1d1439f874326ca1d04a0d82190baf175c55b555580823f9aaa9c7410e863f9aaa0d5412aa317ec394872d0b3a553e0ed9524aa9b1ca439681d3039e1672aa5c96b0432264aaa4c5fb0b39551e39f87430e8a28544c680cf137d55164df80d31341550e2ce81d302cd5506065873f0e861d1450b8ab301a603544c789c12a861cfc035954103de29f2aa1c73f0e864aaaaa0cedd03aa059aa9fca1701a6263aa9ec99501a62882a5bc037296d4b562c48587178d3bd653584cf1dea1c8496a4a6b899e29aaa9dc2fd2a730a241d155378712276a47cc1d3039a23e2a21c629288554d63a183c7211154ce20a85d109d543061df83df218154c61ed83f4a15b42b4a97c1d90bb154b61e5839c9b771bc46dd46838e061a0a81dc01b207554ae351827eaa53010c0495527845e1bb432853238bd24c8aa92c7590bf61e1a97cc6e525f1548e13d827d00d60e5a722c1d91c891fb63ab87030d09146e3a08fa30a361bb48ad421d81520b440fb802b05460b943f6821caa431dcc3ba81c69fa33f447ea551f8aa604763b0811d0b3d54763a185e30ef1546e4d5951983be1f52a68c7730eee0b2aa54c5eb29a1523e01d808ea0cf154c87785790096419a3ccc54b0c2a109c31e84cf0f31515602585789eb33cf42a48f58a82315348c04ecf8c525152658cecf1962065c6e44f238552028c79153a98dd6195a915c5eb0afd41ce1bd90729dbb1dc43b781c49d9f06646584cad8332064c6564ecd85ba091273cc3c107e939de39994109ce31b3c14c4dcd8b12523a6d5c02d080613cc9158daa9b6b0a9c27993a89b57027c0304d378d524a8a696c3e10f0d34a62f48580967b108c31e4afd95fa39dc76686691db92bf657e8e710cbe39e257ec6650cc23b3a57dcafd167a066457d4afd832e064c57e4cc99a52065c0c98cc89a5332d40cc8dcc9a4334846464cc5998a3202693cc931a52065469e4d219a6e06546934cc59a4206546964cb1998a064c6584c49989236ac09a813318a936ae6248c07029a303a624c14b029204c46da4c05980a052c0988daa980b31246024c35986a052ca544c49826a312261acc35026a3002a8bc959129e25744aa84cf1c85545600f80fcaa2702e40875511a81e03f26bdc3c1038d35b66bd858b1ad9543e15282d105c954361048296aa1712b494750678176419aa84c02700bd541603c8964a8cb0064a82439f85fe0e7a90ac13f2429346668c946517ed48560f09211242a) (ReplayFast.packedGroup 6 0x324a006c053069e00343db8fb70fea0044123400d801600340894c0385a23f7a600cc8704a631fa5f5c7f70b360444087834f225a075c6444be985aa222a234c49308d23fc40324be1a10e3bfa5efc40f1dfd2f761618fc894e7077c5394b19802208fa57dc58919252aa605580609333074c64a498582320daa4c1c26718fd25ce27f89128fe3175479447b38cc21ecc001800d0fe1258663c913b1fd123f647e8f3892bb43947e0495b878e0a5a4acc4af2519254637391bc8bff17fc631848d1d8517fe240848718dd04ce34081330bfe254423e45ff92b21adc2ff495982661a0423b895180460fa4127494f80d2132a2ffc13307d204cc0ef81db0eb217fc2a9859c8bff11bc09983e10d02435489a8205003e006c94281db03a217fc4a7825904b605b484280ff0679253e34082d9226a081400d92851e664ee4047894f0e3e132c3ba825f0671253e3409285096a25641c6897b13c238ec2d98a7685b31ba417982d88bff11bc09981df0dfe1d641f0868121aa44d4103801b250a076c0e886f1129e01ac0b6859d04b2151c2ad8f3324be4ee426587070bfe023c26c82c68bff0b144f08e3b15122a3c5418a6d0c2a17fc77d494f88de04cc0eb81df0dfe45443ac83e10d02435489a8207003e006c94281db03a24d0c1cb810312c2096c2588f071e6616748b5871f0ab61ba48de948f129e38cca6a8cba929f0e5c9a1894f1336509473f895d0f5a04bc699494f929e256c4a882192a2d258689a801f0036040c09983e1072e4d0c23781d703be1bfc8a8868121aa160c0ed81d112b21c3c4b089731c2638442fe8e1492e725cc7568de31b6640bc75849738c16181475949619aba357c3058d328b2b32c469145938b2616547c0495d828204d468d4959a50a0a0a099c68102665494464495792ae30ac70981371b19255e90b8139029e360a4aac139028a052c68a47e9877246fa3d6c7ad054e0a8c65047ad993a0a946c946c994ee26d406a8a0a8827046c0b5435b8bce430a099c6812a4a11f4209904d2a4a1a0423e8023049e11ec3ad878703ba074c099806b070605b20a4c54d1df504cea92868108fa008c127875b0f0e074c0ec899903ba4724208801d004211ec35a902d02660d6c799808f09b20b64163825302910d6e38782f3011e022c2f6851c82931ad438f84b523e604b41fd897a82675494340847d0046093c3ad878703a607642fc81dd239211ec816841322d6104400e80210d6a04cc107825304a2095487a83fb1e660c048f9812d0afa4ffc0e08cbb12ae25744aa895b27e62562099d5250d0211f4011824f0eb61e1c0e981d9133207741a18411003a008423d86b5205a2bec099871f096a38ec141835b06f6421c8f98ff916b504ce340952508fa008c12781d90d9217e40e981dd0eb647241a1847b205a104c8b5801d00421ad423f86f10e1e096417982f704b6147c1b582f90602258407e819112f61fa4099802d0f5a052409b8d8b204a36223d6c02d0f5a04c470790251c211eb66d18db7194636546da8db0826707640e981dd12e6260c0998c510f5a30524c1cc2718322f8460d8db5185925ce6018c0d182230046da8bdc8fd3260c4b98985184631345f58c0b0fd231624c2cdaf029204dc6c349839d3e317c0a48e1a92e737646e98c171bda32d401582a7276d1eb63d68c571866310c6da8be88f5b074c0ee802d204a33ec6d987ad1c21258628f81c1025a257c6598b1912c225cc6648bdf006e018c3cd87c723be329469c8d7c92e725cc682913d1acd25ce4b98d6f09e632424b9c4f509de323a4b0c985155225cc4c18fd312c12c666588bf91aba35646ad802d20492bee340847d0046093c23d86b5205a2bec387825b09952bee8e48411003a008435a871f058a12d4141835b06f6421c8f987431dba4ff458c954115f616b44af4b199632350c57c49998d0211f4011824f0eb6472423d902d082645ac208801d00421ad43b687730eea1ba43738709237a4cd404783f906b60c0411d828300d603f42bc93ff133138ce6588e7f1a86321a4ccce3b19762662682c021003a03f474f8d051c9a3c14a7b8e1a851b0e6c14642db85b638bc16a8e3285b70b4416d8e3ea04b02ac8129214a77f04c408853b98046081c92f845aa76f029427885291f8e01ea7fccb0b166e3fe4591526daaf62f3a8b6c09f22d949860258104a42b13bca6f4f038e821d0c00d8f028f670b7c3d94bcb83ea42025c3c5890b0a2ce25becb7d0cc219945e54b7d970e197c5be4fc79f8e1502909c0472aa504fe09f848b094a2baa908c01308cd46fe79081d70755433628a85448b83152c86685c0901b43b41e081008fd74fac19e412da422484c90a8bf1025a2ffa3d6c1311019079e3d687eb03cd4656246848118c9461624b8ed08a0f141c2e491eaa24b186c8c2510986e60a02856d387049e09f281cc2fd0c363f4e0ba91649a4f01447e94cbb9976349a803c2f304753fce2a186e70e2d3bee26793b70b81350e15382a51a8534863778efa997f01e427e4cb78a9a284a636c68f092649b23dad007055505ce0b987b4986319946364be7832e32fa5f2ccb71a412f8e5f28c3117c60a8c5f34c31854a0a9c6184fcf98fe18ec6454c41876a0eba5f2cbe5185e0aa462046838eae18a43414d758ab617824efc6eb13bd2e763ba82f31fe5))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c275839902f5003e3e387fd0132000c64081111912003c64a81dd03a631e4091d2a118f904460e881db03ae077c63e8c79225a32547f185330b062324647400f8132026c0018c810be214cc647840f119225840ea8c7b22a24a2c35c8c8303f20a32001c003001e31f408981cf22762f6a007c003001e2f6c12f8c87029a324a007c09700070bbc3e38003190a097412d8259192e048c643836f191232541b281cf1332085a001c003015a02a463e811317b5000e177800f190e097c130825317b6325c63f805102e60dbc3d18c950f26048c64482d5229a323c0018c79039e31f494c8fa106ba320c1508c99040639c2001c00f190e097c0918c8905aa2f6c0b987a30f26098464b836f192a04441298c7f05de1f1c00188c7193231f40e6912d05ca49cc1518c8d1de2320a091c2ef0f8e04440ed81d706c231e48968c8d0006043c64c8a732269003e17788390f8e0444007880f1f7205cc5ed825518fe0f3c646812305420a8c64182031dda3bc414c865919321ae400182d70dee31e429d81dd19290f3e1b08c8908c60f3c64a446383ba076463c912d212d0f3e089836598fa0bae3008c928247044c17182ef1072044457c81230cb21a0464c800318f2077464a853b05ae1be2091c255049e3bb401182c508ee11f4783806b0962164c8788d3b12c5003e1b982e302220bac0078c8d024631fc14186771dda300c641412383f644d41ae8c98801f0bac5ed81731f72014417787c702220d8464482d505ca048c12b9285192e19641b78c950a6e1edc007846882470a8416a8bdb06e60b8c17788391e3e044463f828302460a8c1a38c8318f2080c776829903ba196433986b9192a1bec64c42eb85de1f1c088811304aa31f463f835d19320bac64182031de2323402b836119123e8415082990d9e323c03a853117d10d860ed81d703be31e4896927319290bbe088879b101605cc5ed811304b6095463e8c8518fe0bbc7768c8305d70b4415182ea85df098c12d8c85022631f4056835d1932196412586810cfe323474b82ef29fe32241508c8303b6075c0ef82990da231e463d8c950d72323c2c5846c86bb0b5c176417382e6325c12e8257190a31fc108c0a91fa905ce0b98c8504a2096463f8c8700560174933806318fa124c0e78c8d18f21a040018c9882e702a44b68064822309340888bdb0422094412b8c85192e02a40b9879b214a019464584a509260d846484173822208445ed8251190a0d0c78f87c702e6322416a83d2842304445ed824d18fe00ac1088c8504ba325c02e835d0f35017602e80630156127c2498c9119160d867858c8c86bb044463f8211190a09646438bdb00560d0c3e3821718fa499c3d0882306ed085e0e781cd18f2403c63d421182222f6c0158343015201743cd8f1f0f8e05cc0918c8882e707440ed81d718fa300463c412381520b547e883cf05420a8c0b941118686044c12f825b024631e40b4811082e7320c1cc8ef68223321c108858302e60442108cc870226084463d81d703b20fec64a8c1512ed084680781738f9e20941bb412384aa097c875824d0686044c63e825b190a02b463f8af903b607541ae836106ca048c08c8c8918f60704469896712ee254c99a88d512f20b54646846508c63e7c8508211042e05ca290c1d90f0d0dbe0ee81df03a631e44638c7c812f324c89d814b039e31f2001c00303a2075c0ef8c7d18f6325404b807102620dbc5ed400399120b84001811304b6097c63e8c85190e02b41a3883105d9000e6448bdb0a4201c4001800b012a31ec0e68c7d0262231c02e8c970f3609843e39097190d14865ed8c8905c2148409b8131190e31f412c826104a6074c6428c9718fe3254054802b0a7647847f288890926127c25286f9191a322c64886591e1514865ed8c8905c2310c63e81cd03a631ec64a853b182e00ac63f82510a4202a46424c1783a6325429d81cd225a0b840298f890152321412e8259192e321c84b859b0f42018c4b6c4a71925025e0eb81df18f63254038809706df14ec12d8c8505ae02b41b791e0812f077c64a853b03ae31ec5ed80a7012e305a463c96d191230cc5ed80a7118e31fc0158f3100ba31ec3cd81d90f8e325460a93be9803233463d496d988632645ed8c89190a0b544b68343180125b65ed8c8905aa029c4b68c7f00563f4415082a31906080c7788eed0532323432c86cf198e323a621cbdb014e322404b8c43190a300474b8343101e25b47dc8fd518fd310e5ed80971912310c619c3471865310e6008c88986709646434c01814e3ffc1e948c792da0d0c5ed80a71912094464288c71f4925b60f081091912094412983fb190e05941a3896c8a4302e403885211fea0d1c0158c00812f2f6c04b82e105ae322464281d103b6075c0ef8c7d18f244b464a813104a231fc015805d0f361f1c613cc151fc5305e8a98c158b0e324a57dc5d1227254ca539cafb0d0229cc6464afb8b06008c23e8afb19193046340847c981b0d1c0fa82dd047e1fdc3fa859b0f6e002c0864999868e31e2089c1cf133231e408987cf104a0b9c0e88c8904be321c1a38c9302760dda089c2e703a232240e6912d02260d1c12f8c8685cf0b9c640469389361a4a41ac40329890b9e0e88c89039e0b740e981cd18f232541a7912d02261f3c41a83d2848f0a841734113a016) (ReplayFast.packedGroup 6 0x514603467f827204bc5fc467b8e661cec1b546738e8248822c9c2891cfd11b62ff849918d111ae03782d1054a3e2a234c4cf122a5042232cc4912ad118e17e82192a760a24498819706450f4e3548f0c879f0354902857286ef17941b7c74529010d9621f8d2886c311142be873722d50bbe398873321a50bb61e2894a85d7106c107913e82cb4fdc0b242e7804a3bbc21c922a85cb0eec3a19088851b1ce43988368828f1bb411789068277347409d814f028d09161e083f88487090c74382a71c8d090e15482a51c7908fe28292c0842f100c89942038e5e1de20fcc30329b105ce01684991551053631186548247101c4ac41138d9e13aa088c123021d04361a7823e818713ac27285e50bb5027614f91fb0531026e18680c306c6017204cc67b28b101768fd91db0765003e3c187310da5002e053814b00bd001e0eb9524800b120482940039926000c00282e718f90016002860b192100160058c85000a2f6c138805d001632140028bdb00063204643800718f2076c644948d1305001e649800517b6044c63e8c87029a01740058c85000e325c0018c8102120d240b4826718fe07d41218811001e323400e905e80bb002c642800517b6044c63e800319021fdc2cd883300ba31e41388c872a02413c1a48c7b03ae322416e83d280bb1fec427805d000e325c0028bdb000632040ed8c891926026432c8665001e323400e847b023601b204cc7f710461fec0058c85000a2f6c0018c8101321ee41388127190e0d141bb4099800a2f6c0058c8504ce228c0038c9719163f3c349405d800e325c0028bdb0006320423f84b50976324c6468c8b0cca4a6c2c28589021a3252005c007192e00145ed811318fa000c64082d3015a002c23f84b50976324c6468c8b0cca100442481110a6e1fec64a884f03ba11ac2c48c7880ab0d3c949400f8cb2199404d400b800a2f6c0898c7d015a000c64082d3000e325c02a800f18fe002c0fa805d0f7201b47e7937b003a24a404c880f10161fd444582410222196404dcf071919026663e80ad0006320404bc2d305d901760018c81000a2f6c0038c97001e31fc0fa82e304f6044c63e80ad05a60154093815b192631e402e880f1d2e32240eb81df18f6325403885870f6e2fac0888533048232346478659222101760018c8105a61f2c3fa823f04820d3c32c8665191232340eb847b225a160c087400f822631f4056800319020b4c1359145190e049c176880f0f96025c0ef84631911002e0038c97000a2f6c005800f270e324c785848f1919003e0208c93091e32349478407254d002e0038c971916126c6494007800a2f6c0898c7d0006320413a8c8505a602b40028bdb04de31fc25f811318fa000c640800704ee540463c81db03aa077402e8c8918f632543fa807101323b22003c00517b612fc0018c81013a325404c800700e2002c63d81d503ae31e4644800f069e026a04ec09d021b077463c409d83b231ec0ef8c89000632041a78fcd01371f3404d40998a6e0264646409b9912000c640800517b609bc9498c7e800f00145ed826f18fe000c6408055013a1eec2cd8f8f00ba001c63c405d800632040ed8c8904ee321c1a2925c800f00145ed826f18fe000c6408055001e44b40eb8c89181a001a007c00517b6000c640810d0692001e13b8c86800b000c6408055000e325c02e8c8903a2076c0eb81df013631f463c8c7b225a3254053807103f200146468099001e166c8278fe3190e160c139928f190a322c169802d1f11003e0038c9700ba32240ef8c950136076c63c81d7225a074463e80a703f20014646809918f601c40018c8100aa1e847ea8c7f001e027204cc53b0a66326404c8c8e801f000c64082d3001d001602e8c8903ae31ec03881d118fa029c0ef8c9503b631e4896809b000e325c0018c810a6e162c93980050b3632143d08fd502e507e623f84b90966322c646802d253e49ca04cc40f2519017602e8c79039e31f40ee809785d6325202ec097000632041a782dd000e325c04c821718fa029c7cc907500b905ce1348c7e81331f3c7c7800319020d3c0038c970d164a4c054805d98fe003e1348c84800f000c640800f014e31f40e781cd03a231e463d8c89069e025c10b90810f9e166c0038f8f0f42017432c8ecc801f003c0018c8101323234332849310920b74644809b06c2048e7cb80648133025c04c409b83a2076c63e813118f1026604c8c8f00ea003c64980031902048c64a84a700ca1e6c7dc87c71d9232240ed81d718f2161c896810e8133000c640800f013211fc2568c8b005a026c64c817305a61c3c6424173812e000c64080551f1201c463d81d503ae05ca04dc2df0f65026620780031902048c3478af92222403478c86590136322c016849f00c21e6c7ce8fa71906026479491510ab6062c0bdc209053d026631486cf0d09003e04c8123192a14cc647800f08fe127c645809b89fe1512007c09b193202640918c950a6e3234007879b012e0192091c003190207740ef81d318f2048c644409b8132026c0018c810a7632540ee81df02e7258464441118136000c64086650a6e091464a81dd03be31e41a78c88801f3e743ec87c70136000c640800f0cb23e9c1208245190607cc008811118f20d3c64481d103be31f46138c94822307540ee8c7b192a14cc647840f0d9e)) (q (ReplayFast.packedGroup 6 0x486481943878eee03547b9886710e23d943f386b11e220e1c4b893b123922892358c1751efa181c9bb419b8ece0f1c1dc83bf0b62066c3a991610ec60dcc4d487610d6229024d4c6b113511d860ba8e71290618049f78812833716cc2b38767078e0f0c1df82a11e2226d44bf86c912f605d47688fc1079627ec3b0917126ee220444388170fce374c0cd837303c23b324fdc3bf05423c443b383c7136a05d42b383c30d923b447e083cb12fe4fc4546854b145e1d2c3ac91711eba184c30d8a8929662a3a4d8c61327a50e1e1c38a2d134a290c723899da2ea3dca4b3c1e3136122ce459899d12cd26c62d98f70933b0e1c3a9855320f236cca81906e92cf154c87790791b661bdc83747679b6e0f0c1e383b9077e1d9c502899d02ea27ea3b3cebd0d6e36dc1e383c307720efc3bb89b10be21d9c4ce89ff13f6280c2d8921912cd1d9e3a985530ecd26c675e86b71b6e0f0c1e393f1077e1ddc4d88ee5140e28144ff8a030b624e4a772c7530aa641e46d98c43087211da37dc7770eea1bea758c3c70eea08bc3548db113ae50e47584ed1905220b443587e5110a3dcc0cd860126ed385634f91928ecf1d9c833859c92cf259c0f18e149d9b01aca714ec9888234723d0c7a10e353af61e183bf1415290e06589a513f603548778a429d6708bc179937b28724a8c4eb8eb1aac2320a5f7c13517dd3926724864e9d4b008400e81049d0f11dc91d4e7182ea3936a418f4f0335392646782390cad0e7e7b4839e9c8f2894a7389fa9c7f0134325901a9c67088c11680249c2b28144b38f71140538460e895249bdb51f455a4de3a40a3dca6eccdd92a8a03440678a149bb326344af80d512d5374e3648fc314151a2e053868a935316c44d44dcf85fa44126e5c739061a4dca6dbc7771b4536d612f83709b671d4c3b390670b3d36c611792c49b5f45d41914da38bea42e48b14da18dfe02ba6cac7350e5e1cec0bd4bdb97b6177a234c5f30a7e11a26c9c0e101e2009236dc6290db5275e37289d6821b0b740864d918916465230cc4db0c313636051950e9b1702a403240b18a5e02c226ac53109a932ce3958cb2800b14ac00243778dde0dda4b6c6e512d929d62f48a7496df0e345b74d8982aa3c9a6c3c37f21811fb631487ec9afb027ca8441c385ea070a6b7c12f2985359e2c294c09abb1b74a564d5b8702533a69dc6e925bd34e62f190c89a4706cc4514d1d8dbe418a68dc6dd2491345603795069a0b02d47ee41818776060267ac6dd284133be3749448998f02a46634cd9825e50c2664c3b5267d23be2fc88ee96331bb485a4411880e10442bf495b895a15123e0d1e90f8200ba41bc0491ef11fee0f683fa8df31f2c3fa8b19212517fe1dd895a85bf07d48fa87fb106e19a416f85390df1102e02084bb0f7253f42899003045e115c229840b129111b623685ff092212242418c6088db11b4664849d092a319a664cebd09463172236c46d1d7d32d69188ea499671cc439c888a996303cc8774ca9a7963b9a652c5e7293d288e37495349413288c50445d38e761ccc99d85d31a0112ae29f84aa99471c049564a239eda288a255cb3d084612aa650c4cb205a132264fc1710bbd2d661e38b58993b03c4223857c8ffb1abc3fe4c99886a15e21b4c30907ca0da41b581d500b9325e3ad933306120f949654c958d5e2faa649d451059d32462298d68856f109c15b8c8f9b9621b2646c6130d2219aa645c409246511b62368ed099131bb41df82f11dc9321e06a8572833703540cd478b8c7e464463c45dd80de014404f8dce8bb317e464385dd0bb2075c399878a990f1dcc00745f78bee0d6a36dc70321461b6c3718ef6990b1d6ca154c83859e0b141dc829e99030efc4ed8c7f83a2432a63ec6a92a4d31ee220916a955317a42bc47ad95521eb464f435982160d623e9c10b0fa531e617e832298bf1b943284c59849e09e262bc1f10259314626787230d79312637f86d29887154c87785790096115c20393fa829b1b7c0a64c33876a54c2613c2ff1179305e2fa855b21bd30562d8842525b50e1e1c391609827169415b4c0d9c5639241a78d94980f04c409a8bec98031c243bc4bf9827a516a5fbc739061a0c2c8d7913097eb1bdc3198f49003603f25f9c3e12a492fae22093a897b754bc0c742178a6a085a57cc04b25c21162554c0770f5a36441548da094e7421c23a49df8036007c07f4999803e008c9b389df08b1260e29385e509d6147a4bcc6ff255925de1c58ca892db1a9c3284961aa9e53aa4accbf517ee0a8c5f947ff815a0e6c3ff442d8c76018c914842c92af12cc2a24953816e1efa4a8c049008a07224a5c05105a63e22494c0c125b91fae2bd873b0aae15643f549158d7e429c1ce48d3877e231e374951c9147010c04647d3819e0dd40a887d32319222e843847891131bfc84c48498dc2304a41cc023052d20ce26f90609063145482148258dd22542411c41709d1204637f87849017154c2ab946a8ffb521498788cf235e4dba3fbc1190612452a3e7c6e905ea1c7a329c6530cae1ce43ba833e8f9b109c31e47bb889a49f23d9c3c3045641ca3d0c6ef058a0b3c3bb83b9259e148a37dc5270a46102427546f78042007407e4243848633d466c82a319dd1b463ba83f48d2716b42d98ab28cff26342d2898e827751cc09d867f1a36) (q (ReplayFast.packedGroup 6 0x2e54a1d8b708bb31bfc26f85d890671b9c37f84df297620ca2b8ca95071629942b88a418eb217d46964571a25a44a453285c3153629041ef83791f0a283417e8570a25b44a4532845307163684955912d01222a4483189e5137201e4683512d8dfe1514482468da01a1a32894ca65071635b489494090566493a894c38b14ca35b42e18a9b14823dce2fc91c294832a5c54f8a411462152430a886f05fe1d344604d6d8782179c88987291a3f0f844084a419522304c54b499d8dfe40043c1873303ae176a2b8ca91152e2a744dc87490c2615c24bbc17122c522166b68d1e8cbb1bc49ea45c3949a1d3c7b78a4087173d8454a8a6522522a64896865d14ca3dcc526899d0a960de454d89e5137228c40ba896705fe26041c58a9f0c2a0a248b283a30de220a441688b1110a1d1c9be85c287170e2c1de86ff251244ec4bb833b01de037ca6d867d03fa357289dc739060a413614b8d5c933b2a6c4f28a0d209a08644ce513385ee533a896ca990cba299437385ed07821de43948ef9141a53844c093b1217228c27b9ca950cba299489490f9149a3dcc54c512997e64aaa7b9c9b902ea44a450680d51ee6378c4338373104e53d41e58fc0a25344a44b38980a1c70bd437386ff21c61c6c78e850107c2426684c86d2a2530e2c64050ff899a346a87cc2f31fd246c40fe829f21cb3484871c72911cd434e8408810a19324c487490b6933b267463c50c3a01a51c27becf7d230d42e61ef837f28e91fb612687ec9efb3df444b50b5a97650b4a86465d9ec21972521d0611486357232ec65d15210de61de83788cbb2934532865d214f0f847c2465d95322a6c853865d15291e6610781c28cbb152c54f8a9d0c2a1e6434790b50de2197495694951462279417f8d6322f942d630a84cf1df64f542f888a9238628c417f874b11611e6630a854b084e47143cc888d0e8e1d6c3ca82ff1461429e54a89790dba1bfc213854b153a28c430982ff0e9655b434790f2a143133c88646838d3e1a0a84fc6dd0dfe003c36981df21331cc440850978eb642268f3908183be1e0a3ccc4cf084e1e64838910c8db7007c9da46838d061fb479586da84070ee4101507588a247642bf506f812646ac021857ea0cf0eec9045063952a4cf454d505f877643e2827c67d0e794136aad8a94a067037c9c44a438c5e138a4fdca4313f540be36e94ae901b1dd4406501f81e644026cbc5f50b39363e0e681ca900310e4554428b9a4606cc07e901f020107de01882a703ee01ec400828a981b03d4a0f4349981a0d246c78d96a053100421450258dce39c280dd1130c11402e3f281a088bb0bdc22e4fff8bc643fa7fccc1d1b0204e47034ff597c638ec09c87ac9fe31cec2bf4feb81f23e9a7f4c3c701123f9637782ce9f2f3e5ca894fe381f20f14915873b06753f7e2c48e6686df1ba41b74fdd8d6a35da7eac04b2721080e371820321c53f4e4468897104e202440e84629fa301e429f842309f936466c88c71293a3b4a687c0f31a1e1cec7e8857a8db3543436c4fd187163f3e17b8eb09f9b13347754d91a13e36446354fc98dd6112c2f492629f731aac3b14fb7831a0f221cac753072a4cc27d3c5eb0b0120de3a1940f0aea20da7d2c7591e12167a7d0c3e92a493e7e1f288109f234b0c1634f8f8e864aac5ea4f898ee20ff27bec80905553de603c80029ed301040364f63890a461279fcecb1db2120476f4f27990e03546d74cb980de01d465c45d18ba250b210bc855042d3c7e1dc83aa9e233bbc2bf467f8d2619fa786cd930af929c62a68a709e0b1cf42b0c5630ac20092773c07300ea3a52772c0c11bd13b8e6f492610ca93b461a78fa105aa1be440741118272044275ec18d0ac60322758c7771ffa07441fe4e718e8640a2724c3db076a0eaa723c1dd06e138b60048d3886930d247164dd38e3612fc2a24db38082116a1b1c363049d354e2ad859c9a87000c6a982a51aad34262aa856301fd323e6a18002973b274c4e7837512c92cf60e9878695031624a5e4a7f90be544a516c4871459291e1e1822b0681290e2d6898085bf3adc7258ea705be399a516d053005a5592512c4d51fd652f21bcd1c307be0de46844a078dda1a9c7249439235d2816149927694070dec89449ff8e76155c2ac93eb05d927ee4c785b7152d26be29192830a3915c606a8549084e15c2428c54d02ea3142254c5a71e7e214425449ad9352184c7c849a98d22184c59e4291a6da0a44318945c841b0a4410649a58e661e0a459c55901f9214e991873721cd1da63ad85f90f0d1d9e2d5854d0be6480a3b0c69108c21d243ba888d112a22644298c8d26023b8a2b9c3bf078e26d21e7c6310419066e6db83bf078e1d9c9f883c307721ddc3b8819b150626bc54088b314e20f3c53f85730d6e297a2b9c61301aa16c43488425191e15ca1e7c19b1b6e0efc3b8877707720f0c1e393f1150622cc5388753148e26bc3b393a114be16c496386ad08361da41b983ce8337066c1c3c2f3045e34dc758419b9ec60efc5448f63077e066c53b85530eee0e1c5329079173a12b4358c75927f50e1e9f883bf1ec62a3430987710eee0ee41e183c703360e1c1508f1102ea29dc3b3869120f2106c31e888d104e3f041e59524870f26d445989ac83371d9c1e383c307720efc150819b070e26d44d28a2d1bc6) (ReplayFast.packedGroup 6 0x4a4c1634a6781aa299a99ec2f326c14cc60488f78a6230a64a645301a7ce52c296fd1df22014b763c98790a07f1bbc7384ced80f233b2636ccc903b24cea633c62117253176636903f18ba125c63350ef9b2643ba96dc4cf051201e467452cb81a2000a963c10100054b16539831308e94b060f588e2a57b07bc1fe462d8c5a1a12953c1dd0f0d47ee1ef91fa925724ac13e4b19870e2c624c2c3e913094a863ad8e47238547062fa85e323812e4e2258b92a53f156411a529d846641ca11ac235044e009294dc0c1289d386631286271c314a661c083dd06cf04641b35293a4a60b2a933c7410d1e233c5ee9130a233112c88c9322a4c70094467843b887644c292fc6271b2549763128e86a49f186c77d52499e92503a920cd77205a436a91dc255098d48ce2a186e70bd23fec21f956f1192149c7d592b8a4631bfc84b5229886a5052910d2d70c81485e0e6816ca42b3fdc9304901876a0f5c480520587be0dfc8fdc2f723d30fec0e991c2a3c30f0495e5133870244ca2fbc55b0bed0fde0f583f69d5b006c00f8eac8daf52ec36b51df8aaa178c8ddcbdb017a177a8d5d44f299a132a8bdc7430aaa1cf28b9cea10049452e20d8f3ca1871dd438c4e1981f63862851c5e91df2406e2bd85790872364a77cc5e90aae3bbc6c9844d0b013ab607e857a8c571a1c31586849d4351542bd418f817a063a74fcea11f8538660738024822b0c3408a4db987be3a7a6d7c3cb12290db605d836c99f717a428e4c8b8a9203546d7856e98b715748bd4c01817a03fa54dc3d926c527fe4ff857a8dfb1bf487943bd877a54da522c2850385290e37483c723751f8e3738ef88e4f36e462d81311c311a3634690a28d070f6c408933b03a607644718cc88b8f0bfc14485c688af1bfc14f438b861207740ec805d06e10e2637f86dd1d590de67b0838b14ca0de41da83db26362a4422b89e5203626e403c865d199205c41c48a0d0d0628c47a894ef13011a0e0ec91c287130de41c48a648cbb2044800873503b20eb222bca65237a0de21cfc31d220a206434788ab0cba52521bcca9b14ca0e2c5268cfb13ca115c4dc83790eea1ddc1de8a0d22960bf4341839f153e18541448fd30c7e1a3c87986f122ca4f0c0ba88a915321554978439f937229344bc85d914622a640ba8bf3152e17cc2a6872707960e7a341ca4d05fa26e44f28a9100f2290c54f86ff0d062a642aa8da321862a7430992f1100a216449882af050a0b8c830871b099a4902341c979146229342dd868286f3115c4dc8cfb13ca293454d8a65071640945488379141a452c5218a9f12f21f8c5184a4385fa01e430a8289055a474c40183a3114a05c40ba86c3153213348b947e3a04a293436e951d15321a0e3418a43153a2a5c309874b0be615347ae437999f6279422b89b9152201e45268a9b14ca0e2c6878379130246ac51881e3153205d443b819d152e1f8c52188ab22fa2a7a22bccfb13ca293454d8a6507161d0c2f583c11e8640948898a91153e115c506914b148a30045184a458512474c82483cb1f0a2a742f582ff074605c43a58a45153215542ef8c8b23e12916144861522fa133c45493cf1489474e30a88291056224440388ab0c8224c427986c299f7293454d8a6507161d0c46983bf1446361c54c9025137228c454882ff19f62a7430983e1237e2a7c26791d317e62a5a8e9c2ff27ad46fe47181d3200133ee3418cfa8e4f3e1454e861305fe1d342a68f5d0e4e17c48008a9ea37b0f6c47c88e2993f133464f51ab8aaa178c880931101ce2f6a866c41b23e1300695683df07161d0c2f583c118023efa67dd0b105ea0efc3748cfa83db0efc0f68a2a94871d0c3ac85532a1a290a67dc7570e0246ac4828547219a33ea861c6dd0dfe1d5c31490c31a351c9e30a82890e4d404e1448a448e4705d42a687229e871d0c7a145c7899e15340ba90130b8d46c6511901b8e8617ac80d51ab82ea473c7c285f107963daa85ac6ff0e2d35368e985c68e471c8c8be47279a9a1c9a859c7590bea1e1a80dc3bb203542063ac86ff2102222222bc7430bd603e41e287790dce115a7eac00726e93ab685a8a428fa7078c2d687d29d4305d49ca4e9f8eb60e04a3a4df7851242da47ac8f517b5363e0e887889aff0a7c1654cfb82f60b2a61acc3519f637dc09c8d7e99f730d460c4cf983b242ca512c5bd144933de67d8cf909e213bc67b4cf99d3e13d467c4cfb99f63ab42798ea08393363c0e444578bd615ec2c0855708ae3f540238d8ea32b03e45014e07980a381a7eacfd508ad464e0f4816ea297452c506518580da09fa8bacf6904fd202e39b880aa29708644f2438b8716452c7c6c3db076a23e47c651639e6e09f28b0c9df067d454e1ed915183d6091285cc75b217145361c8934687130f6c94e8389039a4d1a8a5cf6114c944f61498a429e431bfc49182930e721cc479081d90f0544a6134871aa1db0c0c9a545c38c5e4e722b8d2cb2665118e181838d290d0e2e7b08a95071615c42f28da3071615c489485d90bca1b9c53290ed0b862a6c54b8a9f137228342a4861505fa0354a53912106e621b44338871100e209c3ca881d08c61d344f290c1146144a61c591290bea50248e7912da222493a894c38b0ae2179453286e707821de46b690f921da170c9558a9b153e28344f282890432)))) (q (q (ReplayFast.packedGroup 6 0x41e44fd4e0ba0a2382c2294ff19fe20cf2832ca57051227ba705c4590e6220e260fcc1f20ca382a627ca2f12f627846278a7c9ec71dac33f4b6f8d3e1ad41158b6f28a93cfe309866b223e18fa763cabb24462942760c62f107320e426e4cf58c5e33d2270cf3f262e138476384891d813cfe79f8f631d86122c75f44e1892a120c769441989c2106292cd25924b62ada990c24f04fd4ba692c93af227e2b4292dc421084a2aaa92cc423084a2a82894d1290e2d44e613793608187030c2f049358d6a0bcc3748934a12b065470f5065890e3832767c2971d9e44e4127909504f11c8e4cb895f131e26444ba8993130e1c8c4b2446f88de4e5235ed3d526421af280ec26719413ca6260826f0985137626e90649dbf10d423784c69d9726542d98ab89397265c4c78993130e272c4c64c71a10e167a637cf09116931960e992e898c33ca49fd4c5b98ca31bc253849b09423182629d427203a496c62945b592be16d44df4c4b9186316c0124c47986e312c1518c4698cb31bc632849d092a31c2632cc6509463b1a665c02108b131d666589f2980f32ac6038cce98df3b2c6378497093231d2637cc6f093e3b7a755c8cf2399367e34f847a989f042c3d64c3f989e49624fdd25713f5053e2f48524826f04dc73381391b3904de0a781371b3d30ee61d86610cca3aaa61dce610cbe39b2618cc311876197c61f541788a6505a92ccea724b23152a22c67d0da9317662e83789d973b2c76184a518c5491e0258458a0f7143c83d4c318cc230c28dace2b19b60a9c72c479f81521e7a82bc021003a03fa6c8d0570681332e4f4893713dd32d68da9186804f00a4013800298bb31746c84c53a03a491a626ccb5189a332c62952578b6e16ac4c74c4fa4ae314c2448c4ea4af124492b540983ea3c8cab451a18dd639c2881d1031d4525f60688937884a24dc8e347d792fa2a5c4dc8a95130228c40f191a101a21f5a911c28913d144b630a93d29f77009c7dd4c4da44612046264eb99d5639b43328eb8a20731542438ea6846f440c11b9451068112a621084a88c6f44b4a04441f8c6e112c2f486eb288a4d040228f11083e022a9ccc88f114e47149cc93d4a90b155472b84090bbd18ae3ad824d0e021a7c3155481811a33ba6cbc55b0eb2365a658c5e9196151d62a98aa8a8e73ad475787151d3143de3768741241129e61c690f694df29e453754718c2a55b21e9c3d3046651ae39c91cca8bb112c7ff531f91460b3a8d2d1171f064c7c7fd47e98a8e4692147c30f051e1fa2483c235120d395e2aa8e5693ff17ac4ff46af81ee03944674147828e08bc37682c71dda49f4357827aa8b73d249735249a49203fa4bbc5e512ed51666ca833ea8af1cd49c9846f2839515617986e924f94ff6357823317d54ee6119937b8d524dea9d4c6b5265d4bee1279184a537104423c527d858e0b3c77694f2a4bb1aa49d450e78a8e49f270cd0e71c3218da5f4c09f17d140ce18190329d671aa475943e38c4249721c5c3e307152bee0fd8afaa31f1a9c9fe50ad8aea4a6a82fc375231d1aae2f3905e85df1aac1774db18dda36c230cc5e50c3141b601092fa8877189421d4cb980e232e253ac55714e93c8e1698f229a0b1aa485647538ea6310a216c02b085911ae051846a929702a44a54bf7808250525f4c03320d926660148d0492a7006c4cc4145828a254a056c0ad17d12bee00d93b8882b105457d400d85ba00323dfc1450f7d185e3538bf6883b107430b863ca8a3012c82b544f89ca477aa24c2c30096116aa18c1d3239d272e2a489caa84b0214027541788da0de2538c3c5282d27fe07c89fe94df29c45375389871a50749c4416587820e440f78164a71b0e349c6542185fe54e29c4d4db003e4e2294ac06b25290af615e808ea83f4c9488b92df086a139294ac1db02d940ce1c683b720664a521ecc3d9030d4ffe6f48168a7fb11149bd53e58d0e1a14a8593e4a7ef3bbc64c80fd004a10d47884c998af632646c946c58dd21b129f9c7370e721cc406493ef83ba55ca164c5fb05914b061f092c0a7cf3bb416353d787c24a4c9e788e311f20a7a495c2f30dd20f0c16c8eed045624aa7c8cf9104f94f3e00d822329254a4e1df86e92526070a0c3c3b9004200640c3935882430c442af8121030e03226e1c8251e8533162a995250eb2076caa44cad8bf234e2412c3e103d6209412281d90e121e225f3c31107ce061c1d945638ac617e40c485e097cb2f943328cc5195a2f9c6e153cb85ee45424c1c61b099e404a220c6e50a862fac2208c7b1e663f14312898289b7150c373851f13064ae426d8f28a77f3844a2b53b787ce54928c0c54b23014ed61598973098d4cbe373854320aa17a421f8ffb0a4e23249974ebd86223af29c7c39127410ef69c781d107794e8617b8fe385064a14140475d81f20f147f1833b088e10d4a0e44718eba11c49c3c55327f530369c38231044a30329cac55d27f54e4e39d93faa72300c44655387878a42141a080f5283930361e28c0d283a0cea8ccc1df03b61682857c549233114ee29d90aea6fb55f40b75161860a458254dc3b515354dde39b91baa0270bfc809537387861ba416c822b05e63bb4167827d04f60e348f752cb80f24b2a88cc6eb22314dbe17b9360a6cf045c92e533d8dd24cf29b1c2f522a53ace3748eb2a67f) (ReplayFast.packedGroup 6 0xb26a56875905365124973939d125247fc12f8c4f098e04cc1644c4f86f2194e23b8c528abb038c07c87590e8a52b4aa786530652157c9f5855d18e1157e2af945a8ca703e4aa7838f078a1d6419f873b2a91038e1c7803501f208cc32980e301ea3aaa329c3c50ca60cfc39c86510ee63f524c1c9ff071f0dec07c8759006a0e341c783bd0e8a02444c18c4f295a534c2f7836f066a0ccc4ef92490ef2093c01e827d0e120b222dac3791e7232ec2da4c4f998a03e24e5c5532a9e55224c1c38d01f200d411992a3239a4dec39b86251306272c199804b232e30042f785fb0185272e07c8759046647349bd8cf90e6e1b943ac93f327de1ff47d249838466473439b937b0eb2463c391cf0927f516d64d189c7134e26fc4e189c9138a16d43a582ff0a9644b207cc72313960cac9a5872313960cd41e280f9064f0bcc19340f98e46272c07c80cb06f60e341c783bd0cfe260c2f38c4f151229bc5178a8d14fa29dc5258cab05fe1d2c30990ae94df29bc4b74c4f878a465a4c1c38f0e46272c07c837b077a1d14a62898294df25d417f8c4e930727845178a8d14da292c5378a83151e1d2c4c14cab94fa45fc53b49cb8e460f1401a89cb045607e419f8bfb85e60b648178d9493971c8c4e58bfb044a08c42b08c2293971c8c5fd89cb292618224e5c38d17f60e3c119820f077a1d1454489cb0cfe53146558d3194da109c53b4cab950629dc64dd279151d31d6320913f0c262b425fdc38f0e460f141bd838d077a07e419f82f90e6a1ce41828307024a27fc33f91cd151244ec68c829d17f6313e4b78987132a263c4c68c038e96184c2a4919e97f748d4138948f189d272e4ff87238e4624ae01a837b12552586271909e8e470dec39194eb071e02441c683bd11a325ec53681f113c226d45178a7d28ce01e464d47238e460edc18181f9044a524c7034723871e02441de838d06de44041bd838f077a52bc2e3c9e1136a28bc5368a7d14962a0c2e38a8e86df25ec063c9e1136a29b49658a7680a3006c127403584da09cc01a833300a2031c193c36f0dd206fc16742ed8b662ada063c051006a0ccc139826d0dd24c7a028c0350656032c655827304da1a3c1c6838f0d521ad41bc805105da114c92c8f390c12393c74d8c7505360a8c748405186f6014435486b506f200d44b08cab071e0cac19980cb04ee09cc136868f071a0ef43a29529018e49648b090570c664b9c2a38e07053627847fa898d132e4ecc4c940c792c2154c97383b1053627847fa897a80a31aa435a8379006a32ac130827304da1a3c1c6838f00a2114c92c85a91cde393c74d80c7032203d4468808f1a0d031e92c80cb2a523cec63a405186f61aa435a8379006a25841c7827704e609b41c683bd01f254a40f892571b0900d6655826d03f200d41e1945905b100d635486b506f232ac13b868f071a0e3c0639259064e553c6cb826d03f20e3c1c6868f04ee1aa435a837924b20c9c3ac829b08a6098413984e70e460f1419f8f39272635a46318e6f1c9e3a6c7488ee71b7a435401a805103ea02a460180b507fe4b72391c38f077a1ad413b838d03e234c44bd432788a616a46b48c63139604f40958e1f039e36f2063c6b5018e1d649f791c1071a031c3ac826d19561aa435a872327de0c9c13b838f077a001c5fd8feb0bd64dd25fdc1f109ce1aa435a83791f3225ec5368a83151e2a2421184cf17f6359409e8e1a9f33154c7d247238aa61d643a2833f25ce1ddc2bf857da0760b0c31940c793fe1ad4354826d03f232ac13b838d071e0dec1de81f113f644043919235024a031ca32857c9b032b445618761244d34c679c92349a33074ca3d4cf3824a33ca4b3c9b512f6292c541896714ed340e37f871b296a1b4a655c2730dfe1b746554cf38cfe48d266fc025125202ec2ce4cab8e361ad42a24c238bf20d6a60ec73511cd302e68c8d31183a04ac6c04bfb97f6308c0948c0a97db333c6798bed19be32ac7cc8d02aa07075c3c44d41991e3502920c6b50a86490226dc06b09b554065478a77126e2a2220cc5610831422e38d825d211553fe385870f050553f6a7b82250e8a53caa7bc6ff0e8a53dc19b9113228e357483087310b921e0aa7bd13b06762f763bb8bdca9e70e24398904ca1a70e2439891471ab93d2637f91471aba1cc48694bdd8bf2267248bc5e30aaa45ec5ee891723752f768bd8fff1e922f7221cc77508724774a71c08b029d19b6309866ca9b30edc64b54d38bea1d64ab98d96a99f15542f180f9237552bea5786ff0e8a531481285e9066615ec39990d2a98b1b7437f838929871cc4a60cd5d0da652ee14b802309c552be36e951d066644026d1c5e31b4552b63ac8da10711527e35a8ff2a93b0edc1f3865ca92709b4132902e87630ec41058e06a91b444469c8477228611eaa33c97b03c626d290ec6e70a8610fca694e0785320ec26c2c97b1c0e2782610ca9f1522133c54c4c099842052c09a8c089843308409c8d84929f110c4a743b18756075c1d84e07980e48741548e06a8a3264c212898c9d9f387c71484991855104e03584129073169c4df44df8e8a0cf439d87350e720c1418388390db2009426f80671d9d509e354946699eb444423b802319e944e61339138a62f08cc8e6873906794bee19e83052641496e354930f25f5488e82b9246a23f)) (q (ReplayFast.packedGroup 6 0x18cc97340f581920cc41328233071a0dec01a83bd0e8a1b9c92a87790bca08da064c0350e8a032437380f5065f17946db877881eb0ef407a838d12cd0c06473829a8193032407a83bd071a0dec01a867f03e20c041bc82370c3211e45468a7d28ce4aa2180d2550a861ad41388ca0846f03ac1bc40f5806a03d48128333247103e67b4827c81eb00d406483bd071a0dec9d4902506f20ccc88080eb92f629f42d78a8912f628bc5468a7d14962a0c3a586130216118417f8590819303aca3580c881d700d49fe8759239a4ee439b8722819300d49fe91cd19660e349fe8e19089e0dec8e6873127de4ee43548f690c4e341439b83730e8a33e43eb8eab116a032483d833320b9031e4da897b01a229da01ac0c721da031c01a85a3006a3c3c06383c5006a1d1407583010eb64a74501919520e6512407a86b51f421d6c6429335247503d606383c501d641cc112820f232a280c07a87b3006a0c043ad829b0e8a4a74a24837d077a039c79c832f1d2218dc1d88c0d1252421c2af40eb806a0ce41de82330f6603ac06385f701f20de43ac846f181903ae19c8233041e031c01a823701d60cfc0359192867f0ce4119820f0f660ef420683390466031c01a820f046e344439d80eb133d08de3d983bd018e00d454482370eba19fc19f4237818e0ef44fd89ff01ce08da19cc7b3018e0f1401a83bd06820ce4a098a71019603d4495891728ae0de479c8418925700d40638a71078a0ce417c9413077a19fc48b8a89145e2a345368a7d180629da48bc0c7006a0f14a35833891a3131c62e47b3818e0f1401a87450dba48242d1913b21a642122d1c3c50f66521c5b78bfa818f00d40638303290e080411283b71c0e5274063440d81ce4aac11b8a8886df118479f42b395662ae42308a9481cf496483140c7806a039ca438305018e0a7c16c40c7a102031a073c0c70eb21d14a5680e70bea156c3c381d71aea0acc0ed85a281cf031c7d0840d06de031c3a294ad2216039c3ac8035077a03e41bc86b50bc2222e03593be8bc31d1492489df046200f4990440d818e3e84206455f86f246dc97485f1111a3d945368a8314ee4604547440d818e1d14a56910b01ce00d41de80f906f21ad43ac8745081a08c4a2b855f27d6421c9ca440d867a4bec034945681f303e4544436f998a031a07cca6d15062a3c546853f099e446a073c759006a08cc98b93b90dca1aa48e6804b081a4c3c2fd8cde818f00d478780c701f203cc07380ef01961d141b7806b0d6a1784180875b266a0f4ca2484c68bc3031c07c80cb01de03cc073836f0d6a01ac01a888b11a208942b085f91fc632849da870f2a061782468c6b5018e01ac07380f901e603bc01a827f2642008c57d93890eee11f427292b9237617e4a7f89a4911703cc03586b5006a1d142f7888b066e3f8c82e8ca091171ad413f932100462bec8e5436f877a4aac1b785c786f210665449501071f1a44546436f84661b94a1340e7806a039c60e948681cf0dbc01a913b1e92039a1b7c0c701f203bc06f874507121bfc36e87310da652eca22432f86f2222c955905124b208dc1b740f9806a03e487580c706021d6c1f4811921e903e601a8f0f018e0cbc07c433f9a6208de63a8895083229da07cc035018e03e411b833f203e291c1de837908a64964955838f041e50ec7488ec707624ba444a841990de3cf453e43b1a0ca2b3a1c7c0c701f200d419f901f25560de492c8453148e0cf41a0873b060a0c1c14f87750eee2f6c23d8545099a0dbc75f846d09c23b0c24582751ba63604378910c86df2b3c52b89ef157e2b3414484611d190cfe1198a7906821cec39c83070eea1ddc32a891317b50cbe9c681cf235908de07c82368657106401242c99582169455c40f9806a038e523913b1e920cf2063c0351e1e0cac3a280e301f2031c180875b065e415c4ef83bd03e200d44bd84e5067e3214924803d05920d8e1b18464867f08cc94e91cd0eee4dda197d44f23ba477a195c3bd01f2038c063875b06021ecc01a874521d6089411992ff122e321412b876b06dd031e01a8f0f018e00d41de832f04560f0c195432fa9d254a446840c7806a3c3c1de8035148e03e40f891010cfe0cbc5448a6f018e3eac049801919e50cbe01a931681f303e401a832786020fa4164c75b254e0daa07cc0e3006a0c9c78783bd059200d41de80f90b8d0c9e19380e3006a3c3c07d83bd006a171c11583c3290e0c14a404237806a08da193c03501c608de7878035148e0ef42e340f9878608da071c0e3060200d407c832f065a0c9c195c93528a90c9e89d80e281f3038c01a8a472275038e01a80e3290e53dc071803501cf2f7419c40e3806a521c3a280e301ce277ca7940e7806a521c3a290d301c6039c07d867d006a521c19c87750dfe5302071c035290e0cf4a7e8035806a0c0c9a580f8806b038c01a8bfb01f2038c11583c3064e0cfa07cc92b01c703e43ac874501c60edc181832b0bea156c1c7915903aa354a1c7c0f91b420cae0718303076e03e41c6874506560e3c9a583b126a215764ef8e06871f038c18180f90e8a170c4b0432b81c60c0c1db81f9044a381c071949303f10b26544897b145e2a345368a7714962a0c21386130e960bfc2a585b32339038e07c8745071e15743ac80e32a9e0cac4c180f5066a00d416487372a91) (q (ReplayFast.packedGroup 6 0x1d6c4084a6f8e861b74a8e838894931cc44734a478dba3852515d3cf053d280e69f8cc893ff151419349df85ee1c0434f90c3286228aa4d2c37f07be47a24c2c2f70722260a37ec6dd0d3e1bf24c1c6b52345259e14286bf0d6a1bc4a4a494f80d654aa49bc57b1d4215e4a3280fc926b1dd4845492b87063b32494c5e32909245e2f18e568d5f0d3c3574339861a0ce2406c74326a1105639b84148c5f1ddc40644dd8c5e1372400c55710010bbe1778fb8916f500c9f2488b806a548a418d05524651fae01a90268a770b8429d47e385ea4a4a3ebc75923811ece1ef92a08ebb18849b347238432474a145c04305151be639f8f8e8db70c2c6e546af85ba1be2216c49f08591a3621a8bf68cfb0e4435a806b274118de1c887fa8c5319fc75a4619a05e1bfc17a83e10f0a400439a872903b217e468094c48bc30c4c8ee45c7887a11449b6906d119e45ea2e1c75b0b830e2c47445b58bc60634a4245a38aa63c32106c249041916462a491568abf1cdc357922a8abb4b7c88093250812513a1c0c38101da07bc2ae948f02dd136e17b84da8abb17ac8f0455ba81e3b8a26fc4131ffd0476784811c89b71b94237c6a926c1118e1e0920888931ccc67c4181889210dc0c04457878e43da220c5f526d110e63ac817a883f1bfc93b4419876a0f6c32e44138dee513a206c3cb20910f4e45b9058878b1d64a0392e6878707d479191f4876f2a8403c89e886731d6c19c43a18a962a0a1c6cabf158a2b3ca088aaa86fb0b0c194437b88423d621bbc6db1f010d064678f04867f179480c433d949e133c52a433b8e021a14969869d14e50ce61f4811f06e10cde4c884cf130d0cce314868c865f2aac56284cf159d0cb65368a8f099e2a0a194c1ff21190b663a682d8857b011415e43278dba3492183caa10b66261a182c9e90b4a27aa181c3a1156d0b6680b938a846f0f848df4233846628dc3a48a3c84671d2c3a68ac08463517420f422b93d601e455142259bf2366c0988c3683f31bfc36e86d6831f169455140fb8d4e1102063c1d30f1100d69f8910b018e00d41bd94d8806b031c9db80c7076e00d481286e70e8a478c18180fb0456118cab78eb305e64dcca4381f920ae0de491182cf04ee11e4418846c81f700d406383b70e8a40948f1830301f6063c703855d004640ca0c7c303076e07e41128e0681f7527406340c98ab64b9a063c0350fc600d406486e7018e08ac1e1948705b20bcc1bb8739060a0a7c68182ce818f032419380c681d7150c7ee40e38eb6261206fc6ff2251031e01a86e701920ef43a280df01c60cbc84080c707a6222c07d40c78192037c3a283bd006a1b9c19780c72102038c3ac82330bc21ad407d40c781924c5c07183bd01be1d6467c80c701d6104c07dca8914ee0de4546869112fe2a0c9858a8e81d71d6418080350dce1d1426f913b0b8635749f587372895031e06480df006a031ca4f85430d6a1bfc4a7808b0df6515c19d40c7877a037c064931701c62a240f8875919f20de479c80eb14ee16d45478fab018e1a3c97d8fc51fc5031e063893681d7420406f40e381be1d6401a80c90e8a32c481293a90aa6038c07d8337065a0ca421c90d527f5038e06f92390069037e01a80eb248203ac07180cb006a037c4198237077a4aac1e985c681c700d406f86190bca03ac06480e30d6a01ac97d93eb01df17e40c4940081c70ef411b803501be20cc064931714ee2a2430c80eb25560de40718425041e08c4a1d84591d2231d4763889510de29ec53e40e3867a1cd4a0e80671a3205ba06fc0eb006a038c07780df293e150c7c386ff09b61bec219938881bf038c07580cb046e0ef495580df07a62a241bc8a77260a54042b7869110ce29647b2833281bf08dc95580eb01c603bc0c780df01960ef401a86e70e8a1bfc89d867d0da60f4c70584cd15120de40458a8314ee170421285f1136a341c6f78d8f2129038e11b80eb077a032401a931701c629dc18392550a861ad403592fb044a08c47e284db0df610cca6d4307877a2a249558379060e109419e820f19362a0a183c7351a324fbc0b4423781d600d406480f30bd21faa075c0350dce03241de874504662784075867f046e20cc2f286190ef20c1c4ef83371f0e0a7471d83390a861ad44a785f91802342406143398dce0de491184792912149c38a8c52860f08dc0648035067249542a186b5203a0c1a19cc035046e1864075867f077a03241198a8903e20de453b84250672519c70f433988b200640208cf312f508de07580c9046600d41de823724aa527c2a186b50dfe32844a7808b04ce1bec6c840eb877a03241198a8913c200d43a2902527520de419c832d01d6533c419948d264a133427f8a4b08360cfc3478a8f0512292219fcf69116903ae01a93a9019208cc1bc83bd01d50ce601a85e901921faa119c0350dce08cc9fe844f24b50cce4e38ac129422b22198d12115790ca63a2832901f646147c0824e865300d42f48ff1067a45d4182824e860f00d430c85e5067a1cec183941d17b601a4221804f1192141426140f5a8ce384a064c0350e8a0dec1c680c904560f0c377956f05b20bcc9b99025059e20c48b084570e3503261c6837b006a0ef43a280c9066a0894119823104ca0cc419480f50eb20ccca49902524aa33e40f8808b0b690cce60b86190ab6) (ReplayFast.packedGroup 6 0x1cf679c873c86d337640808d42851b21a4146837323f6282a146c47f10d20dcc495828d13fe0da444e49ff9f424aaa146c86906e647ec1468a82913b47ec541428d90d20dcc49583691f4247ec9f8847f0d521b9444e8a8d14ee29f43a484610be63d6476b841b212e1e049bd913118a609541464949951a2784372847f06e629f444e857108c2292c14b841f1d260a24547473d83e2376408094671a790da61b991fb0dca1aa498793f10e821d6ca3194691dde4db439e86110c463e841b98a8d14fa0da43b3893985fa292a495c04f13de2b14544836f809e0dcc48092ad06de328c4bc8a570de227145669039159d23fe21d8d931f9123d64008853253e4c8a44eccb327b2193a418d4330a4506867a781a09017272406a8aba8ebf2ae406a89c68eab0dcc860467b8b4a322a2aec9e901aa266a239c1e1127111360018c8f0552353a208c6f708210b4e16988ca8887266c0678964882705d450c43f782ea3f021eed37914190e0679c8380879f26340f189be8703039c648404f8702013a1b7c3c107ba0fda185c30b049207fc10483ce810b0864042435f8e7650aa027c04f0eaa298a173c6910229062644d866c810b1a441b7404f809e0dcc0c4404f9f4200d40278a4b010a29dc9f88a8d0c2629f43a485491416455c4bd8867240102161b9808503131d6c1f2881106d102167d0804f27e22a34309837314fa1d243ad8cf306be48c40c485e9243a10fc8128831010a06f47884189806a282c52582fd03122a0c19693c8831300d421984df082624a40c482e688671554611435f94fa2a34532869106be29b41c7c423195226a21afca7d151a299423089fb0bd20b0c40081f108f2519c71242c39002505422680f70b01088e10c8bf683d3279434889f08233169c54941158a92169c984404fa2660dcc111804f1a0624aa027c22306e601ac0278035022a0bcc4c183e90232038c47081e9061a074c9ff411586e6013c11189490eb61ad403582c3022a150c7f9836701c61fdc77b8133257210cc221936c822b472401a8d3114162a34536861313c229f410c811484473e848e48223058610945324223809e47249558635044618ac1bc875b151a29f423087491e7a3d6443685f1113a32343c142c3809e088e8e48a76841b40349478524823b48f450a4115a442304a027d133009d03a61df903e809f03a401a83730586013c07880e1022a083403582f30d6a088c04693f729a204640b681cd03a2074c80091fc822b0dcc33d8373058603a40278115023a18d41bc91c9071e047464b855c823b03840788743023a155c3ad8811209e0d7c1b3429184120b3208ec0e101e2364c7198290822b0dcc239804f86e629bc1618373022a29d40278d90822b0dcc1618115023a03a464b82f31e1e18d41bc89ff0ebe3ffc1c7475f8c6a106ca32880b05cf178c2aa88f4822b0bcc374875f049a1a7c08a827b1c6629d49b042c381d20dcc161875b0bd21d0c01a901907920f9417388fe858703a41b98d05058529be0358d24929309341b342c38c6a3c3c1bc8d530e860b0c688838f871e18d44a48378858700d478782c30eb6178c477863506f229b42118a0b0aaa178c0658743079229bc8dd944f151e477417c91d713c1354e16184738c56354ca8f84731b250b0e31a83791e1e00d49f8838f0e8618d41bc82c31a2225265368a8312922a3a688c75b1f3e0e224a4c423238a225442e853f27590b0e3ad87431ffe40ec4a4830907ca0b0c6c0917a92933ffca3285550bc60f2453788f4823b154c08e90f081d3288c074480b94fa29945368a8f08d22a0a074c0e906e63614347920d1292202c0358d1090171a3c31a837910160e3a6c2c3730c6a03b46c2875b1b1e365c39d80e29b2f1d0c3dd87ea9b1f03b453a8d8f1b234db40714d8f81da019c22694249b0b0dcc78789e106e63c3ca23875b1eee1d0c01a91b107122a0c5368a0b151e08642679187196a22343788f65114a1e0c8be85f12822294a6c0c8110c651ece185875b1f021eca6b2c04904750e061b991fa85cf092485140e98702428c00f80ed078207bc07482e704924a621b4c75b06d115c63ad830907760f942b849af899a26ba6a9c30b04923dfa646c6f1191934fe1448e92982f1ad460b4d25823205aa688c0ed26f9342e14487232a75088e124822304f5013e116804e9a131cbc6904d0383a6074486b41e983d204640b6467b86ce04641f4867b0492340a64bc3b9192d013e033804e9a0b01ac08c816d03a2074c470408783a605b2027c08701e211340274d038bd2406a1b3c3e906cd33ce18582492855338691494a891673e0c4598364841b10fc99286ef0bd210fc03583650af2200407087370e763be47198249041a09e4a7c934099770fa408f836a86031ccc39b8300996317b40429188995707ac1e090ca993f0bc46384c9ba51244bc14a802481d303a493f4c8583aa02ec9d34c7187820e4495e4c178a86305a62ec6ff293d0c061808d5c989f23e49a34c3787c20bdc3fd4c1d99c219a46854c17887e436a16fc25d05bd30361bc86ff1fe5300e64f90b6948b083c5224bfb8f36018a5fbcfd3230d2f7620d90f097b70dcc64047e3850a1f8a5b7d03b29b929e6750823a8fdb1ad430c470383360f22351c4611d7d0cce3ad87030fda09343518332945328a40cf4a7187ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53844ca4b95972a0f042f686e11eea239a5cac5ed078227c4568860914b20a246019019053653847658b94980717b41e0874320312ffe4f8828914420bec2aa86151caa4bc441488a9180650825fbc03514412f8e7ed90a492b3013c1ba8a348bab00d4506444d98de316a1cdc9a301aa28d21c9c5d509c50dbe23f847a844b15341b74051806a01445058261248504a601a8a0a80a30dfc77683930722096412f8253006a08945fb89cf02520e6c02881cf0f59014601a825304be09641c8839306fe08945fb812903d60144045439b806a094c12f825907220e4c1bf822517ee04a44fc896b0216384450b4245889a350210ec01b2a2904a64e7896b1dda0914094821d02622ffc5f1421d939e3bb41cd8df31bfa38141538cc31f0e06a4620821d1b8d0e6e4e78eed073637c41548bff19810e6e4e78eed054a0a8c65e8df51f0e06a46208dc1043b0e6c4fe41298212302c0948131025634ac10e8d2e8253042460589590252306c1518c18848b273c604824f003609140454c099dda1eb4127801f2a4a04925ffc2451f0d2fde1bf8eed04a6070a112c393006a0dfc7768253044a070c4e7422587220dfc0ed83f1072600d44b58eed04b2097c1298261181208946238bf717fd3026150837f049e076c103801b072600d45108eed04b2094c1308c110f5a317c6048691141a25a40474c11806a0e4c1c8896b06fe27e40858bf3142d2fde5fb8131188d30261c9803514392ffe6d4821d1b592fde6168df91c1208747014bf1a26a008c6084bef97de2fc4614848918552fc624684911c512fbe7118c250946389257ccf391abd2a5e0ca8cfe8abb15744e74a7581ee3bba537c3c11c39298e0278a3106ea260252ec74f221e0de2501ca971eda29724ffc0cf03c651f24c5c3b507b640bc50149558dca0f6c17b930f205e4c424a8c28913163f0a47fc63506f123ce91f8d6a8f6f25bc2d98a348d574d241d9418f831e2a822ffd1490e3110dea2090010d5234742fc91ea852f0efc99f41c9a2d6189431184e48307015c03a85310f6d06060e581c7017a533206fc6090535003e0fe800f01be1b9c2a18cb1119631ec311829881bf037c4658049008a451c4a888fe81bf003c35381fd11fe347421b91af01be451c0c081df0306138c817870f19e1037e47f800f0d4e1b9485a400f91e61aa40fe85ff052e449c0e488ff0dba23cc465801d0092011435581c101be1c2c27181d3001d037e36e80de8bff23fc37f81fd12aa179c2ff895503fa232c02480450d560a5a4aac8f30d52232c00e81c911fe1b742719098839307f42f68955119627fc0228049039127fe1dd829692ab07f43a091e3052d2526027934291e7451c47f86dd0776252447991970c46427c2f5910691e723fc4a4803503fa232c6b288f312a30074355896092930eec0fe85ed0bfe05f4495c951119523fe304943a8bff17fc8cb48cb83fa00d411d489d85120aac87493c2828f0efc1b982f1028d1f3630a84270f9a3744347820f0f9e52540e18d3b0a7a1bc414280772786436427e47f7a7ce222a3aac2190ea91ece10c905a8eab00d44fc472792ca0a244ba44d9808a1364929912b241119c6338847a8d3b1994706462b8f8e21142c58537242249ca2b8c5012809104691a8955082233640a08bfe882325545f78bf087bb3024393436d8032332a159ce9d220507a6208847881eb18ac3ad8cf306f207a490282b301ea3c3ca44804f08f627ec1bc91030d3a288c57c40f58eb6013c07a824d08f6012401e804b04f231341afc70f2a350ace0f49205009e3c3c4fd8d5f06be11ec75380f5133e0aca126c6f701fa4db41b641e9a40a013c8e489fb01ea15c40f48a2321f20f720f4d1c913f60934124804f03d21a7602789fb08f63a9c1bc8c5501ea06442b882971d16440c249848d29ba51cc7578e4b05460b44801802b119633f20f4c25b04c609548f78eb5287a07a44f743dd88a61a72159c2b307ba54f4230953e81eb27ec0f880f488cb02ec232473d8086538a186c30d1ea51b7e45c91668db3552c4b2435f8e660d7a34ec0e71d45013e01a804e8c2f1a74344455f938a295c562832f076205d46ed4387878e324a162c4450abe193a146c6f723d9026e71982c4809f013c1468c7d0c4e36c437482f3070e08bc16780470c4a009469b83730d5209ec58c92c301360f94a2f404fa392013c14687551511171e37687411e390dbe2f98efa86c325944c381011bb202447bc895e86671b94353949b06c251a492f428d851a21a402783730666287450686e50c2e1ff43ad8cba86670dcc199875b06de1b9430b8cbb0ff90dbe434804f13de2a24027836f238617e45624333851a21a41b991fb14c90cae37286a9261e113c931430b91fe189c5c9428d851a3e84185847f10d20dcc31592ab06561aa437291fb261e2524185832b0dca1aa4987833305320dcc8fd847f0eb618ac23d88690e7a1fdc23f92ab13c229f45468a8f1496118469f43338eb6204420f83e5052d0cae434804f1ee62a22185cda30bc61d6c23f837306561aa437291fb28c6465c47a830b28d24c3c48b9325004a171c7db432b88fe18ac434804f157e2b342d58461151218ac23d85550e8624044bc87b3053e0ec4749430b8bc615543a0875b0dbe188c199830b22f641d423d830d06124db419584090db1) (ReplayFast.packedGroup 6 0x1bc0a08dfb024e00d401c807f097a010473393c504f612c473080570a5605cc6ce812f1a9642b400080fd0202007c45c844514f20a847c582d503a23972000c1411bf6005472f8e67025e352c2588e610b1214ac02b8127097a39ac01a8cdb16f206442358e5903fa1a3497082211b6613b4000807c844306dc0da903c82e70504058c1cf1bf501f60528fc700f901fe0a08dfb007f30e40e781368073049c23f93c5097a30e42518e66802b336c052812709ea005423f84810932125c7308c391cd609bc03682751c56007472d82a9208e4a343d78e6d0f260b5c174401599b6005461c84f5014a05046fd88f31fc205ca00accdb002a007401f803d1c56352c01c8e6b0c7613d4019807f107e10c42b58e6680ff05046fd87ab1e8e065c0e68dd4807313d403f82751cb6411c3d88865016239b49468038802b336c093806d002a01fe25b80399cce4a04730401599b613d40528e6b00fe099c715863b002a39b47928863113e1a5200ac1411bf639ac093806d00fe23cc66d82671c5613ec31d803509ea00cc29e8b7903a6149c3f7883f007220d421883ff002a10047318567043e088473091b501a64a2c6a586792355149e27a80a510c6150227dc141072707346fd407f806a336c27a80330836029429e8e5b04f613ec6ea83930a8221843d4807f05420a9472c89d711950e4e29e81411bf6049c297852b0a5214b47368e611cc639a420783930fe222fc363852689f713d405281411bf6049c27d854111e714b43afc1d31cd113ee27a8033014a218c430883f0f523d1c03f8191032e0a841528d4b1cb2040446585670c6a10c20a0c75f09f6352c0a08e6689f7077409384fb187239a447987b90c0a3992479c0bb024e13ec61c803d006a03f4a6685eb278e076c0928e770af11f8e01a81008f6b00d4081475f9cce04d46ce46d5806a0412321c1d71ba918fe0ec8dd48c1f180473444fb8296399a27ccb250ef111be39f91e2868f08641a3863e87471ed47de4347a3223ef2101c2fd0432461c1448f7d220a22341718373104e54b41fa4185830a080a185d4531d650b7e2a385df1de50b2609583d2858b23cc5fe42af84e60b7a0a6c6a91a3903a654680e914b20f6c0a686e901d22964a7a88e3058a52541368d3b055e271c0d28efd1f450abe0a6803529ea481415782c5292a09b469d8077132a28840d08a3c858b053417a80e914b20b14568829329910b163788035029a4814157899511c60bd451080e914b228f40f589c71d66417c56688190c2a22ac35f828529910abea78814c81d30abc0a68eb301d10abe5fb814d01d21bb47a18ab9240a28f422b8ac92762327c4ca42978d4e0b12074c14d046e2fdc5668ad101d22ae414b88a9055e133430a9205147a0bfc0a6830b0592083c4b381c28593053417a8ab90c2a481451e82ff0592106c94b940b1e661d7c347878a8593053417a83bf240a28f45309287138e0dcc1ba82c907f90c2e566814d153a10941858c81292a0dcc3789287148a4f0a185cacd153a10949028a3d0d1e471c44a889710de20749e8899529c2271c2d88c86855f03a455c8acd15a205341df9205147a0bd4374829710b222a485b93d5050a1bc40e182cb292a241410780770d1e461c44b881d055e2a741de8425144209b453093d107fa271c164c1ef13290abe2a18aad252e13ea14bcbf7102e05349028a3d27a207b44ca40e995a22b34074814d11a62b2455684cf0dd20bd49028a3d05fe3d0c4e38175055e0e8c1428296855f053441588ab0fc642da074c0e9029b481451e89f1172a271c16482af155a1b9c98d8a5905fe00d4510814d159a11bc564817506162b4430a822325ee4592185c2c9055e2ab498d8a59172a271c9028a3d006a05345668a2108de2b240ba8e55061601dc90e8a9d05fe1b9c5f98d1f0dfe2b0411987310daa16ac2f9854d050a4b8c7b58347125d0536185807705920abc556931b0dce17a42258527234213e468e814d0e163cd493b44f9855e2ab418580770dce0b242f4844b0a4e4bac0a7430b806a288416482af155a2e544e39205147a06844ca84f9159a1aa418544f9806a288416482af155a4c6c52c86e713e22e544e39205147a11bc564817509f22b445f98d1f0dfe2b0439886d51f960a144418807126113e61449421128624c2237c5e917fe176456842af97ee27c45ca89c700f213b41578acd0dca13e417b846e8343033c82f81e3034113e61648b95138e0ccc60489951036033c60142af862a27c45ca89c700f2395427c853d0a7e2a7460488191036201c3f292f3055e183c171819d064e05c45688cc90512296227cc3151caa27c45ca89c700f2190c20d8423153a302440c880710b64bcc27c84cd050a0b248308ad1099e4c945644c09972a271c9028a3d20be3022321c9f1172a271c03c84ed09fa190c42c868f1122186463a42c985922fda601c1e320150b2655c8b95138e481451e831505f61d7c5f98ac1059208cc89085491916219c1078e55159a1e5430891cc972b2e546058acc972b481451e8dc3157227c46018ad10c122964144803514420bec5ca8aad0782395494b872323ae4a1c82491692a79302e9028a3d1b862ae46018ad1006a28845ca8aad07821d04372920915924dfc9d88a9d181319f44ca4c039b862ae401a8a21240a28f46b68ac92762)) (q (ReplayFast.packedGroup 6 0x2ec36a400b9cc6050472f80a500fa11fc0008d9d006612cc25f8e671cc230e42c4802d297a212c427859b0f4a544c005808787263752019ce630282397c03e847f1cd6399c0198043007a012466d8c391c5618ec6d540339b3a029403e80170066160c2c385891cd2398425a80a1010e415c33f8f1508f9028661c8e630282397c00b800103222fa466d81b302da3d8a019cd9d1cc6050472f80a500fa11fc0008155096a3984a5e884710961ea42cd95131baa0a1c0c881a3035237ec66d803301424992143c00100fa11fc05284b51cc252f4425859b2a26375400b8c0102ba37ec0ec860e82ab367473181411cbe01f423f8017000230e4016815503561e6c3e395131baa485c60041ab9872000403141558282397c016807d08fe00040c88be919b606cc0d48dfb1baa3e5c0054141814a01f423f80170002012c25d84ad0972399c61c8e6102aa36742c481ab1cc605cca5e8cdb109655842cd81a9028106ae61c8e611cce36742c481ab0812116c21b876b03a246640b6867e83fb076c21b4155802e05546fd8e670307180401c41558176012c0a987b4802721143e384670026043a079c5fd1cc903760e98dfa810302ec01e81550f6901f603e8e5f1cce020461c849d06f201f400b8f0f1cce3ce495586a926f61b9497793711cd64c3c39c87310eba499a040ce67002e3c3c79c92ab00fa055404083e325dd02061bc80811cca005c03e8f0f1cce3c5c6fd80dd0a8a00d49b292ab1cbe2de4241849b1cc239ac13786a921aa38ac2eb91431d4a342410c941a81bb183c733408181e6399a03ec01700fa399c78792aa80fb160c06e8e611cce020461c818300fa06ae000851309fe336c0fe8e62830703747308017000251fc2048e6303fa336c69181831bf50206733858300963c5c03681551bf6367404081838a8a060a040ce670102060e3058e648103012c00b83c5006a04142f684ed01ba39840008b790a2613fc66d8e6301420204a898dd503564062040c531080a06443e487cb10aa1ea40c184d701021ae414382a101be39621e2c0dd002e2de406080bb06da105c1f183c4882f005c1b680bb1b3a03747308e6725561624501848f0d5a39aa06ec04b002e2de47f380dd082e02fc78486211186503c3a892ab1ccd105e01a926081bb005c0258fe7080e2de420b80dd0c923c64a0740dd81ba522400b804b1fce11ac322827e88d7030405f804b1fce101c22a86eb16f2503c328867525ce11e220bc01700963f9c20384550dd6241c23b44018b0611d2079cf1701e50ffe2fe8e6883cf4fc465041bd83ba367200bc017014903ce3058dfa814b399c03ece650c1617f43af8dfa80f706f480c403fa91613bc201921b0f39005e00b854500fa397c01f8e630806005c2b3800108fe399c03d80f301da228c66d803309e610a441d8843108a1e946be8c39096a36247308a811b3901ee03e803f1cc6397c00b80011e1e01ec66d84f3130d01ee00b80431146288c047403f9cce005c2a2807d264a138ca1684e71e56008c20b85791cc200fc6538cdb1cc211fc72f800100f612fc3858c391cda35f429c879b108a47e203dce5f194e336c0198001098e02946fd80a10c0239a40ec81dd1baa36740ca817703ce01ec1cc82a1209902960ae80a487a70734110c6011bf501f600b895b044212e425d807c86b721ec2dc407da41e01f2110c0170a8901f6735876b0d0e30ec074401796f213b4400807d1cc2005c289843f009615d4288844b1e16542c66d8f191ce2066c3f581370f721a7c070827b0e1e18b209bce2b000230e413f87151cb602b615483d2802f2de472f8aa90e661cec2a98a7317c230e4016847f0e66154c39d87371cce13b42b38d191bf6002c00b879d0a0620f47318403085101f67338567000201f46fd80ad1cbe120c3008e6903b207746ea8d9d0172162408787d110fa16e2056ce67087e112c056813702aa1ee20fec49102e502b627f8e630a62144c66e8cdb089610fc03e80571cce13b46ce858906f2123c73580ad092212f461c40ad9bf63674000816d04de09d47158e5b208e1eac3d387cb015a544c3218e5c8283544c6ea407d9cce000403e8513087e13fc2258cdb1cc6050478b8153187236740fbc4910b1205ceab88d7c8283399c3dc8137987212441bc407d9cce000472f81d3039a073c7348dd51b3a161c53f8d66807f16242c28d9d00730774734401788fe399c2f484ed0ace2de4016800b0f3a20f481484291cc2100c25993351cc622dc97586cf288500060a08dfb007e000473281270f7205046fd807d1a96522401e84bf096a00d473080a50226005ca6680bb028237ec0e98e670b421dac3494017828237ec0d18dd51cbe100402b8e670072336c019806f19c207cc0e981cf1cd236746b380b9002d044e08080fd018215e2052c777036e07c40e889da80ff0af413f407d82e636740978e668003000401cc1411bf6049c03f91ef006a399c1458d4b025e00560e78d9c800305cc0008137187100060a08dfb03a239740e98e69039a37540b98d9d00a6000400a8e5f19b602940378127097a0104133806d1cce39ac01a8e2b08fe12c409785871cc200e46a590ad00fa040421f929123d6398c2788a2480fb00c4052819106b642a40fb8e631cb2102408940399cda30ec29d40019cb6005472f8cdb014a) (ReplayFast.packedGroup 6 0x11d43388e6909ba469c2c38ab080a7002c6a580b500a600147318403006e01d404f80590f21027e0028e63080613cc0058d4b0ad600dc04f842f016a000410a80db00b21f0a04fc84100b31e4c02c408780fe002c6a58e671cbe15ac0028e63080600dc00984b5006637ec735876b0936021c66d84f3085220ec3e38d6f0ebd021e84e8d29152901fe0058d4b1cce397c2b580051cc6100c01b8013096a00cc6fd800116f2064403f81591b3a151405a84ed0bda1b9c06c85250f8a06e482188431cd6126c214407f80163e9c7338013096a01b400e88fd08ed008601980b0802700cc6fd81cf1cc236747ef8013000a398c73080210f92215426a807f1cd216f404f8dd480ff00cc06e40219b3a002c6a580012869004e0058d4b1b3a02d40028e631cc214c40198dfb000213b403f8e5f09e6336c00991a900421d7a009c00b1a9602d40028e630a62000484e81911cce120c2c4903100261ef203fcd9d010e39942768e610142336c03f80051cc600040fb8e66814336740438e65000a398c7308531006637ec0058d4b00022de40508e5b01e630e401480a91cce12442c4805f00261e6a079d561037206ec205904304f50286ab0804720423e8a043c4ed000a398c0198dfb09e213bc66d8e5f008e42ac93d81911baa002c6a580b5006637ec0028e63010e1f243ed81790b7a1d7a043c00b1a9639840008fdf286901fe0ae8c3880fb144c2a24045816e3752017c8ff08550086939858b0fa2213c8294005801600bc66d8021007600140228e5f0a1212c40c1404580fe0644002840f013e37540228e690016352c05b802f19b6399c00090310f7a1f640bc85bb00fa138a03fc02f19b6008401d80451cd2399c046807d8a0a03ca002c02f19b6008401d80451cd2399c0058d4b1cc2161403e808d09da14142848e651cbe0014ab194b680fb01147348e671cc200840058d4b013e375405b80010322050472f815501e500860228e69005e336c73384cd16f230e401080a10152029c7328e5b1bf601fc730849120fa16140058d4b0002558472f856b06b6359a022c00b1a96027c6ea80b7005e336c73381450a0a14247328e5f008a30e405580870f7d01160a2802f19b6142472f85051cca13b4733800b1a96011473094b710762114a5f81bc808b05140178cdb008a02240058d4b1cce142472f856b006e141473284951a5213b404f8dd5016e000403e8e2b032640c44db87c5096e210c735863b0861064e0058d4b010f064c06e407d828a00bc66d80450a1601f2022c00b1a9600bc66d81450a12397c2828e651a521434276809f1baa02dc5bc8045011606440438fa31bf501160058d4b1cce15ac01b84950002007401d8045187238aca45879d107a3e4ca5b8431223a398410c896313c605ac4a7902a828b002c6a5809f1baa02dc0178cdb1cce00040a28e5f035202440478191003a40c427187bd0b76412a0d4c00b1a96051472f809f1baa00bc66d8e670352007401d84e3187216ec24e8bf901b906a60a28e5f0016352c04f8dd5016e00bc66d8e67000202340c890310f7a1f640438dfb037606a427385bb02f1021e733809f1baa182c0438e6483530f1c5bc940c828b00bc66d8b7922b6141c48990ab078e5032050cc390156008204fc1d91cd20f4c733402f805e37ec04f8e690c7e00bc6fd809f1cd2002c6a58199014a399c043c1dd028900be266802f010e1d7a017ce670016352c00080a1081e06a472f856b014a3bfc0e785831b3a07346ea802f206a544a0d4c00b02aa0292050ce611cce002c6a58001014a055472f856b035236740e98e691ace211c7c9802f014106a6730800b1a961d7c6b7885f1acd027e3008e66810f30e404f802080ff141404384b3096a30e4054807f1cb5021e28285448043399c73180f31cce002c6a58c3900520004010854508fe017c3cd87c71ade367473381cf044100860058d4b00520004276850509fe336c72f849d004206640cb80868347129c733419589da15120c1c40924de3caa0b9c3ff1ccd057625d854482ab102402084bb24e105160058d4b016e36740aa8c39014e26640a287dd1cbe05e42dd8f0082ab078400581691b3a352c05b80010f72397c81887bd0f8e3734a898e610b062f7a0a0cd67272e40c207fc10101fe0124100407d96f20b0201cc49d1ccd00866be809f20d5002e0058191014a01f423f80010042336c0a084bf0e2a30e472d88c5054200e20a0c0a5001601f400b80331bf606dc0da8e670ed6050425a815d18ca19fa0a0cb7924e900e615482a51c56003c72c40338c1a399a010c00b00720292005c00b014a008428288a28043008461c80170fc601ac03e40218066008202cc7150e16396c73682d71f5900ce35a807c804301f423f8cdb000235f43cd87c700b2002c0a08155003e006401080bb017a36746ea95130b0600cc01a828102e60724803417380fa11fc0008059028213b48b682a104764b348e54155802e00cc01a8de88067016413f400b9cce002c0198cda8073010c8958ca716f24102005c0391cd6005c0058081028201f461c8e5f1cc6100c23f800117d2027c2798191245a18ec71580491e2637ec0ca80a183aa375201cc0170016020461c8e63014a01f423f8001096639840198cdb02e6161401c4033801600cc0d981831bf500ce02180170016))) (q (q (ReplayFast.packedGroup 6 0x11c7f2446b86ca119e02188b288bb34ac6a481351a2d116e37b847688ab4e1c0804431916a4f6462d436f88c216bc1b78dbf29d235aa217cc0f18e6162c634442da49e29b20ddc877037616fc16c442b97de4554767442980464a2414c441785f63c6a207d06d07910e5e01a8396881725d47b68970880b044c2c0440386f21006352898087ff106430441a383461392161c5eb05850e3e348838e87c702c441943d78d5211721e9c6dd21690f16035913886771d5c19d43418e820d021c9d11f1e710d6e06a854b02ea3a7ca51895c86af1aa4372930f053e2c62185c37306ae1aa4013830b0d5228021abc3731e1e0dd41b98981061730dc53240d981b24a8a14bc61b1525061e35487cf28720efc376830b052e281c1f086732966006600c82f5077e238c0c3907f1afd0d167b693f885c30e2c47041978dfe52c201bc2190c2a0bf41448fbd125e4a1c40c8813006e201c455882712620aac35f86c32092028c0cb84f305c214d47d74337937a5042178d1831b7650fa160c2f1077e0f5c7df405980b2011215cc6a71d910a5e17a9360850f3074689422b8456270211dcaf51792121c5df422192ca273c06989e8840327543d68a5312ea042c51341f7809e2e720e4c04f06ea28e20a8c9cf13d605444e940b5816a274a0a8c2fb06ea042c18f88131036207c3cb83571c4205420dec3bf281906ee9cd938a837301e40d041b58c3606ae4c386b9132205142a682251dd61bc444093cd12f64ab44b7419389be064a0d4c3250646013c17d896e834b1b9414b41a3816213aa0cad1ef1e2e35ea0c9c99701b605143938ce88313446442986eb14de112c323858123b2044a0c2ca7b25ae26a20c1c5f91a5905e67b0896a82e714fc27e91b91351057654f84611585055632b864f0c4a08d20a3c9c91386133c4dd4145866e265a0a0cdff19c606646a84137939227044d089c3137623744d1410f9bca2a5c70b40f38792465a06ec7311679036e4c3950512bd036636e85ff24ed031e3b19428816f4acc1d940b58eaa28ea058c5e511dd02ae4009172810f179c9f4932680ff049c0228373190202ac35a80b1006a02dc50e80b51412013c09380ab0d1e27e40228373013e16dc17b8c3313fa50bc06c805f12fa021c06d94fb0eee1dd407481270d1e01141f6829b00fe037438580c681bb0bfc3a5861525fa1bc448a9399068a062203fc12700be027c027807f1739036e02f8373024e011417b8c33006a027c0278b9d204a0a6c03fc07f0122151403c853f19d5036601a80b506e6049c02280b705ee30cca17809f01d2013c4fc83c117e6432c50b81cf0536042c230836f1b4902de34f80aa816b02d4093804506e6028205ac127008a1bfc1f080c681631aa4055c127008a00d402789f906e6320417b8b9d186640bca1180a117e6285c0e7810b0b5a40bc14d8da681430bdca7d4059809e051a029c5d91471009e9f8804f140200d4013804506e632045ce82f71866289c8178a3f051228ec3aa89f9014203a49d0805314c6495402c948f17e60f8451b89db0b5a0f0414d8ced00bd014e9d786911fa6080c1e0805e804f00d41b9876b004e01640558053009e1b94a5882f70ffa1bc481793f117e6510451f80e9146e158c30d8225147102ae01380530dca4dba02cc04f1465009e02980ab0dd602840278373265a320402f896929620bdc227871f011601b49e293a10d021964633869702021edc02c84ff1ad62ff46bc8d571ae2009c66340ab94de014a050c04f06e60282052c04f12dd02863b5896e813f298c506408792b2285203fc04f14220dd4519407d9bb24b1a02fc05f06ea00d44d0405f809e268a02cc0d1019e27da029ca01008b00d44a4403fa3de060201cc9c108c226e2019c7370c9215fa017c023003a08ea014c6a912a900862f38184802b07540ee939f0bb500160028014802739ec77086691da5002e73e86651da900167548eb8800300cc6fd803909da00bc72f8013004212b473280051cc613c466d90ab080e011c0008015187211fc0058d4b005202ac02f879d1f26064493d8dd5016e03642b3851b08b500e600080151872008423f800b1a9600a4009802f1cbe12b473280ab00be1e94432800529be398a017c02108fe002c6a58015187200a4000802f0f3a018a017c00b1a96399c2b58001002a30e40028e630806004c010802908fe00fc73284b31cd610b471580331bf620f47c9842909da13cc66d9253032206940229030804300bc0108e5f002a00e461c402f8016352c00a8c39005206ac0028e6300a6008472f84030016352c00a8c3900521e7441e802e80a7014c0ca8e6480a7001473180211cbe100c00a8c39000202ac24c84ef11fe48b2010c013080e10040528545002601f466d950b0042002c27680531c7e005409b4021802a30e473580591cca00846ce807d19b6068c0058d4b016a005461c80011afa1e6c3e3810e80b3004c02c8d9d212205ca02cc001002a30e473584a50016352c01480ab00be1e6c3e39434802b029400984b5006637ec0058b79002a542c78580410f72101c0ac805308aa3f9c28883e30d364c3c62581d329ad014e91c8544802b00cc6fd801500fe002c6a58e671cbe15ac00984b5006637ec0028b79010e09bc715805319b600ec84e8fab20fe00d4694904305720efc1dc870303a6) (ReplayFast.packedGroup 6 0x1cfc9048141806a0f5209dc07100de00d47b6890b0276246495b882b105a201c42d87e5028223b449f819f07aa24ec0658fff036e1d0c2f18f1d11ed06de20d807500de01cc498894725ea112c4994141806a242c09d8919256e20ac4558141128e43146b6894c82830f0401a8741025904ee01a83b50ba6110449e813b184623b209dc90b00e201bc1ea951d12760354976893e825b0f5490440c1937e37b450a40ab9bb20d84080845d04d6104204fc2f7186600c203fc631049d00c603f89790061026677b81328063049c03f8f0f19560bdc01380310d6a026436f8027024e01fc7878cab00621ad4354837901320bdc04f86fd041206f467a80c10af624dc0a0821d08ca02aa060c1270aa64e7c15985750275027e75884bd097d02660808dd915f100c678786fd05ee320480293a11d621ee47d58031097e451c0808dd91aaa35440018d5f054a535203fc127004e3c3c03f8099013e03040e7813a81831a7c35a86a9240a03041f6812d036e0504104c7431e722ea20a0c6a90d6a0de406083ed0d3e0bdca5c90430dce1ba40a08c59004640ec6268bf308f105065b783931ae504b617b821d0202316414f902502063592060c69f0d520bdc4ed94f5078208746b28c58813f026403f869f0d520bdc09390cb244a0fec1e0809f043a35941b18278813f076c096409980fe1ad478782f7004e049c13791ef1a76026486583fb07820f2c14d809f291205042ca80c1285e05c44ea844312b9050e6ec8d5e8133009c03f826300021ad409391ef04de3c3c17b84bd00da007486a8099117e2a141c9870b19fa392c7538e9907863ada04cc07f04de1ad409391ef1a7601b400d829d003a12f478b8f0f0d52009c1bc826305ee139404c809f0182273c4f389ef0886108c6ac40c1804e39fc12280cf2845027e4e4899b0b26269a04cd1ef1a760bdc0c885450132030203fd3f100fe47ec9d0407f85ee049c03f802705ee3c3c04f80e900d2049c12a800107c2276c7fe83c1206e2fcc25a84bb080a18a434986651d4d027e0939145024e0bdc03fc03d04f5017e2f29236804f009c1ba807e804f21a4093802700be1a7c074405f90d2049c01386a9024e0114013820900fe027c0278a3b0c261a3c2db829100be0f04125814301a612ac51a90251465092e1b98659004e01141e082f7009e28ec309868f04961ba493e820f22a61e2c5134291824e01fc02282f706e6033c640824b809e28ec02280270d1e0dcc05a878b1866289a104c1270d6a009a03fc3731e1e01fa0ffc1791f86102a097c045072e07c4a338e168237420408d40c582361b8ca9a80c5025d046e0628007023617ac097d2430eb200d48b786a108a9046e0cd903f018a19cc3a940079446001c3ac855302365522090c42314d9001e5f98006822f23e490541038dd20bd499f4007800e519c0f88fa1072e011401a855329ca372408181171a661eec9db84e70242383c0a380cf03fd045e00d819b0092010c9db8cee82071d6401a874302061ce4a888fa1072e01140f8812f022d07fe20989fc825f066c81f808c822f16544da41038e86154c97394e51f421d6401a80c503364fc408185e92031040ea3381f1072e01140cd84e71c1e1ba461081471d6615f45fa82910b2a421c12540c588e22fcc51190550d6e082408b844503361ba40818fa1072e011422384350aa61d0c0f894671c260ca42bb8d3305621d648408c6102f60484166812f03fe0df46c180c500490ac6374819b26921d6489e829125cd08260cd88c6822f00d4878855302064f1c37b8bf31f4241e435b839705e611c408b8ca729a23bb410486b50561082678386b0822f41e408b82f30ee63ca4ac186b5099504861cb804503e20514a338e0e822f0bcc83c8773278e4154878819b263d040e03581030d6a3b7a081c10320f241542a98f7703361dcc87880e1193a1d0c2d18e33022d040e8408102822f0b343ac820882073ddc82a81170206154c64e819b0e861d6410486e90599045e21a90ef020610d42a98c9d1eee41540cd87730aee0b341838121053d040e21a8553193a1d0c26a81ff004a364c08b81032a85135626a811701c251b40ec85a1039a12c40b344d5886a38ca1feccf714d90ca63a1819b24890c1e878844700490a46319832900360a42125d1ef183d087e54c8403141a29344ff89b883e70bccac241038962532a079c0350bde03ca018c27b00620a0a060d48f19ee0c1ca3740999f4e47c48ff8a74807b4814018c03104be276c018825f18fd00c604c824f04c60efc1da8ef7078200f412d825f006a09547b6801b03e601b47d587750182000c12281f71a8a35546a88d610062363440787ef043e18ec38f84bb1ab103063bb8dd909aa160205fc443139d0266125803d0eee02fc1df83b51dee096c12f803504aa026205fc58100824fd204cc3bf07823eac7b68dd9048a07dca6a8d5e807b096c12f8035007a02fc06091671f120ff41e0862f080a087485687b9049e026449a40c1807a00d408180c103d603f2081c26304b6040c3bb862f0af213563dc9036832b4fc4127410384b6097c79740bf807a096c12f80350e76081405f810301fa47cc0ca8ce11e2d065601e80bf020603f42f583fb03ae1a340ca44bf8b0200f4202445b8a8e433222ac45521e23c249c3445588b61152023c45308b2)) (q (ReplayFast.packedGroup 6 0x5e43048dd90202351c0d48819115642dc038899281b702940398997006a05e44c6820f033a18246ec80db0352206440d88ab10de42dc36189930c221c8409d856e833b083c0ce819f806a05e420582fd00e6265c4b2897b27e203a430d86c3115222bc40b8809105e06a418e82ab209237641b982e307963ff4331419d806a05e420582fd041e01cc4cb897b132642dc45488af102e20bc17b81a9063a41246ec8373032f0f2c73c40a592ca01cc4cb80a5041e06743938196833b01cc01a86091f6201f20cbc073132e0ab440188a50d86186c0a040a5806a05e44b28073132e25ec05286090e4e065c8648a6f1325065e0398997014a26344bd8035130e065c0ce819f09d2179c33189930db20e9a0cfc01d011d067603980df132e1824393803519a2510436c419780e6265c05286090e4e00d40cb8cd519d21b64a26829c832f01cc4cb80a50c121c9c06f8e37006a1b640cb900326f5065e1eb897a814b01cc4cb803500fa02943938361006a04046ec897b032e1434285819d150e1b620cec97b162a4742052c03500fa37644b28179014a065c284819d201206a20cec03524ba1b620cbc035020237646a386d9192a3ce46b840a5806a0d82039c97b00e61cc468f407380e6261c05289930dba25ec0cb84030dfa03a448184cd1891065e4bd80730fd902960cb897a80e725ec01a80a500e6438c36c407380e602960cf80a51326188c3548b92814b25ec0cf87430bd206f401a8179033a102c37e80e912d2100c30993af111a225c40e8fbd17e60f8c052898f196e26420cfc03502f2067420582fd12f625a420186dd131a3ce40cf8ec1035a3c9c4af83c11c3a17b43bc8b7121a22eea0d6c41b029a51420cfd0e312f5067620c897a82834fc4074413b98f63ce2096c9650e4e4f046e841139422268403c89ce817b08bc113826d017a0e4437280f328d2364a05ec26d017903f65048a11134228644fe92db139d02f613583350dee3cb48348049017a040488c821d1dde3d0499281130eee03f431087310ee6472c2ce826503a6492c129837126b60e5a07ecd1d10461884398826b0ca63a1c20089fb1a3226e461081e31c4d03165488a99044a2a7a05ec335020215dc324821d04da012407e80bd0e8641a479686f70196503c062864d088a112c11789fb04d63bbc3a1837320de099412987570eb6465c81781e9072e474438c83f307d6245c3bd8bed01b608ac074821f08c210bc90f836e818b192440640758b920022039c20f1a6d01c608381a280df04ec0d688d5006a009c03a88f111f601cc037819d019e4c74490812d00e21f8440b905f13662432038c13b035a235401a88fb00de06740678071033d021e2f98eeb0a9a1d2423085ab262901d6043813b11ca050409d891f027604b403a80c500e201bc48e85f30a9a47540f1921911a901d601a813b11f606740a0813b1236247c038807500de21fa0d6d219025905060a0812d006a0d120a0c141025a04ec038806f062a06740d681a1122223541dc8209123624fc06a87e110d644848b7891c835b050409d8911062a0f54096873f02760ee4863890d2666172c474419d810e04ec4724141810e04ec038806f11ca00d447d92b7105a1f9449f8a29123504b609d8926810f04ec0438926812b439489e40878276025439f8087123e00d41ea9066810f021c47880950c1200d4038807500de01cc47d83d505ca246c125884d11aa2204441886b100e24c449083950d5a247468e85a522950256043807100e602540968141256226ac0ce8d151bbe07446e286ff047e18146ee419d8d9e0a6a0a0c12d012a021c3a7873f00e201cc0a081df1022067401a85f9034f4eec18984ea833b013c1c28dd682830a6c3679518825b076495f4095806a1cfc04a812d010e00d4038807500e6376c14d814107aa1b5a0a0c07500e201cc6ed80870dfe0a6a096c1af0362067204accb9012a0764958409583ae32e2043c0870282025495f8cb8812b05040438095257e345204ac141025a025496789aa828304b404a808700e201bc03981d903be32e465792cf0fa904b62379219012a021c096808700de0504001809500ea01cc6748cb907520a4c65c83c70e7e01c403a806f00e600d495887d50be21bc41ea8779034e33340d688d911ae3bd446d41ad80ea01bc6864141810e050465c81ad16b106761ea877882830254043812d89ce0a4c0be8d14812b0f1c0db4087878e1cfc01a812d010e00d40a08089078e1cfc038807500e602542f59535281a0aec2738dda812b246c48f807100ea213447d8887105e4adc488408782820e6404482a1012a01c403a8073010e44f42738ddb056a37841f383d11bcd05060d883c70e7e05043bc413b80e201d4037813b1eda250412288df033a24ec42688870fce078448c803507b6242c49f938511d9078603a807102763db44a0819d12762134443882f256e00d4485419d82763db412288df128201c403a806f1a1e242c1ea8f4311da07840ce8d4d0fbe15347b28827127a171495b87590be24cec48c41e182763db44a0807503c209e47758bf3127909e67b6824511be343c4858887105e4adc8a68918848b04ec7b68941006a242c12582451275092e06985b3219d091601a802702763db44a083d5121601bc7a188ed034227fc4878901123108261ea951c836f) (q (ReplayFast.packedGroup 6 0x8d427f81fd1d7908269778f0125f107fe01a8a15045e4fc407481ff137e003c20f8abb0c12186c5288ec705fa29dca5882f70de224541e5915083ff29dc9f880e9006a285411789e9041e4814a588029146a1bc437f8a511d8e0bec55d861b0d7e459445488af02ea205c404931318f21f0415641eb8d521b94117819125fe00d41db807d27e229dc1e29205271d01be3a0855a806f01bc01b41e980de252a0f0c06f1a4d0726037908e837b01bc7ca41b780de1e320c4c189175106d655789e70512293a0d7cc051ff106b61c880068353180c9d6419d941a0c2c1bc40858e92021207dc5ab0ec1037e9d780df08462a9206fd13f275e2b1a055c02706410066055801906f21ad400c8379139a303430c8a82815700641bc86b500320de405589cd158a03ec0ce86f101bd06760ce878907c22a0a0cec77503be074c1fc8a8281bf1dcc56586e7154e00d450c86e913da08640ce8abd09ce18543b681a9156a06b4320841b0af21ccc39d855727e24cd48e580fb098201aca4784bf0e0e001c9a980df0d7607241358e84835b2234452918315063e3452a41a9a7ba304a0cecbf3150502ae00c8379139a2b140558cc5157a00641bc89cd158a02ac9f8803514322a0c9028f430cfa28e44e187d3000d03ee17b8a8281572b2c30a8a83156a4fc4074803514322fcc55e85a501f628e4027875b015503ee17d8a93084e25a455340ab806a1a0c07d94e10355006600c8a5f139a2a0a00cc19d015608dc00c40ab87c24f2c05540fb94322af452a8ab5240e001a055cbf312d20f8404881a91a5a2cf40ee80ab05de0ccc4f689c3154e001c9a9807903c6333a055c1a9006a03ec9f880ab0c223dbc0d5ca1901d2270c55e8a55156a3bcc3a480d522ae219c19840ab87c22cf401a896912da083c49682f70c6e02ac1fd41a9806a1cc43ad874f12da526c50c89c314722af41078ab505f619ea07dc6e50e8210648e883ff01f617bc3418731293506767b68a9881bb06741f087770bde0fe406e949a80331b9435385c70f9e50e41f08019140d067e37f80d8833b0ae407d419787ca1d6c53882e08327064c15382a91711064e5b182a516c90626aa08b1c82f31dc41fc9022828719fc0a14145987a31ac3348c7682770354a539121144e1734438412d81aa529419240db9512109453b40a58d3e1acc039c2f7151901c65918ad502722c42003c0a5132601640398997006a05e400386d900e2440499280cb08364f6c0d4407180e6265c05289930c2a01c401a8179035604b2003c073132e02944c9861500e201644bd803502f2234c00381ab131d02960388073132e01644bd803502f21e3c05288d327e2001c07481b5131d029601a897b00b201c4052809100e6036ca58802925de1b2c0c940db8dca27d2052c073132e257c9f880e90c3601c44b2898700b225ec20d843d088a1144201853f197e215c452930100e6265c4bd828515361c9a038c97b00b217a43a1923712ca01cc4cb803502f2409498d83c10816257c03889930db23f4c8c3868f27e203a499780a480e317a40c4405980e625ec01a817900e23764080805901b62594373813b10e220740d4820f0db2325479c82f726f61aa41eb80291aae4b44ab08cd6827700d40388dd9131a4484096c98f17e625ea06dc03500e237644c6897b02f232048de837308162fcca53898e80b3016409d877312f604b44b283bf006a01c40808dd900e60bd469d91bd213a3acc7c886b50701016609d876f025a25940398997130e01640a2803502f201c44af8dd9131a25ec10793070352264c40d8239045221bc2b09121131e036c2208438827725ec0968965077e01cc4cb8987006a05e4038895f131a04ec10793070ce6264a09dc12d12ca25ec09d819d032e01dc69d419d92f60efc03989970a7a1f3c482919703861a3c37893551325065e4bd812d12ca0efc0398997130e263427e88590ce622443e68992827704b44b28987131a25ec21385c7132504b601a807105420d82038c059131a01cc4cb897b006a05e41e0807112ca182420582fd0276261c0a285e70cc6264c36c84271a1604b48eb8171231504ee4bd807100e6265c304840b006a05e44b283c10bda465c4c9820327e225a407480a58d22100a038c05900e601c4a298457028901c64c98071112a21bc4bd8059131a01cc01a80a5130e051460985f7131d029617a86e90bda02240f5838680e325ec17a8059099a263403989970f9a261c2f680891fd20bac84d4059931a01cc4cb897b00e20294142805902764d8c4c990f9216e261c45488910f990166052828500e22634039899712f600d40bc895f1bb2065c4c993f100b203a430d86c31152205ca7381ff058225ba0cbc0a5050a2634039899712f642dc454886b22422fcc4c7413b92f601cc4cb845728a626444c3937f1302281c00f83d9053d02964bd80710f3201c405280db991225ea052c071132601cc4cb897b006a05e46c3896f05f62f6c1cf4071931a01cc4cb803502f2259405280710e4e0a9c3048dd90352206c4379121276e263a038c0a512ca00d406d80710db20aa4039897b239a52c417b89d726f61b344b98e8280e300d40bc896500e6265c4bd807108160bf409d8993216e22a44578817101220bc0d4831d055641246ec837305c6065a09dc19f00e3036c0398997006a) (ReplayFast.packedGroup 6 0x219c8d9856f000e032c06a806b138217b40b28a7c81d71d3c3ab80e903fa0704115807d0eb61ca439a80eb146a28e411482fd144e08bc89088671eca3f2c0b88d01145d08be17e8a2723c60e6a114c74f0eae03a40fe81c1045603ac3ad8a35147628fc1738a31147217cc3ac8ef300fa069c3a388bd118221d4437858d2402117c11480068457184c30d8ace81d701f417d81c10e9e1d64779875701d24f8c43780eb0ece2ad453d8ac481d701f43a787591de64f8c43c82fb0382069c3a380190be60b642c6800708be03aa114c1a712d2150c98c841b0ada4fb2075c0eb06f107063a781fd0eb23bcc03e875701d2069c3ad87470e6218d4375936b044e2a545018a9f0032070430d85f305f64f8c16c919d10de21e4003841b2242163c32a864f01960424137826d02d5089e3a787591de601f43ab80e9034e1d6c39886a9239a4bbc23d81ff08364a142b6886710de21cc1138a3714362b0a113c4611ef63b6473a85f30cb64f8c51c41fd8e6207f4104cc7d001d07f60fe86e10e9e1d64779807d0eae03a40d3875b0e8e1cc462e86ff1aba0de43698eed099a2324104821f946e2afc17d89b0841311840438edb1cea2b1451c8667084a4d3a0fec07d0e9e1d5c074875b0eb22acc51a8ab5156e0bec62e86130ece0de20e0ca3b26d628c209bc7310e6621243bd90de80fb1d3c01a8a150eb2285c3ad89f90eae03a40d387470e6204dc03e8a1d001e1aa49778a090836186c4c4812905fe0bdc4c589fc80fb00d43a781370eb21d5c0d3875b0e8e01f40e089fd0832282a0e0c0350e8e1d3c3ac87570eb6069c09b807d01d2184c50a8a170a9227e417f88b1233a22040e0957880fb03a43098a15142e15244fc8a0905ce283403e89fd05fe46740fe957880fb285c50a80e914120b9c506860900fa07f64b48a0a80fb285c50a80e914120b9c5068091022601f433e8a0a826f1d3c01a8a150eb2285c3ad89f90eae03a40d387470e621cd463e86e905e6287430981fd14120b9c506956f0d6a2844abc871913121bc43be82ff044a27f450c83b9026d07f63a7875701d200d43988c7d143a184c1798759142e15243ad89f90e8e1bfc491902f13fa1ad417f93d306f1070637387590e9e00d450b87310dfe21243698fcd1431014e0298a3e835f1bfc0078a05033f1aa40cf41a78e9e1d643ad92ab0cfe1d5c33e93ed0b4a29f20d2c377049d004e30c86b50025063652b821913f9004e37f86dd0a8a4bf2005c00b0025062e01a85e109d1011e868804682ab00d40d3414f887e147a0a6c391186d05160138006826f062c1d6411f98620512087c7490b21002e00586610cbe39ca083c35701ef31f439c873125ca0ee472240f38b563dea02cc75b00b10396515933e81bb16c455a40c3806603a451780e501ba03cc09489e10186003c54740c3801e1b9420d8657041e277440992ef0c4a184439b80e5142615a42a58a83015e17d40aa86f1018625440c68a4a81e71b9407280dd08364bbc3088657041e00d450589dd1026287c50940e5802e29da06ec00f02520bec06e8a8f0c362a4c53e40e393d60a5c4f940dd801e04a417d8a67136a17dc54782fb0e96186c1d0919c818b07641d940bd8c363142019c9b3006501661f48e4711c100ce354875b0dca0fa447081dd0066518412c949124d500ce1f488e103ba1aa402c92050dca003c3ad829b1f4200cc00b92ab0e3e4d8421d844f26da43d432b90031c76278202cc75b001e1702019c0330dca0ce43fe4033832e481400b8fa1006619fc353800f23b61b943ad80590db61ff408f83e911c243d41b585f903a6195c5f5825904be03cc1ee915b035e38ec61a8c0703220b549c840338d4e1b941c186db01c5005e00b80dd1395005e37280dd018a03948c788f5001e1a9ca3484e50e3232b495d949b0d9a053401981a5066607c402286f10dca1a64353946908fa526c308918f088a00d4a3187fd020e33e49f980bd239609541268017026e03a4a33869d021d039606286e50d5223d49b040c58d5203743729469018a1a64222918f08fa131406cc70f2179031606c80c50dca23d406e85450e2e1c040a6803314ca0394a348d930c4e053a072d4890899036637280dd28d2036407b80e5119e053e62f88370c9d03660a786e511ea07f406c81c083fb0af48ad865681b30314224899e818b00d4007803311ea1b94a3480dd09ca03142f185552a3a177c7ff80d907920e9422893390681031637288f50a8a1c5c380814d001e00cc06280e8829f037468c414d81ba443a083cbe7119d037635487570e9e003c019875b01d21cc4a4d86e5172651a4327865108ee03749959285020e0cb457e41078eae1d3c0748759018b1bc40628a7d065a021c54140c594062a7c30d80c481bb1cc437294690ca2193c5c9800f006600d4a8e823501b316d420740338066111422584da80674c941f086e51e86003c545803304621cf40a74033820e2cf400786e513ea52c406c8f4307ae1c3c385854501ba0fec32b864f1ebe02f401941078e624bba06cce490e6a1a0a007c00f292e041c0a6844b12c2525c21b81d703be4a42007c62325de1bfc01a9497020e107c31180d9009634dc007864b046a3b9408092af205e524c10480bb29da099c0b681d1086d0366a4b81070dfe525c31186a91a6e4bbc97c820901b2))))) (q (q (q (ReplayFast.packedGroup 6 0x29c138809502162b6c07781d5023103be05382710216015456d802b012a3b74077811995ae04d4578410b8056015404a810b023203bc593813916b504663b787711626071409581d5164d042e0158055012a1dbc3b88131027a042c0e281d51621042e0158055012a052c0988b3701df1dbc3b887430e8a3212053c02b0e7e1d140a295510e7e1d0c33f8ba880ab1ca468c402b81de01ac093847f2aa21dbc39f872d026e0964132805503a2076c0ef81d70bb600ac00c85f314f900ae0ef876f0e5a075c2ed847f16ba2ce45798bd917062dcc5a580a71fae00ac05c879b0f463cc40e487c711420d341a995130a9e006434a873f0c7241dc26684d3213e2a3a02ac12702325544394873f0e8634643c381dd03b217e477980190276015456e8b29169a1a2c5b0405580aa2b5c56c8bcb15bd0156aa8802b00c61e6c7ce805516762cac16e81f5210609040b28b350cb218ec8168b3280ab00ac031879b1f3a1d1439f8055169e2e1459f80a71e6202e41a8834b02ca042c0f08215141505963a0873f151104ee5738bb316aa2cc45a18b7b16d2029c7eb80b900561e8c0e48f3111420d341a9869502171cfc31c907709a6042c1e98a8e826f1ca468c806b0e524a54a0c878682331ca48b8410b8e521c3c3c240ef8722035e394877128ed03363a28027012b1cfc003407d8e7e2782029ca5d06f2014c07b8a650052014e02989e506f2061c53240538542014c019837880a700d4506819d149a0a840298a9914620de453293f1035e005c0748a9f001e2a5430d874b06b6152c80989b914de3082029c5d506f2014c2f3866314c9014e029837900fa00a4532407d80fa26e41bc830b00a6299400b8a95148204ec501407d86f200cc029c05300fa041c1bc407d833e0de2029c0f706f1008600788e6802b008404a400f801e005409b807d0e9e1d5c07487310e52014c0668abb0dce02c455b8a5101ae27a453b846312d226fc54a80eb8d22088a06bc72900be4fb2029c00f002a014c2f281370e9e1d5c074822b01de0caa029c07d00a6003c3998015026e069c3a7875901ae2b0c2a493e310de15bc611880a81af014c00a800f00fa1d3c3ab80e9034e00d43ac87470e621ca407580d714fa1b242a492b527c5035e17d805f12d2035c2a4898927c6106c43792ef0ade0de406a82e71389035e4f589c11406035406b8f2723ae083c8e68abe81af106c21280d681d71ccc6114053801e1ccc00a85bb00fa1d3c3ab80e90eb61d643a38a35146e014c2a4861b0162289c8ab88672242308c1cd401580fa1d3c0d3875b002a28d43a7875b146603ac51d8759146e1d5c074873125de31f4104841b147e3cf430d8867021e289c0148a2e81d71d643a7875b146e1d5c07486350c26109c60982b7030a21b4433868f1462224c0878641144e083c05a91bd051e0bcc127888a802b046400a874f14ed00563a7807d001e046455080eb034e1d6c3ab87590e621ca40b289bf0bce42fc6b694e10782198c858801514a22aec7638007156e27a4685810b043205c46d3892b1b31059655080e90fa6001c33e8a95071e2adc0f591cc823303ac03e82fb0e9e1d5c07481a70eb61cc49ef800702324bbc37282090d52473420d820f078a3cf4438881d063a0dcc9d081fd0c362a3a08cc74f01d601f49ef800705f61d5c074875b02ca184c0ff867d06f2039c08c41ff8e9e1d5c07486131a6207f62a4807d05f6069c3a3919c82cb1d3c075807d27be001c17d875701d2069c3ad87590e62059437f86dd0da623240fe845306f2039c35141fd8eb61d5c3a781fc82cb03a4115821f152503ae03e800f0e9e069c3ac8731156605943ac874f154603ac56182fb0e9e1d5c074875b0eb21cc43948733006a07fc4e085e7217e294c1148abf044e13342ef81711a1627ac3748573241108a62f387590e9e198c53e422785f603a44818a03044e19f453e4227800e05149d141ff9e4e299c643820f004e29f443691cd000e26144498abf1352280a075c7590e9e2a8c3ab80e90e62082437f86dd157e1b4c266890314061ad430c8a7c801f01f43a7875701d2069c3ad87590e8e1cc477980eb001e2acc51b82fb02ca4674309861b157e082456141659546106c21380d7a5de2afa007c0eb0e9e1d6477981a70eb61cc40078a35147228cc2f980d70ada219c7b28eeb2302133484f8a3e81af106c21392ef1475003e075874f0eae03a400780d7003205761c78aa681af1d3c3ab80e9001e184c31a807d05f603ac3ac8ef30e8e17cc3b382d920ee0de400384cd0eb61d5c3a7909f0cfa0cb2007c74f0e62003c55b80cd83fe4732007c0eb0e9e1d5c0748731019a2b1400c8aa708fe14fc23084a90d1e549c0078226819b01f417d80eb0e9e1d64779875701d2069c3ad87470e6217cc7ab800702ba25140b282290c3e187437f8d5d0dba1b4c77684cd1192021c7b3837901ae033403586b5036e2fec08f42298be63d5c00382fb233a087e07381fd8cfa2a220b2c32f045641da0aec74f00fa17cc7ab800705f603ac3ac8ef30eae03a40d3874702ca07f410f861b155e2a7c0ae837a843f17cc3b38c2120ed07f6372874f0e621d5c074874721fa106c8ce861b0383053454741658e620822075c74f0eb201f43ab80e9034e1d6c3a381fd038208ac0758ef3156628dc10f8a131406) (ReplayFast.packedGroup 6 0x150c3b7872d0bb63cac01687290b3a00743b684b30e3242943cd87c702d62cdc5e98b5b179a2d240988533119a07a41a18bf1170105ae3a185430e821cfc1818165031e109c1c88a7680ab01545d5816b16a618045d4416b839e05aa056c5b70159015606b805482df1cfc3a192ab0b06550202ac04f019a007402a86b513060a048e7928480ab1d0c0b580550e8205bc22981a68367169caa041a78e7e1d0c4bf8bba82df1d0c39f874502ae25fc0cf816b00aa009c0e7816f01762eec5ad851324c22c2c0c88fba82df05ac06681cf02dd015600e81a700aa036c92a8052834f00740e78f8882d71ca4396859d02d5036e3a0873f0e86036a0cec2a9059105ae0ce8bd3033a2eac0668b39003a2e840cf815702da05ac0d38bc72a1607145de41a7819a02a42488b87034e014a0cec19f02ae1d0439f87430e8a06745978027019a06cc0b6816b03922cd42488b870a6e28b40298a7d1666150c0f792148393542c59981c5893a014c2a180d700a906ce59b819d833e055c00e876d033a161c2c58ba9009e2e7c5e287f917022fc47f78718834f11fc39f87430e8a29f408881ef130a02cc6f4419f8e521cb4579957515ae2bc42ce85872a822b540b2819d02be180456d419d8e7e035c53e41938d6a1c620c2c01d15c61dc439f87430eda1d140b285832a822b5405d93a5226e2b4c1678add055253520b2c73f0e8619fa0abc15715e2055c5e7801d2b0a061400e95850eda1c6c0c981570e521cb424c81651775064e0ab8af1003a56143b6871b2b0219c4936805282af055c577801d0eda1c6cac287290e7e1d0c396958100a64aacab58165824616620abc19302c9054e00e815702a63e220c9c01d2b0a128c0c2c6b500a505965788aef0bfa2bca0a5c7410e7e1d0caae8ab6827f0074638808a827b1d0439f8745014e2a2209dcadd0c762ba209bc01d03262c0c57f82a3160104660af828a82172c5ca04800280971dbc3b8876d00a6042c94780950b06012caa084f8814f086450540a58cca03a204ac7410e8612b47f3407381522f8c1ae40558e821cfc3a18d31151100ae23080e8803b007417982f700f9007601580532aa21d0439587290e861d14150801d005e099c868826904a24cdc23c80a6803b0a84015955100aa01cc04a80a508ea4034a85847b003a196408c8ad315ba2ba4576808f09da04dc12e867115be2bdc21491f715c2085c3f941378056014c57a849b15e104660159551014a542c029871501df03bc085c4a7093a2efa077cbbb093e2f52052c0950056014c38a80a52006029e11d80a724d22baa053c48509262ba2052cb0f160e124c569409584ea096c04a87290e561a2439f810b0056014c5878bc92006046204ac25b04ea00acaa8872b0e5211ec387868480e70154150802b2aa21dbc3b68095014a03bc13a825b291e029c5bf8bd10e561ca439f8bc30d12199403940ef814a015404a82a10056014c0778aef178612445e740a580aa0254150802b00a60294077813f0542015404a80a501de04dc139802b00a611b4941937d0366506476241378056014caa8873f0e8603342d48ba904e622d2077c02b2aa21dbc3b6900d24261474047801d08f200ac029869f18b5029601595510ede1db4a4780a5014f4034909851c814b096c13a802b00a61d0439587290e7e1a240528bc905ee2a343488a88814b09d40158053091612245ea40958056014caa8876f0e821d0c3b68b09012a2c14229820d0a462c1c204848d08b2010456940958056014c24b8499161e09d456940558e821d0c015876f2aa21db403b82a100aa0294053809501de08342298053026e126c24b8bce826f2ee42508bba81df1a3c029876f0e821d0c3b68bc3092e12945da80ef15d50256347802b00a604dc04a8bb509362f12053c0a5014e04dc38a8bc8826f00acaa88475201a11ec0118d1b0531029e05280770056014caa8876f0e821d0c3b680a717a22f241068453177e12545ea40a7814a00ac0298275014e04dc5778ae9092a2bc209bc02b00a65544395876d24a2403433886d30532008c23a40a780ee00ac02995510ede1d043a1876d08a608345758bc309462f12052c02b00a602942498487091a12445e78715012a2efa052c0770056014c05380a50e2a025408ccbbf09062f52052c02b00a61dbc3a087430eda0464139827515ca2bbc2408ae908a6148c204924715aa020c23080a48233014c3b787410e861db45e88af5090203bc5df40a780ee00ac029876f0e821d0c3b6868f090a122c0538bb915de03be229836d12a6010441840a78056014c24784850d1e2eec04ac02b0e821cac3a1876d08a6254c27f82990e1e1b4a02ac0770056014caa8876f0e821cac394873f0e861db402a845306da083404a80a70d1e124c4a980ef04b6010434494330a46042e074870f16f903be57082a715b9029e3b7802b2aa21db403b87410e860154229820d012a03bc39f83730056014caa880d714fa11840a0405580ee00ac02995510ede1db402a810b041a025424280a6821700ac3a0873f0e86039a077c0ef054e2e5c1398b8a81df2dd41398b66814f01540158053090e029c1538b9704ea2b82053d57716e902565b682a7172101565b582a7171d00ae35a873f0e861d140158055014e09c404a80ef020237645898ad502962c8a077c02b00aa)) (q (ReplayFast.packedGroup 6 0x2eec2298459242602242898bc51d4a07cc591869f0056020a032c01d00220334006804b00ce014c3a0872b0e521dc439f87430eda2c2c03282cf04de09545ea80d701b62a245dd86911fce1a240744065803a2e7c0258011001a1cfc3a2805516e20aa44e7807d06363e2478b8b2280ab012c02987410e861d1401784591776035c06d404b8022010c0664011802200340358ba90096003400e87290e7e1d0c3a2872d0cfe160c0c494cd0176167c25a958480970034394873f0e861d1439684b71752010c33f85830b3e062405d94cc808701ac006401180862eb43858ba700962e940088ba880972e9c02a80528087014c025805300c6010c5d14063801a1d043a1955480ab12245d4404b974a123c5d4404389362ea2008c00d024612dc5d1849500a50036032952500c60034008872b0e52010c30b847f00aa17c400e876f0ee21cfc3a1872d0096150c03288110f0a01c407482df0de2177c0e9801907f210b4547407180ca0154006804b0a861ca440885f909cd019602a800d003a1db43c0819280c7076402a4061803a02e2021c01d00862b8c02a93f100c2013c91883e915ca092412981d303b22b9c56e8adb15b247f43ff8ae080c300740218ae3001a012c2a1872b0ee21cfc3b6824f1dda006c01181fb1e06357457084e5058e2b745748aed011e0a8c56984f313cd010e3a1800d0096150c00e87410e561dc439f876d0e8a010c03093f1049e3bb4074801b03f63574163808f026e274c4f489e713de273c18282fb084e038a030c0110e521cb49fd40439f420154006801d0eda1ad438c87810e521cbc39f81dd03a60dac1c18165000e2cdc0988b5a8023003435a801d00222b8c02a87290e5e1cfc3a1876d0e32010c3c08af115ae2b9c0308adf06e20d3c3db81270d5e203c74b81d315b501860088af500aa00743b687190f02010c03087410e521cbc3b8873f03a604cc1fc8ef121ea04ec5444061801a007425684af2b09004602a800d08fe00743b68043009612b4259871900e21e040088baf17362ccc054813900ca1e8c3c981d31d2e2d5a008c0430096003425684b300e200740308b2d027201543b687190f022e64016847f00c61e6c3e38f9d012a2ddc849801102190256006804b096600740218b2d0eda1c6402a81d303b204cc5a88b411de20d0c4664061805a0154006804b003a1db425987190f0211fc05480610f461e4c3cd87c70152010c025800d095a12cc0388095012e0b5404c81391661025e04b82e8813300743b6800d009612cc38c804300aa0b541688b31171a3bc40ec8343201e2d0a04bc01d0eda003425987190542015439787711c8a026204ac79300aa02545bd8e9703a62d3a04ac7930152025a038c01d00aa2eec5cf8bd5214a1e8c0ef879317623a5c077404b801a0074ac0404383ba0152006c00d00a601c42488055003a1ca439f87430eda1cb495581050b3e010cac2871b024655aa021c729001a1d0c39f92ab0e5a01540298071092204142cf84a70096255c006805300e2129c39487430e7e4aac3968055092204142cf804b02de127400e8043163e2c6c2898f091c7e531c32c810b0239010e006805300e2129c39487430e7e4aac3968055092204142cf804b1e7212743a2804306e625fc0b681ef1d4a4352021c70b0e521d0c39f92ab0e5a167c2c1816f0e82175c3a2936500a616dc79c801d249a506c0218319012a2ccc5e08ba305ae057c0568b570a0a02240598bb6820b05bc3a1873f1e724aac2cb8105164101c6006873f0e8601c456b818502de2b54082c15312fd01c6006873f0e864aac2c1800d2a822b540388ae50e7e1d0c79c815f0c1a2b6a059c1050a6a02cc0de40ad803a1dc43b69478808700743b8876d00861b02038c109001a03341b9816d0e7e1d0caa692aa801b2bc402a801d0e821d0c056800d173e2eec2299213080e42442768b0b248e434459b8b23033a2dc2006c01d173e02b4029849f17aa044402a80ad00a612645e7849f17aa367c2cb8b370b061c2c5eb82d7015200b43a18745179a003423b879f024e04ac9708070801b14d402a86590cee2e0400681df176103be0e98b5a815b2f14029848d09262f3c5ea870b00aa1ca485d40558e521cfc3a1872d02ae067c02a8053015a16649558bc509260fbc37c40ad82ae067c02a8053015a03bc38592d8815b02b402a8157003a1d043b88743080e542c92390d1008e0474aab86072a9a2d6a08ecb7102de2c52056cbd3003a2e8402a8053033e055c3a08743093a12442538bbd178e2f6422985131c7e13b458680ad16e5044634f911080ab1ca402a878681731db40c940558e5202e40ab805508360fbc263405582ae015408886b517b207443008b5e82232eec25c8bd480ab02e423f819f03b607440eb8055166e2f4c5ad8bc5026204447ec405581721a3c26381570a861dbc39687410e863fdc394859908fe01541b9819f0a7a1dc439f874502ca0474349818f02ce032c9308191038e01dc27e8859102e3f0c0b58b390c022c9a0b5c01d25aa05dc5a08b4b168e362c088c62b0f3502e623f8055033e055c00e84ad2aea45040b58b33177a2e6c5dd8587015204440eb80b9168905ae394872d0b3a12cc2a187410e7e1d0c0b58bd517b22cec181818f0b0e109c559416b803a07440eb816b17422e7c3008b5082d7) (q (ReplayFast.packedGroup 6 0x514069810501d6295c6f19207002217dc55f4105956e049c01a8a1d13de034c55589c502024cc207ccf850f0e1e1407485f10de2493a078d31b001e1a0a077c5730dd2025a075c9ef15120a841ff40e388da130c02940e1884a169c4c440df9ec229f2001c0030315037600181a481b7000c2f040d780060cfa02fc00300bd03560018f4a819b000c2b840c980064cd205dc00309b102e600192c48167000c18640ad8006118a055c003067502a600180c8814f000c80c409980060e2204bc0032411025600190b08113000c6524083800605ea040c003222501f6001950c80f7000c7d1407180064c9a036c00323c9018e0018f80804f004401a80270182378c7b889a0808301047c187331ebd012e3a68358808300d490e8c1708d617a421f858118ba000c21f82c30bd215e403d80030e66008c0319117008210fc2f49341009605540a7404b8eea1ccc68c804a80cb000c3bc40638006478c01fc801007e17a421f80630af2001c39b836501e2038437f8c9a80c710fc2f48581024e487401a846680c3287451d8abf0fa6271202ac035004d012e00185e90ef2145c22495208087285c4e089ff14a5010691891a4807f068c7fd4037806e254201dc6ff0f0500760018a0f0fd500660018d2080233d8401f8019002201041e3820f00762b1417986e9059e01dc00e8aa7084611fc99e869f02e603a201fca8300762b1400c8041006a28640088a23156a0374055803e80832a0c00180431472010401a8a1900762b144f68219003a240452a8fbd1032344465180191126037a021c019008200d450c803b158a27b410c89dd1032216c44982fb003a2a9c211853f13524a1c27b80e921fe2b2a020c03500222a0c013803fa9c2001a01dc03b030e2a0a01dc011007606bc304403b8282295400e8aa700222a0c00c878f006a00cc0d780dd156a286451c8acb08420bf43a5861b13122fcc55e40298006478a00ec003002217b480c83c1150500467b08a83240a00740088f6d0052270c51c8ac5156a0bec06a803b13da006406e842514ce321c793837310e2083c91287e708e634ea01dc0d504320c8c40c881b112621bc00c80dd084a30545334029803a00447b68ac500523db41df801917e64fc48128abd02ba03a2014cf6d147200a44e1402ba75e014a014c9ed043200640148acb0c2a00ac55384230a7e19048dc8cbe8057006498d93f114aa03ac074402980320bdc4f6821905f61bfc36e84190dfa1b5c193902f14aa03a42668f010d1e184c3a589030f163ecc55380cb21cd00760c380171eda061c01a81af27e22b2c01480e90c362fcc0d54011806a3db450c400d89624f62001c01100560034001801d0eda09dc38c402b80561cfc3a180d712fd00ae001801d0eda1c64006802b04ee1d0c040826f0e7e1d145d48b711646033418d81591f12282a015c01100a6000c5eb801d173e0b5c59b800d0eda1c6438d826f16e209dc1318ba91702033495280670fea203c7d68b0b00562eec06d8247027d00460308003801a00441358003007e0194008800d0d1e00ec021825f0081010e001803f807e003403595410b06059201dc03f001a12d4347801d2b09000e01f8011001a00743b680030076097c02084b50e3d01065c08bd50e561ca439f8bc50d12029201dc01104ee0032001c011001a09dc39f8743008200ec001867f001a1dbc3b887450e860404aa6818080071db400e877100760b3c020873f0e86000ca6a403b8e7e010400387410e86010c025806300762c5431d82ec8077003401d803f00221ca439f87430e8a4b8408c94cd0102007c02a8cdf0cfd018e006803f00221dbc3b887430eda1d1427c811901022d7c09a8b3a8097003401f80110e861d1458f811901022d5c09a8b328087003400e876d0f721c7a020c043007f0044006876f0ee21db4029803f02c209dc0208b2309f2123c24d8b2100c62c7a020c011001a012c3b6801d0ee20104167827700da05bc3a1873f0e822adc00e8b7117aa18ec03e406d807e0044006804b003a01041c8825f054205840ad812700da014c39f87430e8a06cc5ad8b9f166e2e047688bb103ae3b74364404b84d60032020c00d002200fc0b08053003a1d0439f8743008209dc02589ef13d2109403881b300fb2eec015958480e32c54aab8b2280970034008803f02c20e4409e811c80830034008803f02c2056c03680530ede1dc439f874303960104001804b169a2bfc5b8819910725502025c771001a004401f816100da1dbc0e5814b02b6010439f874504320e445054003803a2c5458d82a900050106029800d0e821ca439f87430e8a1cb44f789e90aba10945918b1f0b4e01047f3859f13d500fe0368011001a00743b787710e7e1d0c3a2826b23de00fc6ec804b04ee097c07c807080db0044006876f0ee21cfc3a1874502c609ac78b806d23de010413b80711bb207347d440718eda00743b882cf0ede1d0439f84f9162a2c6c58f80030c760aa44f740658022003413b8bd480ab0044006801d0e521cbc3c08db502f1012e00687430e8a0584080402b8e821d0cab3401180960044066800d003a1ca43b8873f0e861cb401592ab12fe0fd47c481df02b21672015c011019a003402580670e821cfc3a2806501ae2a24015805500fa029c5b8402b801a033403380530e821cfc3a1874501b6) (ReplayFast.packedGroup 6 0xbf41fb943f136a278400cc019017502be01a8a0b05fa011c0088759019e014c9d7888d112a209c452886f05e245dc4f0811b27d9011e01a8a0b019e014c6d080af0bea42cc05686f10e02011c1e580e914964ebc348888d196a209c2668fc102e2457a067c0db006a282c9f880e90c26033c0088da1015e17d485980ad0de20f2c0238a4b05fa245414489e10dd2046c0cd8a7701ae025c53693071369011e0568035141602240588e2d008e26d2067d3f101d2036c31a80e709da03c445488af1122202489180cf276e292a078c0e70d6a3fcc3788f3301e202b49db8a4b23060bcc4f040f198ba039e6628a7727e203a4309875901b629b46988641111a229407380eb91ce02b2073c0e720e24492073cdd126ba460206dc20f006a282c10c89e127e2066c37486b51f420bcc3fb40cf8d1e11fc5368c0d2ade495405689e105c60aaa015c7490b06196410c863505420c5401580eb00a6039c22992ab08c2393c75f802f08f100ae3a4821905fa00ac2a48fb30d22014c4b480ce80571d242c1861304320bf453b80f1111a036c01540f1801e0a8441388a50f2a0bc477983e3015903ae23f80cf04320bf400780db104e22941788d1f0159036e32c831510263ef4027867d0289034645d88b1115620a417840cf8c26086431a82fd14ee003c2a4810f117622c47d9888d115620a4347864105e234c460680ac8183206440988930f2a116c32040bb9446003c4738a2314ee064407780110a9600d45058a4b05fa29b4056832d27e203a430d80bb020e28bc0018a130e9634c442b81a920ed02ee056819101de00442a58a23001e0fa407c402789da1334267801123be009a059c53f00a501eea0f801080ef32d42678a6c80b7156405940479a62298453b40138026033c1df82f5030e1ba40f680071e72011c0c8801900ca039c229805b00f606fc0d891ef2029016e17a8e9b077a027c02982a11a76341c135825318c639bc02d82d2808f033c1de81ed000e027c1bf80131e72014c1df82f5030e1ba41508dd90202355c03280771ad2114c28c8047080e143c69d826b058901de1de81011bb2051479c800700a6000c07384250bca285451a83cf137e030405d8d3d034205c41f8807701460f4469a401381a2288c1df82f50dd240fc08193cf00264042068c8e314460bd437481cd01b64c6c620829301a1036e47181d314460efc17a86e9200240fc07240d393f227fc4d140cf819e08dc05640cf85ea495435c80ce81a30efc47c80e4819f0efc17a86e907c245449eb40bba1ba4632056c0bb14b62a3c6279381158602b44e480351412240451f87d3035902ee05d81c1000d02ee01a8a0905fa0e640568a8f1392015406789ff063e004440d87e5265205c490280ad139200d45048a3f0fa62b0c3ac85f522be453c06d84e48173108c0b940ad951e370c55d94e1017200d450480ad14b60bf40039179115a00442fb8ac280630f0401840b980aa001ca708a8e815b18249b18a8e81571b8427f90fa814f27747de89d08143194c029409587d21da2048c1711aea0042041c6ef0f410186056801080bf014c23b870f09c1009e4948ffe80072a2400186ff0dba0bdc52390f301d21ad40298bf3157e009c39886d3099a017c2ec80870021017e0098002804f347c001c027006a0bdc0018373028a1fec02f802700060dcc1f680a080bf018401a8027000605144ef80e917e62afc027867d00a611844e28f8d00be0ec44f780a705360244555807908f6339a030c02700060dcc7e7402780be0f0401380318bda029a001cbf3006a000c65189df00c2001a001c9c505ee017c7c683b114ae2fcc55f89ef006a287407480830062264c6ad8a3b0cfa014c23080951026520c8c68ab70196000c94d829b1d11025655f8749159e186c41388a5021e32dc8ab94210d862adc008854702e2133400185de810700d450e8391240a001c3e98a3a80bf0bd408b82371b0e28ec01a8a1d012a2b3c5f9805f157e4fc40018ab727be19f44c94003957e178c00885f30005017e6c38a3b012a00d450e8a5705fa2fcc55f86b900a602e402f81c3050a4b0c14f80831b2a082c2a380ab01d216ac30d93cd240620a42f89345073902e600787570bc603a4008861b0ecd017e6c382f50dd20efc01a8f9b05964b04068805f11a602ec05c909d282d03467cd92c1138a0bd41df86e9059601dc6c38a3b14ae00d450e801102ea3d440f68992800716ec5448035143a000c1ed80f11f0a4e04480832f01d22afc51d822b2605000e01a8a1d1512295c17e8003020a27140ba90a701d208ac0408bf3157d02062a680811e99000e0a08035143a295c17e85bb0456000c55f838d0a9a02063a48f5a800708ac2dd832f006a287452b82fd15122b3c3ac84e701021bc49568a3b0e9641dc2a3854b01062adc08d800319f2157a040caab249e29ac2a58175156e271408d8a8907320f0400180810bd6179c0078098804f2a24001c0eb14ae0ec40018abf104a2aac01a8a1d159e3d0c056800f00220cbc2f98ee9066e221c378882f081a1e12001c0eb07620f043ac829b104a3d0c0568027065e264c6dc81ef00063a543068e00804f2adc08489c501a2078c06982ed024e2a2401a80f1143a051452b92071c9a009c4bb8abe8213034c082c5ed15120f0405340d385da049c55b8035143a)))) (q (q (ReplayFast.packedGroup 6 0x95c130825d04c61a3c9f880e901ce000c30980351dda08f401b890913f227f44e7942f0e960bfc0218759142e11ec230866f1c6a3a047448c451136086c10980550422223c45e879b083a15440db4043849e018c2a380d0806f039c01e80ad005a007c35a805304c21a3c01a800327e23bb411e80e9006e027c00394e1032a006c02180630a8e018410c9123111a557c5138223134501862a3861313aa274c17e935f0e9626b47f6947113d2279c378841b0f061054a71404380a64fc407486130e661d1c3ac800f008627ac1c7846113ce19bc44d888f244e106c554404380a6184c10c9123111a2264337846100723f4c529403da7e23bb403f8d5c806f039c00193f101d2007c35a89e10432014c12b8eed1496011c1448a7d08f6118471a402d803e1ad4029825704c2097413180e700064fc477680350dba1ba43738711015a00b401e80430432292c1448a6d0a7e38e2016c05300062844a17853f0846316481d8e8e803f00d400f802d14160f8417b93f100a21b42016c01f0dba02b43738037007a010c5258a6d05120bf4073800304324fc477680e9006a1c8ca1f83cb00c238f4717869100a601cc16d8127130601ac1b98c2f250e00b43cf4073828a0e5c7184061a7e24a12021c03d0dce1b740738003006a4fc40748043149e289c03080578e96015a030d3f101d219f40298bf3071e294a02bc2fb000608640568613000e05140dc9313250e269c21380c114a1010e073800304321b74056877527e23bb4074803505fa0a24101869100a619f40038145013e0e8c943831d04be094c40c8c2f115601cc8c1403d8dce1ba43ba8773006a039c00193f101d227544f389e1007a07dc33e805317e60e3c4f5403da7e203a44e9874b05fa00d4073823d00860f2ca77800717e627ac025882105fa000c3098815117a3f0c2a380cb0079010e9f880e913a61d2c07380030c2600d411e841706aa032c410888f117a26a42a380530cfa00f62bd8220806f1b7405686e70dd2039c00193f11dda03a417182f704a2096c127801b057e00f200fc03501ce000c9f88eed01d2093c942801b040e357405680bf003e290c01b82e305ee096c0478a0b007b2784525821905120e8c44e8cd1185e015437a86f30bb900de9f88eed250a007c52180bf01ce093c1038d5d015a008c00d80e90e321394378808f02660234030803d000600dc10c89e7084e27a47a189e0806f184c01b89e713a6029c0218812806f033c7218057006e293c19e8427195a2942030c0e727e24a1405f808d049e1c647768207003e290c38f853d0de2000c6ae80ad01d2018401e82190f66223444b88a5103a460c4ee8a26811b00d41b980c7028900f601a93f100a20a0c063803d141501860018035139e279c4e9804310ae4eb403089e080872294aaf91250a8e308c008401f817e4fc41278023003e006c776804305e6023404d4043817e4fc401a8043001e024c06e85ef00ca2fcc3814093806a4fc477680e70006093c1038d5d017e006c049804315f6034c00780630a8e42f40568205015208cc05040d3a85e55e40898ce48143003c0508a4f134e27545288219260d028637893f101d2184c17e88bb1156460c0c189e0808702fc9f8824f0036024c77682071aba02b410280e901ce000c3098035101a08cc021917b09ce018c85e801101fa151c37880eb05fa22ec45593c3224a06d2021d3f1049e081c102880d0046007c01a804307920194069825904b6040c8e580a0820715dc9be8007024a315a080c4c92075034e9f88eed049e081c6ae80e700060814406803500860f24a8e801101d2184c05f801b0126008c27480fd136a02b438c86f101a603ae5278a2711ba294a069c2fd02ea45944f040c78e3e260c2a240438e664fc41278207040a203405f801b01263bb46ae8023250a03a407380030c2600d417b90f309ca1dec3be8d39002203f406387771ffa0fe4a778373039e001c100804305fa06ec06940c785ee00d431b8eac817f4fc41278207040a031c40680eb0e6602fc073800327e203a402080530d2208cc8128613047a0f048f8841b244e223444c866f01e3118406f40bf81d61ccc073800327e203a4063804100a61a44127802308ee081c102880d204a007c00d92851dda00d407883c901160bdc1f090f30c6e090c3bd8125043a02fc44289ea81e34fc41278023003e3bb4179809b0e3e558455440eb81ce000c9f880e9018e01040298691049e081c102880d04663bb46ae80ad0c2600d411e8063217a151c3788fed0cda226c44788a722464f0c07580131272282a075c0b505f650ba063d3f1049e3bb4073800f217a081c6ae80ad018e150c92a825b02661322063c00f00c6151c85e80030046007c9f880e900a611dc34880eb07c21e040ed80c726124fb2075c00f0f0e54942fc856481cf4fc437286a9261e093a06dc7830f0e1bc46d740cf9c6a334c1528e40815f000c21184cf26fe11a429f8ab3142e27ac00e82191ca50246392854d142e4ef44f54047819e014c01a87591416011c10c89e1023629dc2129081015a17ec8ae91cf0f060f2c1f380e90de2292c3489227221a2234266882701ae02447e04047a76e1d640758a4b008e004401a8a0b019e014c30a80af01d23e141e580d71052205c4488c7903ca19040658bdd14ed035e01a8a0b1496) (ReplayFast.packedGroup 6 0x3c8407b93b727e2045c38c86f100561e1c958873501d202b41d6817114da02f42a680de80571bc49f885f10ef63d7c07480ad045629b40a480de803b00d41f380051e4201c401583b90dd24edc9f8800f0f0a1e1c38785f91c8a17bc1878f330a2a143c641847b045a4f82002d243008a012c383902f0c12045c00283e7276e00d402a877700c2074c0ec877b03ba438400e8017005a01bc0b3867e803b4fc49db804500960f9c00281170e0e01543bb902f0c1223bc030877b071608cc0ec81d30be2004407480ad0c361bc401a8003295609f479b8fb1005e0ecc0d1847d0d561cec17c8049009a00742928ef300ee41dc5f2814680c340bc056803511d21e1c0078017000652ac14083730076106c89f88971416278440e93ab145d0156817916300ad012e81783e70f12430c0ec8f54808b0f9c9db93f10e1e0d7c85e878901d21cd40ec85f907663404022809d0046068c23e8afd0096150c196404b8e261c3c85e83e70f121cd400281d91a020ecc0228f3704fe479c1af8397015a17e400893b727e20274011847d01d2068c57e84d1024e047c00d806d001e005c00180530d22016414386f50bb901161f3870f0f1242f439a8e450eee17e4022400587ce4edc9f8803500961c3c1af90bd0f121cd400785f103b217e41d98e45002e3404008877704e2099c0028045a13e3c0401d4005800603a404e80231e0e00140228a7d00d615340298691141616ac230922f062e3942025d243205e045c9db804b0dce3ccc38c80530de2015402cd3f101d2000c01a8a0b13c2021406f405787ce3d540ec817e80ab1b9c987832b05322f9a025c545205e0f9c02587771eaa076401b817e8097151425a84bb07ce23bc273803700761e1c0ec83b300d24f8201dc7330af2003a01bc1171e6e0a641878059111500b69f886a52212030a015c0750a02139a003c6b3000d009e031824e80433d84003c007015a009c0108a49005617e4800402b9aba1b7437f86d307c600ac3bf85d100f900ae01d800f0bc62672010c027000e02b437f86dd0042530c04c4021804e001c05686ff0dba008497e86d711ce3c043998aa9001d00860138007015a4fc462e8cf50dfe1b7401a830100420f4c38d91292102239c0078e710792267c076804513f60aba010c027000e02b40fc80351e0203341e48027000e02b418091f10041009e00380ad003f0bcc81783270d6a151447387330e62003c0558aa8800f00d49f880e90d72186c00f802b004e27e44fe89cf285e1d2c17f802d001e285406d85f1006e00442fa923d142e1524613920310ea014c7a2867d000d00de9f880e90e96186c01a854b20263d7426789a100622842016c02b17e600d400f80270d7250bc9f880e9142e00b402984610b5611ec14d8e92805b00d40138a1713fa27e417f86b900564fc4074861b0cfa001c0dd80110866507a013c01f00560bdc9f880e90c3600d40168061006e274c01380530cfa001c5f989eb26ae06ec3e98011133615541e081510196267a013c01f006e01840168017000600ac9f880e908fe009c01885eb13ce0e3c4f587591885009e23f801700064fc4074861b0d72012c4f3838f1206133c01389eb002207543eb404ba7e203a4025841b0bd251d44f58767222a0042025c6e71ce2005c00193f101d21a4417b863d17e603ec4f5403780c2007c0168017000600ac9f880e90432012c33e94e100a61a449d78895112e217440e8323019600dc51389a70e964d342a38fd1208a293a01bc003044623ac01b89a28097007c016801700060864030802b0d7200d49f880e9000e05149de831d250e1a4440c881300a6201c455881f12d2015c14480431bee460c498875909e61984551804b146500b600f802b0d7200d49f880e9001e0a6c0168073000e015403d80030432010c528805714d225a4029404384323ef440c88131156209c0214057944e015c527407b85ee00d41eb8bf307c219fc8a883691f6255849bd4073829a00aa021c2fd05e100b600f802b13aa27a401a814d000e05149038bf313d500ae5178a4b025200b400f93f101d227840018925006e011c0158a7c806f000c10c874b05fa186c01b8817112222c463c87b301961fa201bc21905120bf44028829115224c4155943f278637dc05183cd1f6900b6525801f006a282c00b8a2f13c24fc4074874b05fa003c30d828914ee42f437889150d7e0f2c45488b10a96152400890b301bd007e0098a4b006a1ae41ab800300264fc4074861b0dd20bcc016805324aa1ad438c801f1116083c01b819b0ae6037c1e386f1141629b4983885100f629da01bc6b901760392016c6b906ae000c0098047005a4fc411986b906ae000c074869100261ba4032803714960bfc02189ad28e2109453685e914ed010e374801301be000c9f880e90d2204542a680112a3a4fb201bc691146e0e3c08a8a330bd228d2016d3f104661ae41ab801301be292c517800327e203a430d82ff01c20bcc00982ff0c361d9c01680110aaa4fb2016c7770d22186c2d593ed0af2106c3b0863c803f00d49f880e9047a3bb407380030c26007c347825d0d6a095c029802d006e004c1638777033608cc5058043049e018c2a380df08c219bc44d88bd00c30bf417d8a268087014c399800f01e2184c337889b111e4c349134037807a02b400f86b500a6)) (q (ReplayFast.packedGroup 6 0x1c143bb93b71ec21aa4008800b006a006c00680010d1e4fc407480ad000608ac01180258d6a014c00f8a0a804701dc4d78cb4803f000c05a821905f61d9c4f540058036001200ec6a90001006e00680210016000420c83db199223e4905870d03b21e22006c001001a1c344d280010036003406a923100161d6c01a85c107910036918800b00661d6c027800123ce4ab41f286b3006a02b400680028037000435a93f1003611ec029800b0066013c0008035003a1c2c359801f187e098c1b380f4803f014c1bf8277070627ec0f894670855007600086b323ce0f9401a92ad0036014c918800b00661d6c000868f27e203a40568003149600749f682e70b9e27ac50b8fd3138100762f485e30242009200dc777001600cc00086b321720012005c01f0dd2002c39a875b001e1d3c01083e7015a0ee478f8e71050a0004354800300261ba434786b505e6014c00d86f1286d006e09092c88017000435486e90d1e4fc4005802107721acc35a82f307ce03a40568013000608ac02987850de2526444d8047046603c4335400b812a002c00086a91ec2000c9f880e9045600d42e18d87009e1ba434780110046083c00d90970e161c340418fa1003a14641f4806511c215cc2f88a4b14160bf40ba802e803b0004354801b006a170c0278d870d1e3d84001800b0046083c84b870b0e1a020c7d093f10d6a007413b91ef04c60d9a00dc5c31b0e000434786a91ec2000c00593f101d2009420d801b0e164222012c011244e292c4da8a6d111a05d426790a11eca4e0a00dcfa100024fc400d86b5003b11ec071401b89ce013c6c38f61213a000413b83fc8017000435980ac8003000401091c9003a0004010875b009e02b401280030016009c00d8a4b0086278200dc001240a0082005c035000200846c38a0b00161ba438c86f1003a02b49f880e90c36006c0088001004200b41e588e10be200c47d0803705fa00e4072857302ea02045358aa28073000401880211b0e02ea01bca53044a293a018c001004200b41e588e10be2361c00e80ad27e203a400d801121f23e84525861b05fa00bc0ba89b4805f020406f402d804a000c9f880e90016006c0088001004200b44708fa103b200bc87c8f3300a611ec3488ebb1bd6118401c817514a500be00586e90e321bc400080211b0e00740568025003600449f8802f0d7a22bc41780d6805f006c00080211b0e0074196402d80020fa401040258002008400e80248017007400080210016009608380328017000401091c9000200847d082f300160094013c035000200849028a0a804b0004010804f0eb6007400180ad003600440128003006a009c4ea8a51134e294c0c6812c804f010c4f4835b1335009600d8ef30002008400e80ad006a00443ad804f07d203e401280310019009601a89e7149e010c508400b803a002a011ca4b1b9e282a00ec00124620082005c2f72486000c023800100421d6c00e80d90015007600080210eb64fc402d803504b609c400e80f519e601a40128ce1086a0a3200ec00106ce008200dc001012a0082006ca4b13c2010c5054005808e000a000c001000a1b12000c01b0eb200149f88001001a10c4029400d803600143ac800103cd002e9f8802c80030074006800507a6006c3a793f101d2011430480350ee61b9c01d80230e3a09c4627825b00160004536806b0165008e37387750036003c00b874f0e6a00141e9877d0e120eac70391db006e40ea00ec00d000a0f4c3048fab00361d3c056800f002e00d400193f101d2011438b871f0de21dec7168011003a1ddc1da86fb0076106c138825b000201ac0298691214229b200ec01b0efa003400283d3001e005c3a78735008a18249f880351c0e0eac812802323b6007481d806b05ee09c4000401d8982017a006c01b0eb21cd400283d327e2003401d87771c0e008c23e401b808a00141e9860927e200d400d873b0e720c3c1888027053200bc38f80491a3200747d5827104ce1d9462f92e5276e4fbc02b85f90eee004437d84e70096003423d857900d603fc0a281428097000c05682f90e7618240008d7700ce05a402993e10196282c057841b23ae279a00ec00527e200749db8ca0805f00141e9801b061e0a640174049800a0f4c636401b800a0f4c00d829925ca0f9c062401b80361b94987401b800a006c81b8e4525c9006e022800507a618249f8803505ee4b942fd80c90036012412d82710eca0004035805320761382000c14528ce04bc0f88001014a3832024c10111a1006e972801b000a0f4c304808b01621bec1f38023003607649ac4045800a0f4c2e1402d994200762268052800b065c00293f1007a0074127830f07ce148402e401d803a001401e93f11dda00b4017c77500ad00b6002803d0e9e02b401a93f11dda1cd4724801d001e005c00187590e661824127928500ae1ddc1f3805d03b21e24378870f0056150c2bd808d0196087401d89e11306106c4ec805080570164029401d800a4fc400e875b051e093a00ec6e9077200149f888e7217a170c3878eed250a0b1a002d3f1276e0f9c0028f21077203dc00e934b011246c40be82f90e6a0c241d78785050a1bc43b180ad01d2000c11582331de6358c9e1401d800a0ee437483e7003a39c42a2802b0e1e03643c487351c8900ae03885e300220ee43748e7107ce) (q (ReplayFast.packedGroup 4 0x448cd86b512fd002e7b08009000a001c8d893ed001e00a4536819101de0f9c00a8011015a152c07c40079ec2002400280190002001c0278f610012292c01a8a0b27e203a434789e10066000c309834680130014000801307fe001c1ef92ad0e1a4542002c0010d6600240068021000a02c400d800b000227844da8a6d0d6a1aa403c80530172000a004c00127e21acc0744005801a00841f38011001600d400d800d0042000434793f1000a40043c392b100121e248ae800f01d202b4378870b0e0a005c30d8003003a106c67d802500ed007600580170006006c000868f214229b4020802a800b007400f8f610009007e01180270be2004400086b3003a0dcc005803500360034000868f27e203a4056800304561ad404880531416007c8c39105111a0bec43980f3146d009e006802100021b7437f88110cba1cc43bb86d304e600ec780832680470764008800d0042002c9f88035004606bc36e86ff102200f4444865d016e1f543998731001e1ddc14a80e90da629e426681dd004e014c2bd803f19321bdc27140278006184c013801f0692021c51b4027810e285a011c1d90022002c01a801b001a008400093f100461cd43ac800f0e9e0ecc02e801701d23cdc11581dd004a0d24517402383b20034010800b00021e147aa86f10e16) (ReplayFast.packedGroup 1 0xa000434780351ec20024505800700520eec8d88a6d27da002c4f08609035e1b7400180970432)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34237 : (runProg 6 (evenMask 217) (s34237,get4 s34237 0) p34237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h48 h64 h69 h79 h84 h108 h112 h120 h127
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z5341 u32 32),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),Z6750,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2461 48),Z7428,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z271,Z3737,Z271,Z271⟩,⟨(R u84 Z1021 84),(R Z5627 u32 32),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1819,Z6888,Z1819,Z1819⟩,⟨Z2658,Z7636,Z2658,Z2658⟩⟩,⟨⟨Z489,Z4283,Z489,Z489⟩,⟨(R u121 Z1265 121),Z6054,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1952,Z7003,Z1952,Z1952⟩,(R u127 (R u120 Z2856 120) 127)⟩,⟨⟨Z631,(R Z4847 u60 60),Z631,Z631⟩,⟨Z1426,(R Z6434 u108 108),Z1426,Z1426⟩,⟨(R Z2188 u108 108),Z7191,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z888 u20 20),(R Z5410 u60 60),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1723,Z6784,Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z7465,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3799,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,(R Z5715 u60 60),Z1076,Z1076⟩,⟨Z1835,Z6906,Z1835,Z1835⟩,⟨(R u84 Z2701 84),Z7743,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4447 u32 32),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1312 u58 58),Z6142,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z1973,Z7055,Z1973,Z1973⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4950 u60 60),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6522,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2240 u108 108),Z7227,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z5509 u32 32),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1750,Z6818,Z1750,Z1750⟩,⟨(R (R Z2585 u54 54) u58 58),Z7515,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z422 65),Z3839,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1119,(R Z5809 u60 60),Z1119,Z1119⟩,⟨(R Z1865 u108 108),Z6934,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7801,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z559,(R Z4643 u60 60),Z559,Z559⟩,⟨Z1340,Z6250,Z1340,Z1340⟩,⟨(R Z2053 u56 56),Z7083,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z699,(R Z5027 u60 60),Z699,Z699⟩,⟨(R u126 Z1542 126),Z6626,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7293,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3415⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3690,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1005 84),(R Z5592 u32 32),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1773,Z6858,Z1773,Z1773⟩,⟨Z2620,Z7590,Z2620,Z2620⟩⟩,⟨⟨Z470,Z4059,Z470,Z470⟩,⟨(R u7 Z1149 7),Z5982,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1914,Z6969,Z1914,Z1914⟩,⟨(R u126 Z2806 126),Z7848,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z586,Z4773,Z586,Z586⟩,⟨Z1381,Z6350,Z1381,Z1381⟩,⟨(R u121 Z2126 121),Z7135,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3060 121)⟩,⟨⟨Z758,(R (R Z5245 u32 32) u60 60),Z758,Z758⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6716,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2347 u125 125),Z7347,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3534,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z5348 u32 32),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z6755,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7442,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,⟨Z1032,(R (R Z5641 u32 32) u60 60),Z1032,Z1032⟩,⟨Z1823,Z6892,Z1823,Z1823⟩,⟨Z2663,Z7645,Z2663,Z2663⟩⟩,⟨⟨Z493,(R Z4305 u60 60),Z493,Z493⟩,⟨(R u121 Z1274 121),Z6082,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1957,Z7016,Z1957,Z1957⟩,(R u120 Z2908 120)⟩,⟨⟨(R u79 Z638 79),Z4859,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u84 Z1431 84),Z6450,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2198,Z7196,Z2198,Z2198⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z5432 u32 32),Z897,Z897⟩,⟨Z1734,Z6788,Z1734,Z1734⟩,⟨(R u121 Z2544 121),(R Z7479 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3805,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,Z5738,Z1088,Z1088⟩,⟨Z1839,Z6912,Z1839,Z1839⟩,⟨(R u120 (R u84 Z2705 84) 120),Z7752,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z547,Z4491,Z547,Z547⟩,⟨Z1316,Z6178,Z1316,Z1316⟩,⟨(R u7 Z1981 7),(R Z7064 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2949 121)⟩,⟨⟨Z683,(R Z4979 u32 32),Z683,Z683⟩,⟨Z1487,(R Z6554 u108 108),Z1487,Z1487⟩,⟨Z2246,Z7236,Z2246,Z2246⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),(R Z5517 u32 32),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1754,(R Z6835 u108 108),Z1754,Z1754⟩,⟨Z2596,Z7522,Z2596,Z2596⟩⟩,⟨⟨Z436,Z3861,Z436,Z436⟩,⟨Z1125,(R Z5830 u60 60),Z1125,Z1125⟩,⟨(R Z1869 u108 108),Z6938,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2749,(R Z7812 u108 108),Z2749,Z2749⟩⟩,⟨⟨Z563,Z4695,Z563,Z563⟩,⟨Z1349,(R Z6278 u108 108),Z1349,Z1349⟩,⟨(R u57 Z2086 57),(R Z7091 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3032 57)⟩,⟨⟨Z703,(R Z5052 u60 60),Z703,Z703⟩,⟨Z1547,Z6646,Z1547,Z1547⟩,⟨Z2323,Z7297,Z2323,Z2323⟩,Z3424⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3708,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1009 84),(R Z5602 u32 32),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1788,(R Z6865 u108 108),Z1788,Z1788⟩,⟨Z2632,Z7594,Z2632,Z2632⟩⟩,⟨⟨Z477,Z4107,Z477,Z477⟩,⟨(R (R Z1205 u20 20) u56 56),Z5998,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z1922 u69 69),Z6976,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨(R Z595 u108 108),Z4793,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1389,Z6366,Z1389,Z1389⟩,⟨Z2145,(R Z7148 u108 108),Z2145,Z2145⟩,(R Z3121 u108 108)⟩,⟨⟨(R u79 Z785 79),(R Z5275 u60 60),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6721,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u126 Z2391 126),(R Z7366 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,(R Z5371 u60 60),Z869,Z869⟩,⟨(R u65 Z1700 65),Z6762,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z7448,Z2507,Z2507⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3778,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1056,(R Z5661 u60 60),Z1056,Z1056⟩,⟨Z1827,Z6896,Z1827,Z1827⟩,⟨Z2669,(R Z7663 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R Z518 u15 15),(R Z4371 u32 32),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u121 Z1280 121),Z6102,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1962,Z7026,Z1962,Z1962⟩,(R u120 Z2916 120)⟩,⟨⟨Z652,(R Z4881 u60 60),Z652,Z652⟩,⟨(R u84 Z1437 84),Z6466,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2213,Z7203,Z2213,Z2213⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3606,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),(R Z5452 u60 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1738,Z6795,Z1738,Z1738⟩,⟨(R u121 Z2551 121),Z7502,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3818,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1103,Z5757,Z1103,Z1103⟩,⟨Z1848,Z6922,Z1848,Z1848⟩,⟨(R u120 Z2709 120),Z7760,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z551,Z4539,Z551,Z551⟩,⟨Z1325,Z6198,Z1325,Z1325⟩,⟨(R u7 Z1990 7),Z7071,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z687,(R Z4985 u32 32),Z687,Z687⟩,⟨(R Z1498 u125 125),(R Z6586 u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u48 Z2253 48),Z7251,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3653,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),(R Z5549 u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1758,Z6842,Z1758,Z1758⟩,⟨Z2608,Z7550,Z2608,Z2608⟩⟩,⟨⟨Z453,Z3881,Z453,Z453⟩,⟨(R u7 Z1132 7),(R Z5864 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1885,Z6947,Z1885,Z1885⟩,⟨Z2764,(R Z7823 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z569,Z4735,Z569,Z569⟩,⟨Z1360,Z6306,Z1360,Z1360⟩,⟨(R u57 Z2099 57),Z7108,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5208,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1577 u15 15) u32 32) u63 63),Z6682,(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R (R Z1577 u15 15) u32 32) u63 63)⟩,⟨Z2332,(R Z7303 u108 108),Z2332,Z2332⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3715,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5609 u32 32),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1799,Z6876,Z1799,Z1799⟩,⟨Z2645,Z7612,Z2645,Z2645⟩⟩,⟨⟨Z481,(R Z4203 u32 32),Z481,Z481⟩,⟨(R u84 Z1219 84),(R Z6014 u108 108),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1928,Z6981,Z1928,Z1928⟩,Z2825⟩,⟨⟨Z599,(R Z4813 u32 32),Z599,Z599⟩,⟨Z1393,(R Z6386 u108 108),Z1393,Z1393⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7159 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R Z5305 u60 60),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨Z1638,Z6733,Z1638,Z1638⟩,⟨Z2401,Z7399,Z2401,Z2401⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R Z5395 u60 60),Z882,Z882⟩,⟨Z1706,Z6779,Z1706,Z1706⟩,⟨(R u57 Z2516 57),(R Z7457 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3784,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5685 u60 60),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1831,Z6900,Z1831,Z1831⟩,⟨Z2695,(R Z7693 u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u79 Z525 79),(R Z4415 u60 60),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1291,Z6122,Z1291,Z1291⟩,⟨Z1968,Z7042,Z1968,Z1968⟩,(R (R u120 Z2926 120) u128 128)⟩,⟨⟨Z663,(R Z4924 u32 32),Z663,Z663⟩,⟨Z1447,Z6498,Z1447,Z1447⟩,⟨(R Z2236 u108 108),(R Z7211 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,(R Z5486 u60 60),Z909,Z909⟩,⟨Z1743,Z6808,Z1743,Z1743⟩,⟨Z2564,Z7507,Z2564,Z2564⟩⟩,⟨⟨(R u1 Z398 1),Z3830,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1110,(R Z5781 u60 60),Z1110,Z1110⟩,⟨Z1856,Z6926,Z1856,Z1856⟩,⟨Z2719,Z7768,Z2719,Z2719⟩⟩,⟨⟨Z555,Z4575,Z555,Z555⟩,⟨Z1336,Z6222,Z1336,Z1336⟩,⟨(R u7 Z1996 7),Z7076,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z692,(R Z5000 u60 60),Z692,Z692⟩,⟨(R u126 Z1535 126),Z6610,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2266 u60 60),(R Z7261 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3386⟩⟩,⟨⟨⟨Z141,Z3674,Z141,Z141⟩,⟨(R u84 Z1001 84),(R Z5579 u60 60),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1762,Z6848,Z1762,Z1762⟩,⟨Z2613,Z7568,Z2613,Z2613⟩⟩,⟨⟨Z462,Z4019,Z462,Z462⟩,⟨(R u7 Z1141 7),Z5966,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1897,Z6957,Z1897,Z1897⟩,⟨(R Z2770 u125 125),(R Z7828 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z577,Z4743,Z577,Z577⟩,⟨Z1365,Z6330,Z1365,Z1365⟩,⟨(R u121 Z2119 121),Z7129,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5237 u32 32),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u79 Z1582 79),Z6702,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R Z2342 u125 125),Z7335,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3441⟩⟩,⟨⟨⟨Z267,Z3722,Z267,Z267⟩,⟨(R u84 Z1017 84),(R Z5617 u32 32),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1815 u67 67),Z6884,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2651,Z7622,Z2651,Z2651⟩⟩,⟨⟨Z485,Z4259,Z485,Z485⟩,⟨Z1235,Z6030,Z1235,Z1235⟩,⟨(R (R Z1948 u46 46) u54 54),Z6995,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨(R Z621 u15 15),(R Z4833 u32 32),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1421,Z6410,Z1421,Z1421⟩,⟨(R Z2183 u108 108),(R Z7168 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z823 1),(R Z5325 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1656 u128 128),Z6738,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7409,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z5342 u32 32),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),Z6752,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7432,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨Z290,Z3738,Z290,Z290⟩,⟨(R u84 Z1022 84),(R (R Z5630 u32 32) u60 60),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1820,Z6889,Z1820,Z1820⟩,⟨Z2660,Z7637,Z2660,Z2660⟩⟩,⟨⟨Z490,Z4291,Z490,Z490⟩,⟨(R u121 Z1268 121),Z6058,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1953,(R Z7005 u108 108),Z1953,Z1953⟩,(R u127 Z2862 127)⟩,⟨⟨Z632,Z4851,Z632,Z632⟩,⟨(R u84 Z1428 84),Z6438,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2189,Z7192,Z2189,Z2189⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R Z5413 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1724,Z6785,Z1724,Z1724⟩,⟨(R u121 Z2538 121),Z7469,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3800,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R Z5723 u60 60),Z1077,Z1077⟩,⟨Z1836,Z6907,Z1836,Z1836⟩,⟨(R u84 Z2702 84),(R Z7744 u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4451 u32 32),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6154 u108 108),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z1974,Z7058,Z1974,Z1974⟩,(R u57 Z2946 57)⟩,⟨⟨Z679,(R Z4964 u60 60),Z679,Z679⟩,⟨(R (R Z1472 u30 30) u61 61),Z6538,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2241,Z7228,Z2241,Z2241⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R Z5511 u32 32),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1751,Z6819,Z1751,Z1751⟩,⟨(R (R Z2586 u54 54) u58 58),Z7516,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),Z3840,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1121,(R Z5812 u60 60),Z1121,Z1121⟩,⟨(R Z1866 u108 108),Z6935,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7808 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z560,Z4675,Z560,Z560⟩,⟨Z1341,Z6258,Z1341,Z1341⟩,⟨(R u120 Z2068 120),Z7084,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z700,(R Z5034 u60 60),Z700,Z700⟩,⟨(R u126 Z1544 126),Z6634,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7294,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3418⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3691,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1006 84),(R Z5594 u32 32),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1779,(R Z6859 u108 108),Z1779,Z1779⟩,⟨Z2622,Z7591,Z2622,Z2622⟩⟩,⟨⟨Z472,Z4067,Z472,Z472⟩,⟨Z1182,Z5986,Z1182,Z1182⟩,⟨(R (R Z1919 u69 69) u103 103),Z6972,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u126 Z2807 126)⟩,⟨⟨Z589,Z4774,Z589,Z589⟩,⟨Z1384,Z6354,Z1384,Z1384⟩,⟨(R u121 Z2128 121),(R Z7141 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨(R u48 Z771 48),Z5248,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u79 Z1591 79),Z6717,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u126 Z2380 126),Z7357,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z5350 u32 32) u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),Z6756,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2472 48),Z7445,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3763,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1044,(R Z5643 u32 32),Z1044,Z1044⟩,⟨Z1824,Z6893,Z1824,Z1824⟩,⟨Z2664,(R Z7648 u108 108),Z2664,Z2664⟩⟩,⟨⟨Z503,(R Z4307 u60 60),Z503,Z503⟩,⟨(R u121 Z1276 121),(R Z6086 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1959,Z7020,Z1959,Z1959⟩,(R u120 Z2910 120)⟩,⟨⟨(R u79 Z641 79),Z4862,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1432,Z6454,Z1432,Z1432⟩,⟨Z2207,Z7197,Z2207,Z2207⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),(R Z5433 u32 32),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1735,(R Z6789 u108 108),Z1735,Z1735⟩,⟨(R u121 Z2547 121),Z7491,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3806,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5741 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1844,(R Z6913 u108 108),Z1844,Z1844⟩,⟨Z2706,Z7753,Z2706,Z2706⟩⟩,⟨⟨Z548,Z4495,Z548,Z548⟩,⟨Z1317,Z6182,Z1317,Z1317⟩,⟨(R u7 Z1984 7),Z7068,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2951 121)⟩,⟨⟨Z684,(R Z4980 u32 32),Z684,Z684⟩,⟨(R Z1495 u125 125),Z6558,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u48 Z2247 48),(R Z7244 u108 108),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),(R (R Z5519 u32 32) u60 60),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1755,Z6837,Z1755,Z1755⟩,⟨Z2602,(R Z7527 u108 108),Z2602,Z2602⟩⟩,⟨⟨Z440,Z3866,Z440,Z440⟩,⟨Z1126,(R Z5833 u60 60),Z1126,Z1126⟩,⟨(R Z1870 u108 108),Z6939,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2757,(R Z7813 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z564,(R Z4703 u60 60),Z564,Z564⟩,⟨Z1353,Z6282,Z1353,Z1353⟩,⟨(R u57 Z2089 57),Z7097,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3033 57)⟩,⟨⟨Z704,(R Z5195 u32 32),Z704,Z704⟩,⟨Z1553,Z6650,Z1553,Z1553⟩,⟨Z2325,Z7298,Z2325,Z2325⟩,Z3425⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3710,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1010 84),(R Z5604 u32 32),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1789,Z6867,Z1789,Z1789⟩,⟨Z2634,Z7595,Z2634,Z2634⟩⟩,⟨⟨Z478,(R Z4113 u60 60),Z478,Z478⟩,⟨(R (R Z1206 u32 32) u56 56),Z6002,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6977,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u126 Z2815 126)⟩,⟨⟨(R Z596 u108 108),(R Z4797 u60 60),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1390,Z6370,Z1390,Z1390⟩,⟨Z2151,(R Z7154 u108 108),Z2151,Z2151⟩,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u79 Z787 79),(R Z5283 u60 60),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1633,Z6723,Z1633,Z1633⟩,⟨(R u126 Z2393 126),Z7368,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z871,Z5376,Z871,Z871⟩,⟨(R u65 Z1701 65),Z6764,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),(R Z7449 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z298 u69 69),Z3780,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1058,Z5663,Z1058,Z1058⟩,⟨Z1828,(R Z6897 u108 108),Z1828,Z1828⟩,⟨(R (R Z2690 u20 20) u60 60),(R Z7669 u108 108),(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩⟩,⟨⟨(R Z519 u15 15),Z4383,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1282,Z6110,Z1282,Z1282⟩,⟨Z1963,Z7036,Z1963,Z1963⟩,(R u120 Z2920 120)⟩,⟨⟨Z653,(R Z4892 u60 60),Z653,Z653⟩,⟨(R u84 Z1438 84),Z6474,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2226,Z7204,Z2226,Z2226⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3610,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),(R Z5462 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1739,Z6796,Z1739,Z1739⟩,⟨Z2556,Z7503,Z2556,Z2556⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨Z1104,(R Z5759 u60 60),Z1104,Z1104⟩,⟨Z1850,Z6923,Z1850,Z1850⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z7763 u108 108),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z552,(R Z4547 u60 60),Z552,Z552⟩,⟨Z1326,Z6202,Z1326,Z1326⟩,⟨(R u7 Z1992 7),Z7072,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z689,(R Z4987 u32 32),Z689,Z689⟩,⟨(R Z1499 u125 125),Z6594,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u48 Z2255 48),Z7252,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3658,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R Z5557 u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1759,Z6843,Z1759,Z1759⟩,⟨Z2610,Z7552,Z2610,Z2610⟩⟩,⟨⟨Z456,(R Z3997 u32 32),Z456,Z456⟩,⟨(R u7 Z1135 7),Z5954,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1888,Z6952,Z1888,Z1888⟩,⟨(R Z2766 u125 125),Z7825,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z573,(R Z4738 u32 32),Z573,Z573⟩,⟨Z1361,Z6310,Z1361,Z1361⟩,⟨(R u121 Z2112 121),(R Z7114 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5220 u60 60),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),(R Z6690 u108 108),(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,⟨Z2334,Z7312,Z2334,Z2334⟩,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3716,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1014 84),(R Z5611 u32 32),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1805,(R Z6878 u108 108),Z1805,Z1805⟩,⟨Z2646,Z7613,Z2646,Z2646⟩⟩,⟨⟨Z482,Z4207,Z482,Z482⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6018,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1931,(R Z6988 u108 108),Z1931,Z1931⟩,Z2837⟩,⟨⟨Z605,Z4815,Z605,Z605⟩,⟨Z1394,Z6390,Z1394,Z1394⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7163 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3207 126)⟩,⟨⟨Z811,(R Z5308 u60 60),Z811,Z811⟩,⟨Z1644,Z6734,Z1644,Z1644⟩,⟨(R u48 Z2402 48),Z7400,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z5404,Z883,Z883⟩,⟨Z1712,Z6781,Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z7462,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3786,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5696 u60 60),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1832,Z6902,Z1832,Z1832⟩,⟨(R u84 Z2696 84),(R Z7708 u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4431 u32 32),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1302,Z6126,Z1302,Z1302⟩,⟨Z1969,Z7043,Z1969,Z1969⟩,(R (R u120 Z2928 120) u128 128)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4935 u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1461,Z6502,Z1461,Z1461⟩,⟨(R Z2237 u108 108),Z7213,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,(R Z5497 u60 60),Z915,Z915⟩,⟨Z1744,Z6811,Z1744,Z1744⟩,⟨Z2576,(R Z7508 u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z415 65),Z3833,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1112,(R Z5784 u60 60),Z1112,Z1112⟩,⟨Z1857,(R Z6928 u108 108),Z1857,Z1857⟩,⟨Z2735,Z7780,Z2735,Z2735⟩⟩,⟨⟨Z556,(R Z4583 u60 60),Z556,Z556⟩,⟨Z1337,Z6226,Z1337,Z1337⟩,⟨(R u7 Z1997 7),Z7077,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z693,(R Z5010 u60 60),Z693,Z693⟩,⟨(R u126 Z1536 126),(R Z6614 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2295,Z7267,Z2295,Z2295⟩,Z3388⟩⟩,⟨⟨⟨Z156,Z3675,Z156,Z156⟩,⟨(R u84 Z1002 84),(R Z5582 u60 60),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1763,(R Z6852 u108 108),Z1763,Z1763⟩,⟨Z2617,Z7578,Z2617,Z2617⟩⟩,⟨⟨Z464,Z4035,Z464,Z464⟩,⟨(R u7 Z1143 7),Z5970,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1902,Z6961,Z1902,Z1902⟩,⟨(R Z2771 u125 125),(R Z7829 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z580,Z4745,Z580,Z580⟩,⟨Z1369,(R Z6334 u108 108),Z1369,Z1369⟩,⟨(R u121 Z2121 121),Z7131,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5238 u32 32),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u127 Z1583 127),Z6713,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2344 u125 125),Z7337,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3443⟩⟩,⟨⟨⟨Z268,Z3725,Z268,Z268⟩,⟨(R u84 Z1018 84),(R Z5621 u32 32),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6885,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2652,Z7625,Z2652,Z2652⟩⟩,⟨⟨Z486,(R Z4263 u32 32),Z486,Z486⟩,⟨(R u57 Z1239 57),Z6038,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6996,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z2851 u63 63)⟩,⟨⟨(R Z625 u15 15),(R (R Z4836 u32 32) u60 60),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u84 Z1422 84),Z6414,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2185 u108 108),Z7170,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z840 65),(R Z5327 u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1657 u128 128),Z6740,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7413,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z5344 u32 32),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),Z6753,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u48 Z2463 48),Z7435,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z291,Z3739,Z291,Z291⟩,⟨Z1023,(R Z5638 u32 32),Z1023,Z1023⟩,⟨Z1821,Z6890,Z1821,Z1821⟩,⟨Z2661,(R Z7639 u108 108),Z2661,Z2661⟩⟩,⟨⟨Z491,Z4295,Z491,Z491⟩,⟨(R u121 Z1270 121),Z6070,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1954,Z7010,Z1954,Z1954⟩,(R u120 Z2905 120)⟩,⟨⟨Z635,Z4855,Z635,Z635⟩,⟨(R u84 Z1429 84),Z6442,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2194,Z7193,Z2194,Z2194⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3586,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z892 84),(R Z5418 u32 32),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1726,Z6786,Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R Z7470 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3801,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1079,Z5727,Z1079,Z1079⟩,⟨Z1837,Z6909,Z1837,Z1837⟩,⟨(R u120 Z2703 120),Z7749,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4461 u32 32) u60 60),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6162,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z1975,Z7059,Z1975,Z1975⟩,(R u57 Z2947 57)⟩,⟨⟨Z680,(R Z4966 u32 32),Z680,Z680⟩,⟨Z1479,Z6542,Z1479,Z1479⟩,⟨(R u48 Z2243 48),Z7231,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),(R Z5512 u32 32),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1752,Z6822,Z1752,Z1752⟩,⟨Z2589,(R Z7518 u108 108),Z2589,Z2589⟩⟩,⟨⟨(R u65 Z427 65),Z3841,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1123,(R Z5826 u60 60),Z1123,Z1123⟩,⟨Z1867,Z6936,Z1867,Z1867⟩,⟨(R Z2745 u61 61),Z7809,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z561,(R Z4685 u60 60),Z561,Z561⟩,⟨Z1346,Z6262,Z1346,Z1346⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z7085,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z701,(R Z5045 u60 60),Z701,Z701⟩,⟨(R u126 Z1545 126),(R Z6638 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7295,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3420⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3696,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1007 84),(R (R Z5596 u32 32) u60 60),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1782,Z6861,Z1782,Z1782⟩,⟨Z2623,Z7592,Z2623,Z2623⟩⟩,⟨⟨Z473,(R Z4071 u32 32),Z473,Z473⟩,⟨(R (R Z1203 u20 20) u32 32),Z5990,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6974,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u126 (R u120 Z2809 120) 126)⟩,⟨⟨Z593,(R Z4782 u60 60),Z593,Z593⟩,⟨Z1387,Z6358,Z1387,Z1387⟩,⟨Z2131,Z7146,Z2131,Z2131⟩,(R Z3119 u128 128)⟩,⟨⟨(R u48 Z773 48),(R Z5256 u60 60),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u127 Z1592 127),Z6719,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2382 126),Z7360,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z5361 u60 60),Z859,Z859⟩,⟨(R u65 Z1695 65),Z6758,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7446,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3775,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1049,(R (R Z5645 u32 32) u60 60),Z1049,Z1049⟩,⟨Z1825,Z6894,Z1825,Z1825⟩,⟨Z2665,Z7660,Z2665,Z2665⟩⟩,⟨⟨(R Z514 u15 15),(R Z4319 u32 32),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1277 121),Z6090,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1960,(R Z7023 u108 108),Z1960,Z1960⟩,(R u120 Z2911 120)⟩,⟨⟨Z644,(R Z4866 u60 60),Z644,Z644⟩,⟨(R u84 Z1434 84),Z6458,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2210,(R Z7198 u108 108),Z2210,Z2210⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),(R Z5437 u32 32),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1736,Z6791,Z1736,Z1736⟩,⟨(R u121 Z2548 121),Z7492,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3808,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5745 u60 60),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1845,Z6919,Z1845,Z1845⟩,⟨(R u84 Z2707 84),Z7754,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z549,Z4531,Z549,Z549⟩,⟨Z1320,Z6190,Z1320,Z1320⟩,⟨(R u7 Z1986 7),Z7069,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2952 121)⟩,⟨⟨Z685,(R Z4981 u32 32),Z685,Z685⟩,⟨(R Z1496 u125 125),Z6562,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u48 Z2249 48),Z7246,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),(R Z5530 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1756,Z6840,Z1756,Z1756⟩,⟨Z2605,Z7540,Z2605,Z2605⟩⟩,⟨⟨Z450,Z3868,Z450,Z450⟩,⟨Z1127,(R Z5855 u60 60),Z1127,Z1127⟩,⟨Z1871,Z6940,Z1871,Z1871⟩,⟨Z2758,Z7821,Z2758,Z2758⟩⟩,⟨⟨Z565,(R Z4715 u60 60),Z565,Z565⟩,⟨Z1355,Z6294,Z1355,Z1355⟩,⟨(R u57 Z2095 57),(R Z7103 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5204,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1564,(R Z6658 u108 108),Z1564,Z1564⟩,⟨Z2326,Z7299,Z2326,Z2326⟩,Z3427⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3712,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u84 Z1011 84),(R (R Z5606 u32 32) u60 60),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1791,Z6868,Z1791,Z1791⟩,⟨Z2635,Z7596,Z2635,Z2635⟩⟩,⟨⟨Z479,(R Z4115 u60 60),Z479,Z479⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z6006,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z1924,(R Z6978 u108 108),Z1924,Z1924⟩,(R u126 Z2816 126)⟩,⟨⟨(R Z597 u108 108),(R Z4800 u32 32),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1391,Z6374,Z1391,Z1391⟩,⟨(R (R Z2157 u46 46) u58 58),Z7156,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u79 Z790 79),(R Z5290 u60 60),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1635,(R Z6727 u108 108),Z1635,Z1635⟩,⟨(R u126 Z2394 126),Z7372,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R Z5380 u60 60),Z873,Z873⟩,⟨(R u65 Z1703 65),Z6769,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z7450,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3782,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1067,(R Z5670 u60 60),Z1067,Z1067⟩,⟨Z1829,Z6898,Z1829,Z1829⟩,⟨(R (R (R Z2692 u20 20) u56 56) u60 60),(R Z7674 u108 108),(R (R (R Z2692 u20 20) u56 56) u60 60),(R (R (R Z2692 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z522,Z4403,Z522,Z522⟩,⟨Z1288,Z6114,Z1288,Z1288⟩,⟨Z1965,Z7038,Z1965,Z1965⟩,(R u120 Z2923 120)⟩,⟨⟨Z654,(R Z4896 u60 60),Z654,Z654⟩,⟨(R u84 Z1440 84),(R Z6478 u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2232,Z7205,Z2232,Z2232⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3611,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),(R Z5471 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1740,(R Z6802 u108 108),Z1740,Z1740⟩,⟨Z2560,Z7505,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z389 1),Z3824,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1105,(R Z5766 u60 60),Z1105,Z1105⟩,⟨Z1851,Z6924,Z1851,Z1851⟩,⟨(R u120 (R u84 Z2711 84) 120),(R Z7764 u108 108),(R u120 (R u84 Z2711 84) 120),(R u120 (R u84 Z2711 84) 120)⟩⟩,⟨⟨Z553,Z4567,Z553,Z553⟩,⟨Z1328,Z6206,Z1328,Z1328⟩,⟨(R u7 Z1993 7),Z7073,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z690,(R (R Z4989 u32 32) u60 60),Z690,Z690⟩,⟨(R u126 Z1530 126),Z6602,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2257,(R Z7253 u108 108),Z2257,Z2257⟩,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),(R Z5564 u60 60),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1760,(R Z6844 u108 108),Z1760,Z1760⟩,⟨Z2611,(R Z7553 u108 108),Z2611,Z2611⟩⟩,⟨⟨Z459,(R Z3999 u32 32),Z459,Z459⟩,⟨(R u7 Z1137 7),Z5958,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1893,Z6953,Z1893,Z1893⟩,⟨(R Z2767 u125 125),Z7826,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z574,Z4740,Z574,Z574⟩,⟨Z1363,Z6314,Z1363,Z1363⟩,⟨(R u121 Z2115 121),Z7118,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5233 u60 60),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R Z1579 u15 15) u63 63),(R Z6694 u108 108),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2336,Z7322,Z2336,Z2336⟩,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3718,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5613 u32 32),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z6879 u108 108),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2647,(R Z7614 u108 108),Z2647,Z2647⟩⟩,⟨⟨Z483,Z4211,Z483,Z483⟩,⟨(R u120 Z1223 120),Z6022,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1937,Z6990,Z1937,Z1937⟩,Z2838⟩,⟨⟨Z609,(R Z4824 u60 60),Z609,Z609⟩,⟨Z1397,Z6394,Z1397,Z1397⟩,⟨Z2171,Z7164,Z2171,Z2171⟩,(R u126 Z3208 126)⟩,⟨⟨(R u1 Z814 1),(R Z5314 u32 32),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1654 u128 128),Z6736,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u127 Z2439 127),Z7402,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z885 u20 20),(R Z5406 u60 60),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1715,Z6782,Z1715,Z1715⟩,⟨(R u57 Z2521 57),Z7463,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z3789,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1074 u69 69),(R Z5700 u60 60),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1833,Z6903,Z1833,Z1833⟩,⟨(R u120 Z2698 120),Z7741,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z529,(R Z4435 u32 32),Z529,Z529⟩,⟨(R (R Z1310 u30 30) u58 58),Z6130,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z1971,(R Z7049 u108 108),Z1971,Z1971⟩,(R (R u120 Z2929 120) u128 128)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4939 u32 32),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6506,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2238 u108 108),Z7217,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z5501 u60 60),Z917,Z917⟩,⟨Z1746,Z6816,Z1746,Z1746⟩,⟨(R (R Z2581 u54 54) u58 58),Z7510,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),Z3835,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,(R Z5794 u60 60),Z1114,Z1114⟩,⟨Z1860,Z6932,Z1860,Z1860⟩,⟨(R (R Z2740 u54 54) u61 61),Z7798,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z557,(R Z4615 u60 60),Z557,Z557⟩,⟨Z1338,Z6234,Z1338,Z1338⟩,⟨Z2030,(R Z7078 u108 108),Z2030,Z2030⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z695,Z5015,Z695,Z695⟩,⟨(R u126 Z1539 126),Z6618,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2310,(R Z7268 u108 108),Z2310,Z2310⟩,Z3412⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3677,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1003 84),(R Z5589 u32 32),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1764,Z6856,Z1764,Z1764⟩,⟨Z2618,Z7588,Z2618,Z2618⟩⟩,⟨⟨Z467,(R Z4041 u60 60),Z467,Z467⟩,⟨(R u7 Z1146 7),Z5974,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1903,Z6965,Z1903,Z1903⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7842,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z583,Z4747,Z583,Z583⟩,⟨Z1375,Z6338,Z1375,Z1375⟩,⟨(R u121 Z2123 121),Z7132,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5241 u32 32),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u79 Z1585 79),Z6714,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2345 u125 125),Z7338,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3445⟩⟩,⟨⟨⟨Z269,Z3732,Z269,Z269⟩,⟨(R u84 Z1019 84),(R (R Z5623 u32 32) u60 60),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6886,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2656,Z7626,Z2656,Z2656⟩⟩,⟨⟨Z487,Z4271,Z487,Z487⟩,⟨(R u57 Z1242 57),Z6042,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6997 u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u120 Z2852 120)⟩,⟨⟨(R u79 Z628 79),Z4839,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1423,Z6422,Z1423,Z1423⟩,⟨(R Z2186 u108 108),Z7182,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z843 65),(R Z5338 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1658 u128 128),(R Z6744 u108 108),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u48 Z2459 48),Z7423,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z5346 u32 32),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),Z6754,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 (R u48 Z2464 48) 64),(R Z7440 u108 108),(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z292,Z3741,Z292,Z292⟩,⟨Z1027,(R Z5639 u32 32),Z1027,Z1027⟩,⟨Z1822,Z6891,Z1822,Z1822⟩,⟨Z2662,Z7641,Z2662,Z2662⟩⟩,⟨⟨Z492,Z4299,Z492,Z492⟩,⟨(R u121 Z1271 121),Z6074,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1955,(R Z7012 u108 108),Z1955,Z1955⟩,(R u120 Z2907 120)⟩,⟨⟨(R u79 Z637 79),(R Z4857 u60 60),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1430,Z6446,Z1430,Z1430⟩,⟨Z2196,Z7194,Z2196,Z2196⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R Z5429 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1729,Z6787,Z1729,Z1729⟩,⟨(R u121 Z2542 121),(R Z7475 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3803,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,(R Z5730 u60 60),Z1082,Z1082⟩,⟨Z1838,Z6911,Z1838,Z1838⟩,⟨(R u120 Z2704 120),(R Z7750 u108 108),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z546,(R (R Z4463 u32 32) u60 60),Z546,Z546⟩,⟨Z1315,Z6174,Z1315,Z1315⟩,⟨Z1976,Z7061,Z1976,Z1976⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z682,(R Z4977 u60 60),Z682,Z682⟩,⟨Z1484,Z6550,Z1484,Z1484⟩,⟨Z2244,(R Z7234 u108 108),Z2244,Z2244⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z5513 u32 32),Z943,Z943⟩,⟨Z1753,Z6827,Z1753,Z1753⟩,⟨Z2590,Z7520,Z2590,Z2590⟩⟩,⟨⟨(R u65 Z428 65),Z3854,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1124,Z5828,Z1124,Z1124⟩,⟨(R Z1868 u108 108),Z6937,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2748,Z7810,Z2748,Z2748⟩⟩,⟨⟨Z562,(R Z4687 u60 60),Z562,Z562⟩,⟨Z1347,Z6266,Z1347,Z1347⟩,⟨Z2083,Z7089,Z2083,Z2083⟩,Z3018⟩,⟨⟨Z702,(R Z5049 u60 60),Z702,Z702⟩,⟨(R u126 Z1546 126),Z6642,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7296,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3422⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3707,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1008 84),(R Z5598 u32 32),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1787,Z6864,Z1787,Z1787⟩,⟨Z2626,(R Z7593 u108 108),Z2626,Z2626⟩⟩,⟨⟨Z476,Z4103,Z476,Z476⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z5994,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6975,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u126 (R u120 Z2812 120) 126)⟩,⟨⟨(R Z594 u108 108),(R Z4786 u32 32),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1388,Z6362,Z1388,Z1388⟩,⟨Z2136,Z7147,Z2136,Z2136⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5266 u60 60),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6720,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u126 Z2384 126),Z7364,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,Z5369,Z864,Z864⟩,⟨(R u65 Z1698 65),(R Z6760 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7447,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3776,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1054,(R (R Z5648 u32 32) u60 60),Z1054,Z1054⟩,⟨Z1826,Z6895,Z1826,Z1826⟩,⟨Z2666,Z7662,Z2666,Z2666⟩⟩,⟨⟨(R Z515 u15 15),(R Z4363 u60 60),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1279 121),Z6094,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1961,Z7025,Z1961,Z1961⟩,(R u120 Z2914 120)⟩,⟨⟨(R Z650 u69 69),(R Z4874 u60 60),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u84 Z1435 84),Z6462,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2212,Z7202,Z2212,Z2212⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),(R (R Z5441 u32 32) u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1737,Z6794,Z1737,Z1737⟩,⟨(R u121 Z2550 121),Z7501,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3809,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5748 u60 60),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1847,Z6920,Z1847,Z1847⟩,⟨(R u84 Z2708 84),(R Z7759 u108 108),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z550,Z4535,Z550,Z550⟩,⟨Z1322,Z6194,Z1322,Z1322⟩,⟨(R u7 Z1987 7),Z7070,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z686,(R Z4983 u32 32),Z686,Z686⟩,⟨(R Z1497 u125 125),Z6570,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2251,Z7249,Z2251,Z2251⟩,Z3378⟩⟩,⟨⟨⟨Z87,Z3651,Z87,Z87⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5540 u60 60),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1757,Z6841,Z1757,Z1757⟩,⟨Z2607,(R Z7542 u108 108),Z2607,Z2607⟩⟩,⟨⟨Z452,Z3875,Z452,Z452⟩,⟨Z1128,(R Z5858 u60 60),Z1128,Z1128⟩,⟨Z1879,(R Z6942 u108 108),Z1879,Z1879⟩,⟨Z2761,Z7822,Z2761,Z2761⟩⟩,⟨⟨Z566,Z4734,Z566,Z566⟩,⟨Z1358,Z6298,Z1358,Z1358⟩,⟨(R u57 Z2097 57),Z7107,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5206 u60 60),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z6674 u108 108),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2330,Z7300,Z2330,Z2330⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3713,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5608 u32 32),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1793,(R Z6874 u108 108),Z1793,Z1793⟩,⟨Z2637,(R Z7608 u108 108),Z2637,Z2637⟩⟩,⟨⟨Z480,Z4191,Z480,Z480⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z6010,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨Z1925,Z6980,Z1925,Z1925⟩,(R u126 Z2818 126)⟩,⟨⟨(R Z598 u108 108),(R Z4811 u60 60),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1392,Z6382,Z1392,Z1392⟩,⟨(R (R Z2159 u46 46) u58 58),Z7158,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨Z796,(R Z5301 u60 60),Z796,Z796⟩,⟨Z1637,Z6731,Z1637,Z1637⟩,⟨(R Z2396 u112 112),(R Z7373 u108 108),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,(R Z5388 u60 60),Z881,Z881⟩,⟨(R u65 Z1704 65),Z6771,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2515 57),Z7451,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3783,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5678 u60 60),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1830,Z6899,Z1830,Z1830⟩,⟨(R u120 Z2693 120),Z7675,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z523,Z4407,Z523,Z523⟩,⟨Z1290,Z6118,Z1290,Z1290⟩,⟨Z1966,Z7039,Z1966,Z1966⟩,(R (R u120 Z2925 120) u128 128)⟩,⟨⟨Z657,(R Z4899 u60 60),Z657,Z657⟩,⟨Z1443,Z6486,Z1443,Z1443⟩,⟨Z2233,Z7206,Z2233,Z2233⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,(R Z5479 u60 60),Z908,Z908⟩,⟨Z1741,Z6804,Z1741,Z1741⟩,⟨Z2563,Z7506,Z2563,Z2563⟩⟩,⟨⟨(R u1 Z392 1),Z3825,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1107,(R Z5777 u60 60),Z1107,Z1107⟩,⟨Z1854,Z6925,Z1854,Z1854⟩,⟨(R u84 Z2712 84),(R Z7765 u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z554,Z4571,Z554,Z554⟩,⟨Z1331,(R Z6218 u108 108),Z1331,Z1331⟩,⟨(R u7 Z1995 7),Z7075,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z691,Z4992,Z691,Z691⟩,⟨(R u126 Z1533 126),Z6606,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u48 Z2260 48),Z7255,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3671,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1000 84),(R Z5575 u60 60),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1761,Z6846,Z1761,Z1761⟩,⟨Z2612,(R Z7563 u108 108),Z2612,Z2612⟩⟩,⟨⟨Z460,Z4007,Z460,Z460⟩,⟨(R u7 Z1139 7),Z5962,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1894,(R Z6955 u108 108),Z1894,Z1894⟩,⟨(R Z2769 u125 125),(R Z7827 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z575,Z4741,Z575,Z575⟩,⟨Z1364,Z6318,Z1364,Z1364⟩,⟨(R u121 Z2117 121),(R Z7124 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5236 u32 32),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1580,(R Z6698 u108 108),Z1580,Z1580⟩,⟨Z2339,Z7333,Z2339,Z2339⟩,Z3439⟩⟩,⟨⟨⟨Z247,Z3719,Z247,Z247⟩,⟨(R u84 Z1016 84),(R (R Z5615 u32 32) u60 60),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6883,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2649,Z7621,Z2649,Z2649⟩⟩,⟨⟨Z484,(R Z4247 u60 60),Z484,Z484⟩,⟨(R u120 (R u84 Z1226 84) 120),Z6026,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6993,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2848 u56 56)⟩,⟨⟨(R Z620 u15 15),(R Z4829 u32 32),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R (R Z1419 u20 20) u32 32) u60 60),Z6406,(R (R (R Z1419 u20 20) u32 32) u60 60),(R (R (R Z1419 u20 20) u32 32) u60 60)⟩,⟨Z2180,(R Z7167 u108 108),Z2180,Z2180⟩,(R u126 Z3209 126)⟩,⟨⟨(R u1 Z817 1),Z5317,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1655 u128 128),Z6737,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u79 Z2440 79),(R Z7407 u108 108),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),Z5408,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1720,Z6783,Z1720,Z1720⟩,⟨(R u57 Z2522 57),(R Z7464 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3795,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5703 u60 60),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1834,Z6905,Z1834,Z1834⟩,⟨(R u120 (R u84 Z2699 84) 120),Z7742,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4439 u32 32),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6138,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z1972,Z7051,Z1972,Z1972⟩,(R (R u120 Z2930 120) u128 128)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4946,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6518 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2239 u108 108),(R Z7223 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R Z5504 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1749,Z6817,Z1749,Z1749⟩,⟨(R (R Z2582 u54 54) u58 58),Z7513,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z421 65),Z3837,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1118,(R Z5805 u60 60),Z1118,Z1118⟩,⟨Z1863,Z6933,Z1863,Z1863⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7799 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z558,Z4631,Z558,Z558⟩,⟨Z1339,Z6242,Z1339,Z1339⟩,⟨(R u48 Z2041 48),Z7079,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z696,(R Z5019 u60 60),Z696,Z696⟩,⟨(R u126 Z1541 126),Z6622,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2313,(R Z7274 u108 108),Z2313,Z2313⟩,Z3413⟩⟩,⟨⟨⟨Z163,Z3689,Z163,Z163⟩,⟨(R u84 Z1004 84),(R Z5590 u32 32),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1765,Z6857,Z1765,Z1765⟩,⟨Z2619,Z7589,Z2619,Z2619⟩⟩,⟨⟨Z469,(R Z4043 u60 60),Z469,Z469⟩,⟨(R u7 Z1148 7),Z5978,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1905,(R Z6967 u108 108),Z1905,Z1905⟩,⟨(R u126 Z2803 126),(R Z7844 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z584,(R Z4749 u60 60),Z584,Z584⟩,⟨Z1378,Z6342,Z1378,Z1378⟩,⟨(R u121 Z2125 121),(R Z7133 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5243 u32 32),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u127 Z1586 127),Z6715,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2346 u125 125),Z7340,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3451⟩⟩,⟨⟨⟨Z270,Z3733,Z270,Z270⟩,⟨(R u84 Z1020 84),(R Z5626 u32 32),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1818,Z6887,Z1818,Z1818⟩,⟨Z2657,Z7633,Z2657,Z2657⟩⟩,⟨⟨Z488,Z4275,Z488,Z488⟩,⟨(R u57 Z1248 57),Z6046,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1951,Z6999,Z1951,Z1951⟩,(R u127 (R u120 Z2853 120) 127)⟩,⟨⟨(R u79 Z629 79),Z4840,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u84 Z1425 84),Z6430,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2187,Z7188,Z2187,Z2187⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z845 65),(R Z5340 u32 32),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z6749,Z1659,Z1659⟩,⟨(R u64 (R u48 Z2460 48) 64),Z7424,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34237 ok34237)
