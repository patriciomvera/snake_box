import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s14714 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 101165136658454) (lf 90117) (lf 90117)) (lf 7449468967) (lf 69826572574823) (lf 123154362843232)) (node (lf 1695879) (lf 483381) (lf 3195139) (lf 918833285130829876)) (node (lf 1253401) (lf 14966972619) (lf 3342667) (lf 119854821228608)) (node (lf 53330676293657) (lf 15101304989) (lf 819740903148535836) (lf 7010429357724455305228))) (node (node (node (lf 1597603) (lf 738678304516898848) (lf 1597603) (lf 1597603)) (lf 11215908654132681342992) (lf 2023651) (lf 810733698726395932)) (node (lf 96767761850508) (lf 140200551833759) (lf 3211535) (lf 100063611666486)) (node (lf 50031738740763) (lf 14295916739) (lf 3318163) (lf 1103512760656707606)) (node (lf 8338730055520019054755) (lf 105785658228184424664121374) (lf 100064618348598) (lf 747674508655378444))) (node (node (node (lf 1237127) (lf 91264834388006) (lf 1237127) (lf 1237127)) (lf 101716973740181) (lf 8523800631) (lf 954848888547180572)) (node (lf 1220629) (lf 56630687948871) (lf 3277083) (lf 6845628474)) (node (lf 990879889489084564) (lf 52232641470535) (lf 3391859) (lf 1071939182068416520)) (node (lf 12416508069) (lf 17248821471) (lf 139647037456442) (lf 747678906701889556))) (node (node (lf 112711552835717) (lf 135802505322663) (lf 1720444884563640382) (lf 954857684640153644)) (node (lf 7822122132367603810436) (lf 42336231399437) (lf 3309873) (lf 139646433263674)) (node (lf 10805829783) (lf 1843353) (lf 3441023) (lf 999890383049900040)) (node (lf 3288703013) (lf 13208400242012121219142) (lf 116557293060180) (lf 8191075027137100775446)))) (node (node (node (node (lf 155659) (lf 82468741349398) (lf 155659) (lf 155659)) (lf 12819243183) (lf 13503584176538181550126) (lf 9060679780)) (node (lf 1187857) (lf 532525) (lf 3514795) (lf 98963563167796)) (node (lf 18143619751945) (lf 62128917192781) (lf 3342673) (lf 139646433263680)) (node (lf 1008894837821505688) (lf 1826911) (lf 1008892087498440732) (lf 666609716033650700))) (node (node (node (lf 2483101701) (lf 747685503771656224) (lf 2483101701) (lf 2483101701)) (lf 11879686289) (lf 1859763) (lf 9371765730346996776988)) (node (lf 3422724115) (lf 1144019320927797406) (lf 3326223) (lf 100063611715638)) (node (lf 86871888846994) (lf 14430134419) (lf 3490145) (lf 792714901499052040)) (node (lf 12148056227) (lf 140202833862871) (lf 1008906381149601846) (lf 6493929535256949604372))) (node (node (node (lf 1188959098322862084) (lf 999890383050244134) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1098979476296319124) (lf 17114783927) (lf 85768618377244)) (node (lf 46732801155093) (lf 98531217821735768159698950) (lf 3178789) (lf 112157031759930)) (node (lf 1302559) (lf 12618104419007622332438) (lf 3408249) (lf 101165807435784)) (node (lf 12416589989) (lf 1153045214564941984) (lf 119855827861568) (lf 828747003898052630))) (node (node (lf 253969) (lf 9076653869361651925142) (lf 140204310388959) (lf 94565516656684)) (node (lf 30238650343447) (lf 129756131049612) (lf 3350935) (lf 8053981242)) (node (lf 12819095707) (lf 1558297154224275482) (lf 9060220939) (lf 12348604424)) (node (lf 792728653582860428) (lf 15906463915) (lf 1144030862645379156) (lf 738672807629848598)))) (node (node (node (node (lf 548883) (lf 909809593470238742) (lf 548883) (lf 548883)) (lf 16040452267) (lf 202317723713616) (lf 139647037456504)) (node (lf 3288473609) (lf 368669) (lf 3227913) (lf 1008905279020466228)) (node (lf 1261025489527668744) (lf 1728595) (lf 3490133) (lf 8053981248)) (node (lf 1335331) (lf 53332690034719) (lf 98965106720820) (lf 6124994649384040972300))) (node (node (node (lf 10000375941) (lf 8781397864592202580000) (lf 10000375941) (lf 10000375941)) (lf 3959873587) (lf 2007221) (lf 963856087936090140)) (node (lf 10403094675) (lf 1441187619047604256) (lf 3227927) (lf 1144014369366786102)) (node (lf 18143888236565) (lf 46734814781461) (lf 3506533) (lf 738672804676943880)) (node (lf 99517413499013) (lf 8265145767599913156766) (lf 4295442439) (lf 8191029990041315360788))) (node (node (lf 352267) (lf 34638307680295) (lf 25233924214) (lf 1144000075715313692)) (node (lf 99516339626131) (lf 13758980291) (lf 3227943) (lf 116555078336570)) (node (lf 6375612447) (lf 16577650839) (lf 3506553) (lf 999887084514967560)) (node (lf 90067113590792198824411146) (lf 1859779) (lf 6845628427) (lf 693636811356061718))) (node (node (lf 647215) (lf 12416639157) (lf 1153061708850118878) (lf 954857684640202796)) (node (lf 84022336846697872777953286) (lf 5436465223) (lf 3162439) (lf 112158239719488)) (node (lf 14966841503) (lf 999920078253801626) (lf 9060679691) (lf 5534689831825006821388)) (node (lf 1433647) (lf 15235375275) (lf 117656804704342) (lf 747680006884605974)))) (node (node (node (node (lf 1204359) (lf 747682205236772890) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 974931) (lf 810731500105793560)) (node (lf 5436219409) (lf 69823350956087) (lf 3195149) (lf 100059853570102)) (node (lf 12416393365) (lf 6107619411) (lf 3440987) (lf 119854284439642)) (node (lf 3422871587) (lf 52232909938719) (lf 1008905281637974068) (lf 675616914617319436))) (node (node (node (lf 73735) (lf 1071957877122252832) (lf 73735) (lf 73735)) (lf 12148170915) (lf 8121147479) (lf 85769423634460)) (node (lf 12013723795) (lf 124258908455107) (lf 3408153) (lf 117653516058682)) (node (lf 121506840682651) (lf 186922681532436) (lf 3309935) (lf 855766396733407240)) (node (lf 10847144907794593103878) (lf 53332689952801) (lf 117656804573242) (lf 720657308803399700))) (node (node (lf 95118293082253) (lf 11437512784544503480342) (lf 140753864851676) (lf 819749694476828716)) (node (lf 117110136316053) (lf 981897982156300482) (lf 3162411) (lf 1144031961552699450)) (node (lf 4228112407) (lf 1843415) (lf 3416479) (lf 91264028819464)) (node (lf 11611234467) (lf 195719848542244) (lf 1008918475777507404) (lf 720658408315027478))) (node (node (lf 1433745) (lf 101717040857240) (lf 1148553160883421374) (lf 94565516705836)) (node (lf 7895918115861830975622) (lf 6375989323) (lf 3293511) (lf 116556286296128)) (node (lf 53328528777241) (lf 14832853197) (lf 83571943931928) (lf 6124985642184786214924)) (node (lf 7449485359) (lf 1941709) (lf 1144031961552699403) (lf 8781415873493153955862))))) (node (node (node (node (node (lf 155653) (lf 999900282413105174) (lf 155653) (lf 155653)) (lf 7449600047) (lf 62129856897103) (lf 123154362925152)) (node (lf 1695903) (lf 483373) (lf 3227907) (lf 954862082686664756)) (node (lf 18143619768341) (lf 16040714443) (lf 3211601) (lf 6845923392)) (node (lf 87045020344130017658339344) (lf 14832804045) (lf 85770967138332) (lf 666609715228344332))) (node (node (node (lf 873787397950718084) (lf 6494001599448057430048) (lf 873787397950718084) (lf 873787397950718084)) (lf 11216124826914795126800) (lf 2023635) (lf 810733699129049116)) (node (lf 1204243) (lf 105015575691422) (lf 3244303) (lf 100062269538358)) (node (lf 85231410240267290920763402) (lf 14295916691) (lf 3375457) (lf 1103473178908606496)) (node (lf 1351717) (lf 105785658228184424395685918) (lf 954863185621057590) (lf 8191102043237306908684))) (node (node (node (lf 1368199) (lf 999890383050162214) (lf 1368199) (lf 1368199)) (lf 99517816152213) (lf 7986798647) (lf 963856087936139292)) (node (lf 46730922074131) (lf 12027664488512300269574) (lf 3326235) (lf 7516717114)) (node (lf 990879889489084556) (lf 52232641372183) (lf 3506547) (lf 738678302235164680)) (node (lf 12416589991) (lf 15101321377) (lf 112159246352448) (lf 8191102047635353419796))) (node (node (lf 112711552966797) (lf 135802505322647) (lf 1720444884563509310) (lf 981879282807029804)) (node (lf 7822230218758660702340) (lf 44535388872717) (lf 3195187) (lf 7517028410)) (node (lf 12819112095) (lf 123159665344664) (lf 3506559) (lf 1071947978161569800)) (node (lf 97318390292645) (lf 13208400242012121219110) (lf 116557293076564) (lf 8781370837496880168982)))) (node (node (node (node (lf 286731) (lf 1071939182068793366) (lf 286731) (lf 286731)) (lf 16040468655) (lf 17114718415) (lf 9060679782)) (node (lf 1140957193) (lf 532509) (lf 3383707) (lf 98964100038708)) (node (lf 1261025489527685140) (lf 12396644407632502292496) (lf 3391829) (lf 7517028416)) (node (lf 1008894837821505680) (lf 53332690034775) (lf 94562295316491) (lf 8191020978444014092300))) (node (node (node (lf 4630585349) (lf 7453232291282698944544) (lf 4630585349) (lf 4630585349)) (lf 97318457409680) (lf 1728691) (lf 85766202408988)) (node (lf 1812127763) (lf 4362592305) (lf 3195157) (lf 963870382661222454)) (node (lf 119857237680274) (lf 14698569923) (lf 3514795) (lf 101165002031112)) (node (lf 99517413499043) (lf 140202699612375) (lf 100064618659894) (lf 828744804740546580))) (node (node (node (lf 1188963496839159814) (lf 130849266253892) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 1098977826827436180) (lf 16577650871) (lf 85768752594972)) (node (lf 83417800140907063963435012) (lf 99739700883462732043010058) (lf 3195173) (lf 112157702848570)) (node (lf 2214846491) (lf 12618104422856248573974) (lf 3424633) (lf 87965493886984)) (node (lf 1515685) (lf 6913040483) (lf 123154362794048) (lf 693636810550755350))) (node (node (lf 385041) (lf 9076626847213796245654) (lf 140204310388927) (lf 94566053527596)) (node (lf 47830836387863) (lf 1062970472097464460) (lf 3522881) (lf 139646433427514)) (node (lf 14966579355) (lf 1558295504352788506) (lf 116557292929035) (lf 122058139484168)) (node (lf 1062946280693907620) (lf 16040878283) (lf 981902375571374166) (lf 6494001593950499291158)))) (node (node (node (node (lf 548899) (lf 8191264178321450680342) (lf 548899) (lf 548899)) (lf 12819226791) (lf 202317723713584) (lf 702645108646051864)) (node (lf 5435957257) (lf 1564735) (lf 3260681) (lf 98962757910580)) (node (lf 101715631349911) (lf 5839167571) (lf 3539285) (lf 139646433427520)) (node (lf 2617548835) (lf 69825498701911) (lf 98960341893131) (lf 6272568601973985820684))) (node (node (node (lf 11074183301) (lf 855785095008075808) (lf 11074183301) (lf 11074183301)) (lf 3691405331) (lf 2023543) (lf 1008892084880883740)) (node (lf 12013707411) (lf 4765294659) (lf 3277079) (lf 1144014369366933558)) (node (lf 2214830101) (lf 186922681647172) (lf 3359079) (lf 747680004065902600)) (node (lf 56628003266595) (lf 9371954918370892693662) (lf 9060220986) (lf 6125039689778361270292))) (node (node (lf 614411) (lf 34638307581975) (lf 3080313) (lf 810742494819418156)) (node (lf 117110136283283) (lf 14698520779) (lf 3260711) (lf 116555749425210)) (node (lf 2080595991) (lf 135804653068439) (lf 3539321) (lf 90164651393032)) (node (lf 10994466657705893576714) (lf 1859747) (lf 9060614208) (lf 6125039690877872898070))) (node (node (lf 81605370723245044590002182) (lf 101717107974297) (lf 1153061708850118846) (lf 981879282807078956)) (node (lf 84023517438318590189256710) (lf 6376005711) (lf 3211591) (lf 1144026463994478656)) (node (lf 1318945) (lf 990912328639266970) (lf 810731504870522904) (lf 5682263784414951669772)) (node (lf 3288719403) (lf 130857723248842) (lf 117656804786262) (lf 8191102048734865047574)))) (node (node (node (node (lf 1597575) (lf 8191102050933888303130) (lf 1597575) (lf 1597575)) (lf 35737416622125) (lf 974899) (lf 83567179153432)) (node (lf 10805715085) (lf 69823216705591) (lf 3244301) (lf 100062269489206)) (node (lf 12416458905) (lf 5839151123) (lf 3162463) (lf 134700106678280)) (node (lf 6644097059) (lf 69825364418639) (lf 98962892029959) (lf 7453160222693544607756))) (node (node (node (lf 188423) (lf 87966299488288) (lf 188423) (lf 188423)) (lf 12148170899) (lf 8121147447) (lf 85769960505372)) (node (lf 14161207443) (lf 55531042086981) (lf 3490073) (lf 119852807749690)) (node (lf 86322065875085) (lf 14295916693) (lf 3457393) (lf 82467935666184)) (node (lf 10847144912193109417990) (lf 193520556818512) (lf 9060532282) (lf 720657308937617428))) (node (node (lf 112711552868493) (lf 105015777091751) (lf 2089087) (lf 9371765739143089799212)) (node (lf 99516339626117) (lf 1679437) (lf 3195179) (lf 6845923386)) (node (lf 6375596055) (lf 1761433) (lf 3359103) (lf 91264163037192)) (node (lf 95669055742114) (lf 1603336999258325028) (lf 963886877550231636) (lf 720658408449245206))) (node (node (lf 1695889) (lf 34638576115755) (lf 17249067233) (lf 94566053576748)) (node (lf 7896026202252887867526) (lf 6375989319) (lf 3342663) (lf 1144030862041055296)) (node (lf 53330676293661) (lf 14832853149) (lf 963853892201398296) (lf 6272559594774731063308)) (node (lf 3154468903) (lf 1941677) (lf 1008926172358901850) (lf 792716002487304214))))) (node (node (node (node (node (lf 286725) (lf 1071957876451164182) (lf 286725) (lf 286725)) (lf 11879702699) (lf 62129856897071) (lf 123154362990688)) (node (lf 1695919) (lf 483357) (lf 3318163) (lf 1008905279020417076)) (node (lf 13745439023113) (lf 16040845519) (lf 3244369) (lf 7517012032)) (node (lf 87046201075363972919787536) (lf 14832803997) (lf 85770967187484) (lf 666609715362562060))) (node (node (node (lf 872488965) (lf 828753601639006240) (lf 872488965) (lf 872488965)) (lf 11216124835161333678096) (lf 2023603) (lf 819740897981153308)) (node (lf 1543675923) (lf 139650795946142) (lf 3260687) (lf 100062403756086)) (node (lf 85232590831888008332066826) (lf 14698602707) (lf 3408225) (lf 666609712007053320)) (node (lf 10773132750418740527108) (lf 105785658223678075989245982) (lf 963870384875814966) (lf 5903633724897170210836))) (node (node (node (lf 9739988966106397196292) (lf 1071947978161831974) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 101716973625493) (lf 7986667575) (lf 981870486714056732)) (node (lf 46731190542357) (lf 12027736546106338197510) (lf 3178785) (lf 8053588026)) (node (lf 990878240020267148) (lf 12618104422856248672326) (lf 3252619) (lf 747685501624123400)) (node (lf 1450151) (lf 15101304993) (lf 116557292929088) (lf 855785094202769428))) (node (node (lf 918820095555379332) (lf 7010591510958326464662) (lf 141304358953199) (lf 94564711350316)) (node (lf 7822230220957885309060) (lf 129757137707210) (lf 3359031) (lf 8053899322)) (node (lf 14966595743) (lf 1794139) (lf 83571943604235) (lf 93463186325512)) (node (lf 97318390292621) (lf 13208400238163494748198) (lf 116557293158484) (lf 6125057705276382412822)))) (node (node (node (node (lf 548875) (lf 82468741365782) (lf 548875) (lf 548875)) (lf 11745452199) (lf 139654017433774) (lf 139647037456486)) (node (lf 5435957261) (lf 434221) (lf 3178761) (lf 918833285130879028)) (node (lf 1261021641035644936) (lf 12396716473473078771728) (lf 3424597) (lf 8053899328)) (node (lf 1008894837821472912) (lf 53332690034767) (lf 98965106671668) (lf 8781316788803793485836))) (node (node (node (lf 4630683653) (lf 747685504442744864) (lf 4630683653) (lf 4630683653)) (lf 1466419) (lf 1108019663920054450) (lf 918820090991296540)) (node (lf 5570224147) (lf 35738356162593) (lf 3227925) (lf 9371909859828724056118)) (node (lf 119857371898002) (lf 14698569875) (lf 3391845) (lf 81368424022024)) (node (lf 12148121765) (lf 140202699579599) (lf 100064618807350) (lf 675621312529612820))) (node (node (node (lf 106507) (lf 130849266335814) (lf 106507) (lf 106507)) (lf 1098979476296204436) (lf 25233924214) (lf 85769423683612)) (node (lf 83418980840616371454885892) (lf 12175202411205714526218) (lf 3162407) (lf 112158239719482)) (node (lf 2214846487) (lf 16577716439) (lf 3449251) (lf 87965628104712)) (node (lf 1515697) (lf 6913024067) (lf 9060515904) (lf 693636810684973078))) (node (node (lf 253963) (lf 9076653869361651826838) (lf 140204310257855) (lf 1144008871808286764)) (node (lf 47832447000599) (lf 129757137707148) (lf 3547567) (lf 112157031759936)) (node (lf 12819095703) (lf 122610245001371) (lf 117656804573195) (lf 130854232637448)) (node (lf 1062944631225090188) (lf 16040878251) (lf 1008923973335646294) (lf 828753600967917590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 999881586957221910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16040452263) (lf 1657386792661942320) (lf 702645109048705048)) (node (lf 3288604689) (lf 35738356244535) (lf 3293449) (lf 98963563216948)) (node (lf 10805780631) (lf 6107603027) (lf 3359063) (lf 981896876469731404)) (node (lf 2885984291) (lf 53332690001951) (lf 954862086109429812) (lf 828744804203675660))) (node (node (node (lf 90169886736517) (lf 101165807747104) (lf 90169886736517) (lf 90169886736517)) (lf 92484965266054652776169490) (lf 8523817079) (lf 85768618328092)) (node (lf 14161191059) (lf 5033730115) (lf 3293463) (lf 112155286831162)) (node (lf 88521223397525) (lf 186922681647124) (lf 3457383) (lf 792716001010696200)) (node (lf 56628540137507) (lf 9371950412022486253726) (lf 4295442443) (lf 6493974571253223391252))) (node (node (lf 80999653353768227677749252) (lf 11437260579116744491030) (lf 2105565) (lf 810742495222071340)) (node (lf 99516339658901) (lf 13893198019) (lf 3309863) (lf 116556286296122)) (node (lf 4228112411) (lf 1108007568553951382) (lf 3187075) (lf 792724797103849480)) (node (lf 10994520702000933650442) (lf 55531981545509) (lf 9060679744) (lf 6493974572352735019030))) (node (node (lf 1187975) (lf 12416639129) (lf 1153061708849987774) (lf 94564711399468)) (node (lf 84023517546408279781031942) (lf 7449747535) (lf 3227975) (lf 116555078336576)) (node (lf 35736342749209) (lf 15101305051) (lf 819738704125280280) (lf 5903624713299868942348)) (node (lf 3288719399) (lf 130857723248810) (lf 117656804851798) (lf 8781397859094644441110)))) (node (node (node (node (lf 1335443) (lf 6125057710773940551712) (lf 1335443) (lf 1335443)) (lf 62126769446959) (lf 811091) (lf 774704901707366428)) (node (lf 11879456909) (lf 96111964126363120197550110) (lf 3260685) (lf 100062403706934)) (node (lf 828750302635278484) (lf 14430150867) (lf 3244383) (lf 1103463281961631756)) (node (lf 11476967587) (lf 69825364418591) (lf 98965107032116) (lf 675616915288408076))) (node (node (node (lf 319495) (lf 87966299504672) (lf 319495) (lf 319495)) (lf 12282388627) (lf 8523800679) (lf 1144000075715264540)) (node (lf 12013756563) (lf 11953940561512599404548) (lf 3162395) (lf 123151745286202)) (node (lf 88521223348365) (lf 1098999269653364884) (lf 3482023) (lf 82468069883912)) (node (lf 88859811120685952352403462) (lf 193520556818464) (lf 6845579275) (lf 720657309608706068))) (node (node (lf 95118293049477) (lf 105015777091735) (lf 69826438225983) (lf 94562295431212)) (node (lf 117110136348821) (lf 44535388921925) (lf 3178801) (lf 7517012026)) (node (lf 6375858207) (lf 1843413) (lf 3383707) (lf 909818389160312840)) (node (lf 1417261) (lf 56631493189671) (lf 981901276059746388) (lf 7453205264187376533526))) (node (node (lf 1302663) (lf 34638576050203) (lf 3162371) (lf 1144008871808335916)) (node (lf 7896026205551489900678) (lf 7449731143) (lf 3195211) (lf 1144031961552699456)) (node (lf 35736342700049) (lf 15101305045) (lf 1008889888475185176) (lf 6493920523659648335884)) (node (lf 4228243499) (lf 15906480301) (lf 119855828107354) (lf 792716003158392854))))) (node (node (node (node (node (lf 548869) (lf 909809593067536406) (lf 548869) (lf 548869)) (lf 11879702695) (lf 13503584177088541343790) (lf 1144037459715145824)) (node (lf 927837191354318982) (lf 532533) (lf 3482023) (lf 98962757861428)) (node (lf 18143619768329) (lf 62128917192783) (lf 3293521) (lf 8053882944)) (node (lf 725166411895472272) (lf 14832738461) (lf 963856091224653852) (lf 7453151215494289850380))) (node (node (node (lf 1409359877) (lf 747685503637438496) (lf 1409359877) (lf 1409359877)) (lf 11879702701) (lf 1859795) (lf 819740898383806492)) (node (lf 1812111379) (lf 1144019320927797406) (lf 3293455) (lf 100063074844726)) (node (lf 120407060603027) (lf 14430134467) (lf 3440993) (lf 747678904554258440)) (node (lf 10773348927598900822020) (lf 140202833862875) (lf 981884783385329718) (lf 6124994653782087483412))) (node (node (node (lf 9739988966106397196292) (lf 8191264187117543702566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1098979476296319140) (lf 17114783959) (lf 1008892084880932892)) (node (lf 46730922074117) (lf 12027736550504854511622) (lf 3244321) (lf 139646432968762)) (node (lf 990879889489035404) (lf 12618104422856248672278) (lf 3375481) (lf 792721498568917000)) (node (lf 1515687) (lf 17248821409) (lf 117656804573248) (lf 6125012669280108625942))) (node (node (lf 918828891648401540) (lf 9076653869361651925158) (lf 141304358756543) (lf 94564845568044)) (node (lf 47830433718291) (lf 120960038027404) (lf 3309887) (lf 139646433280058)) (node (lf 10671579287) (lf 52232909840411) (lf 100064618266635) (lf 104465953177608)) (node (lf 130303739125925) (lf 16040960203) (lf 116557293224020) (lf 738672806958759958)))) (node (node (node (node (lf 286739) (lf 999881586957139990) (lf 286739) (lf 286739)) (lf 12819226795) (lf 62129856716849) (lf 9060679792)) (node (lf 2214731785) (lf 434205) (lf 3211529) (lf 954862082686713908)) (node (lf 1261025489527685128) (lf 12396716473473078755344) (lf 3473749) (lf 139646433280064)) (node (lf 1008894837687255184) (lf 69825498701915) (lf 98959939239947) (lf 6051207673089068548108))) (node (node (node (lf 4630814725) (lf 8191102054232423186464) (lf 4630814725) (lf 4630814725)) (lf 3691421747) (lf 2007253) (lf 954848888547131420)) (node (lf 10134659219) (lf 4362477601) (lf 3162391) (lf 1144014369366769718)) (node (lf 1286173) (lf 1744981) (lf 3457381) (lf 999880487445102600)) (node (lf 12148056197) (lf 140202699579551) (lf 1144014369970962486) (lf 675621312663830548))) (node (node (lf 221195) (lf 1499191) (lf 25233924214) (lf 85769960554524)) (node (lf 99516071190675) (lf 12175256455500754599946) (lf 3211559) (lf 1144026463994478650)) (node (lf 4228128799) (lf 14967038103) (lf 3473785) (lf 87966299193352)) (node (lf 101166882275492) (lf 6913024035) (lf 9060532288) (lf 7453178242589612261398))) (node (node (lf 385055) (lf 9076653868811560468630) (lf 140203773386943) (lf 918828887084367916)) (node (lf 47832447049751) (lf 1695823) (lf 3227973) (lf 112157702848576)) (node (lf 14966579351) (lf 999920078253867210) (lf 123154362793995) (lf 130849266253832)) (node (lf 1062946280693858444) (lf 16040681643) (lf 117656804687958) (lf 747680006213517334)))) (node (node (node (node (lf 1106053) (lf 1071939182068891670) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 202317723467824) (lf 810731499703140376)) (node (lf 5436088337) (lf 69823350956091) (lf 3326217) (lf 98964100087860)) (node (lf 12416393367) (lf 5704933443) (lf 3391835) (lf 116555749556308)) (node (lf 2886000675) (lf 52232909938767) (lf 963869285364187188) (lf 675616914483101708))) (node (node (node (lf 1105927) (lf 999900283084193824) (lf 1105927) (lf 1105927)) (lf 12282405043) (lf 8121147495) (lf 85768752545820)) (node (lf 10403111059) (lf 5033746499) (lf 3326231) (lf 116553870213178)) (node (lf 88521223397517) (lf 1531270608053633044) (lf 3285391) (lf 101165136265224)) (node (lf 10846928735012479320070) (lf 1843297) (lf 116557292929082) (lf 828750302298767380))) (node (node (lf 81000833945388945089052676) (lf 11437512784544503578662) (lf 1941725) (lf 819749694074175532)) (node (lf 99516071190661) (lf 14698504387) (lf 3326247) (lf 1144030862041055290)) (node (lf 6375596059) (lf 1761493) (lf 3219847) (lf 101166210138120)) (node (lf 11745468587) (lf 195719848542276) (lf 139647037456448) (lf 828750302432985110))) (node (node (lf 1302673) (lf 12416622745) (lf 1153061708313116862) (lf 94564845617196)) (node (lf 6715326495144419672198) (lf 5302214727) (lf 3260743) (lf 116555749425216)) (node (lf 35736342732825) (lf 14832853205) (lf 83571943882776) (lf 6051198665889813790732)) (node (lf 4228259887) (lf 129757540335786) (lf 1144031962157006934) (lf 765694404723032086)))) (node (node (node (node (lf 1597587) (lf 738678304382681120) (lf 1597587) (lf 1597587)) (lf 62126769446957) (lf 1666396739890462770) (lf 774704902110019612)) (node (lf 11879587985) (lf 96114251527134608588390430) (lf 3162383) (lf 100063074795574)) (node (lf 1269787) (lf 14698586323) (lf 3277151) (lf 1103475377260806166)) (node (lf 11476983971) (lf 105784551419033653416149022) (lf 100064618299446) (lf 8781325796003048243212))) (node (node (node (lf 581639) (lf 909818389160575014) (lf 581639) (lf 581639)) (lf 1482805) (lf 8523800663) (lf 918820090991345692)) (node (lf 14161240211) (lf 56630687883331) (lf 3195163) (lf 6711410746)) (node (lf 121506840682637) (lf 1761367) (lf 3359091) (lf 999881586956746760)) (node (lf 819750800901554310) (lf 193520556703776) (lf 9060679738) (lf 8191075026037589147668))) (node (node (lf 112710479093893) (lf 101717107859607) (lf 1720444884563640414) (lf 918828887084318764)) (node (lf 117110136283269) (lf 44535388921869) (lf 3211569) (lf 8053882938)) (node (lf 10805829787) (lf 1745049) (lf 3408255) (lf 91264834125832)) (node (lf 26941055131685) (lf 61029808136231) (lf 1008922873824018516) (lf 720658409120333846))) (node (node (lf 1433735) (lf 532539) (lf 3187075) (lf 98960341942324)) (node (lf 7896026205551422750854) (lf 7449862223) (lf 3244363) (lf 119854284357696)) (node (lf 53328528744465) (lf 15101305037) (lf 1143997877296545816) (lf 828743704692031500)) (node (lf 4228243495) (lf 1957999) (lf 123154362826848) (lf 855785094336987158))))))
set_option maxRecDepth 524288 in
private def p14714 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x239e0b188aa91cb104c471c4870a9d106e46082c284b3026c3c4425584aa106c12c42c787be0b1a019c03301c523861db830a91bf0294055877291bb120424744db82c6021a079c03b01e507460f9822109b6074246dc167016e03fa46cc169041e0a8a317c62f05161ada46bc3cb07b12356189833491a706b412348d188c614b41eb841d0665233e18f833c8ba3112c1aa4519889609a21bcc37905a60dba286c04f00a60dac18a850d0a3116f62a484508a4f174413f85bc8833149429384630a160cd420c8450919b06041df48cb81ba092a1b5c31506d523262238478918f00f427c889b10f6227400581b8918b026c0434877858a21dc02448c38122012214ec1f7055a129c273829c918321dc02342eb87fa0baa022c2ad029e011245fc34f01fd224e1e9889290ff13ec16144ab80a207f425544d380a207f413e84d28a77064c29d887f036d22f611b8246917701040b680869173111c23d83a908e9126e01282e3008e126c02b48b782de03da0c3c113030d0fde1fc83f6915f05c4151485d87061162091c27d02aa048a072c17110b902ce07080e50166091a452c2b30585223e182888e90bb085c42e488f88de223a451c24f054522662468048912b0d0c07a488f842e1032233c46708b121be12e82a28abb0a8c10b84708aaf0acc162455582da02bc07b454588de085c153454382ae13b2136c47b088e0ea4238426584ca1094136453f91320b1229ec491009114e601e886e890b00f4242447f807e11fa27ec05309f914de0ff88a48263029c0984535829a22ba299c14d112913560a684d48a570bc4451404980720122023c039008d048e0278122836f00f40db41d380a2074a092c04f02490b1601f82c480ab013402a42cd80a60b32161c03f05850b2601f82c8858f00fc16341bd807a06f20ddc03d037503d601d80f481e300ec07842cb80a60b2a02bc04d00ad075602881d4859f014c16740158a8a0052256c545095913b62aa888e88fb155423e44eb89da13aa294c52b0a51144629585108a5f14f429a45218a7a14ba241c55d090514262ae853289d313a4284451f8a4214e2271c5370a3d08d62ab82348903155c24044cb8aae132a20fc543083d120e29f841e846b138c11a401589060052240c481002911f623e8014808b023c01c804489eb00f427a424b8862092a0dfc043037d03de02080f681fb010407e40ff808203fa07dc04101f503e602080f8867b10bc19e424988620922126c4310499091e2188246833f010c0cf48b588f61162459c4c7030515360208161022603da022c54d0089224e1e8802289b7224c26d48b187860622273c52109cd14062748500897b155425e48af814a040c07844d389a607520dcc03d03711296141862a80e7129403948ad8c4a0a6431548ab86b20632454c229010d2246028888a90ef13c424644fd856e0b3a242c48500e513d60fd88768947155c27e40f380e62244079449f80e6127c25185550a8a123427a8047000e0b0a2acc073093e128c2aa8545091a13d42ac82c2914b055402788a4914f094c25748a58156094c44548a380720b12450c039000e011a254c4a900e521e601c8878912b00e408380f2911f127c039487980e6127c2aa848d009121be43c81b88ab3001c02445418ab2150420f453b807221ba025c53b0095220601c804a90df00a402244d5820e023c0fa84ae896b00e40158046895f00e425a852109aa06dc0078005095d12d601c8495096a2252242c485037513be2a284ee89f713a427d44a1894201ca255c27d00e622040914131804e00e40478131008e12ac065454d911e060a24dc4910935074602881d08a970c5443943bd90c60ef228bc5590a2d142e2a6854a894f129c03944638ab2142a21fc43f0726118a2adc55d0ab621ba255c4ab0aae123a44fc04102da097407b44d380e6134c26d44d98aaa1362268c54509a1223e26384918a8a1242445c03b00e6224407a44998aae1262266c55709b5121644784d088ff133426a847f090a123427c888a913b128c039488b9116012244dc54509e9226626a852109f1225e1e1818c912b011400180f09127155c26f488d911a01ca258c54509612246258888f8a8a128a446c4a510be03c2270c48509c1222e00382c49113011429dc0730a761232260c5370981221e10782a490ff21fc26648858aaa133225fc557097d220e03b8079054913c62aa84f0910312fc269c557094112ce259853709a512be0788045095e21fe2aa848c90fb155c255487b890a135243cc4d500e612142534877832e06da43ac0b702591376110807309ba14ee2aa849e890f121c29d4855886a2152439c3350913144422884890aa1122e245855a90e305e41de486f886a118a33ac4310ce9122e245854708a119d611b82488ccb199413f867490db10d4228486b83020ef2286c50d06691106220846289cb1574272450d8a9a143225dc489097514562ae8514888b1114076834690d3083c0ed486787f20de416982e490cb0eec431c54b0a9a149a430c3130665217e29b84b290bb0c14043485b82ca0ec228dc5550a35063e03a807d031506260c78077031121661c3845890af113c1ec85490a5b15642964855889e11842a388538aba156a428c43908a1213e21d84508c73213c13f828b0c71213e32682850d85067e0cf820d037d) (q (ReplayFast.packedGroup 6 0x181421c844d0a92153c2a3852d090e1454117835f0bbe0c4c495834705f608cc30186010bfe0f741ef88d707ae104401488dc84671814020873704ea09dc0e585a90b321cc439d85ff07aa253a117c605087211342a984eb0aa212ec2a4852d08ae01042be841d0c0206d41a483dd057e10541168251045e08cc2cc85cb0ade1cdc08681cb12b915be2b780371132023e048808f056110563008349057e115c1ef83dd083a06d419f83630afa181421c844d0aa212ec2a784870a9214b42a0831106360c642fd837712fe20044798091082a180a479c56f006e2262400c56f006e200444cc89908fe00ac1ed85fe913300a4479889892ff0434060833c9003024c04b810e883b18042d48605087211342a3845712fe0d241ee841d130e010c020826b045a120a20ec45706920f7c02180410682261c1328803111e20121a4c605087211342a385150a9e14bc02088010692073420e87fb101a180c20783e092ff16a430284570892181c4bf898784e214fa4bfc0430082200413283df12fd260e17d83a088af010c02084570fd9237615d84fe88af115c446c2770a7f172c143859888af01040218733067e15f41b187ed08ae042448787d288af010c020857d00fa01d43d384570b3203742e5818d0b1205dc3e9447f91ba012222bc2870b95106e1a1800284af08c414a8256867710bc216833b04950bae03182ea85d300ec446429d829e0a72173c2e908ae0b9a008c3df0a7e14f2001c10708fe217c29980110006106a1bac47b06ea260a4c2c20b11d5260e1d383c884df09a40e0826e8e6b042408187348d671acc389465384fe194a4c0c299052e195a4bfc29310a925f613f866c92d7059c05b80f680ef01dc4b54877868621da359c6eb052a1aca480c237120125de14182890d8d1a86350897692f703440114979847208ec0114919807a24624b8c97112a925de362829b0d5125d606e824c92e70354126449f807e127a350c299052e1a82041c07b010606324b8c16502810bae1c382ea86f70dec1b744d3832e134a4b7c1a3039d25b64b3824692d701ec1da496987be09524b3c1a9035e008a4afc95f0495253e21d894e92cb118c46a49638346092a193c3271291258619382b892bf03042a5495d8182092a222c319071611124adc21f082525664a988e312052196432845092af10d421d84370d6125560a08145013606324a9c401082125461de8450929f08bc48b494d85762342298c94d0a611426284854690af0f2c21b8856929b144419c494b857621824a4c44708591a0e14086828d231a1413f8690928f0c9c01149458192152a2b0c38705d9142e21e850b0ac1218e200885488bf1524229443d887a100422f468f818a152a245c31309151a0e14386c48c571a0c13f868e8c47218c229448989122352245c43910e510fe21a848b087d142e285886c88c31004230462182be021a147c28f0c4108a611481ee851f0a1c14782810c55188631086229287057c0c54621851609fc31046238c460a1433f44ff812613fa45fc16f117d12ae0aa84aa89a705542694921887a248223fc09308fd24ae21c892a928300a447742c785fa0b1a26dc20909b523d60b288f48937023424d493f85ee13f2098c109026124f61e3890e92270e1c4894441853211022a2c1710a8914d601d8534828703540a141b987be06e249dc309077524e614382810b69127e24f8001001a106a49bc4ed001a0b0a320c42b04d506e63db81b88c330a0413f86188c5f18bc13f82850c81190e13f82850c8524ae189834890df064c0ff81b6841f10d4495416982d2083c4374935816e227a499c3f907a20b441f941a7832606dc0d384cb099d241621b83cb120a113a29ec3df0a79051e1c3814692630e0c19e492f826e01921bfc37f116924b618a83329257122c22f4929849e2362493c5c70e370a2c2c3427984f2072c12541198032005c218842f0e360464071492584a61352491c24f0909248620083e0923f0104213842106a92476200829908c1246e03f807d08f60a9a48cc09103ea13b4079848d0006011a2adc55b10d9137e26584de8ea7072c3a9419b833606642414917889a120c2a3485988622162453c1ff114d243e03e8075121d245608287ba85a70b4c1f9491387fa018c1764911863e0ec2487c11b031923c615b82ca90ef054c478483780fa01d4080818d0e551ede009800510ed1cae020872a8f57123427882c28e571eac3db872b0082040c39b47b780821d243d5c7b7020e04243d547b78f6e04143eb44b3837a12cc07a473f820e20da397c0410e7e1d44081872e921b01fc03e804300820a94132490b850e1712484c0ed0b55228602088010ed2041c41a44938086010411b826a88ff124c27b88a1058506e623f81b88343109c21581a08a7b08040dc44ff861614f428244ef89de13fa483c4c5030524162a4852d07ad240e21b844c9203112c216427387020f220a1c2730ce900c622b8143028200c403348ff8476034c12548fd835a093247dc515068d1e5e06288d485c30b843ce82dd0f2d0b8616f82e11011107e20f8511066523e614d885491ef0c5419a48f587860eca479c03d032611f2478c0ab01e523be0c981a491db05a40944461887a118226dc09f09b523ae04f8165010d078e10281e3033b06740ed455b8ab6151a474c31506d1) (ReplayFast.packedGroup 6 0xf40a4871d059e0d941a9842d07da08f21a9c46906a60ed2194c15f02de02dc3b9804f00d6055407a8779007a1efc25485010f160ca43c3836706a30b3c15b878486531dcc152c03d07de08f6269877a83e30bc43c4415f82be05be0b3878882bf1e3405b877302aa03d43bc803d009e01ac41b889d1136057c19f878507be14e4164415f816e1dcc027806b02aa03d43bc803d106e129c28f815f0f1621d422e806b0811057e41b878501ea1de41ef803d016e1dcc027806b02aa2274248889b03e205bc080815f0e4907c607a877907be02dc3b9804f00d6055449140f58d6603d20e2c725029707140a540f5803a06fa038c8eb029501ae00e81f100d601c40df40f18292163407880f50f160cfc1d983c310661dd2038c06b10061df40fb86b080d71de40fa877d029207c4152872503fe1e0400c84db0eea1e240fd877b04021e34038806b0e3a0a8c443823d08de0ca43c580bb0ee2106c3c242a58ef207fc3c081f102920a94100840b0f190ca623583ed085907ce0f882f302921c7449a825d113e1dcc07e80b906520cfc1a88785085a07cc3c383670b3213dc27183a508b60aa20f9c1f30efa0fac3c6820103861de20f9c1f903e622320b3c0930e4905260a4878482cb0144029877b02c30fbc3c3415f808e001c16241498f12057c3b881610eea025c17881670ee6013c0a481130ef205b43c081ff0e4a21e40b1c02b0f05057e3c482f102261de40a4815f0eea025c0b183430f1605c40b587810ee6237c0ff8253009e20cc17441638f12057c3ba82f1012e000e001872482bf1e2417881130ef2057c0b281630e4a1dcc3c5878101260d0c29b489581221c92446c77b07de1e32358c6b10f0121d61ef8784906f0bf43c24833820e1c92401c1c30efd200604988788fc323d4050411b820203c40a6811b0ee909d613a877e896707143be41bd839a1dfa007c1590076094c259889d1116134400781bc8967002400584b28f8b084c35187788f7f1e2417887848f630404083876b81ee1dc207fc33f068603fa39fc77f03821dda39ac12f025107f602881fd1139045e08b877e84bf1dfc12f87708dfb096439280290db103fe07f87708db3024c02446b384be1dfa358c25b0efd1abe3bd88d90ee51a8e27087248d430f7c17e889b09a20b1433fc0130a79138604c82010371125623788f4844b220439242238292088c3c0815502b21dcc3b8836d10e9088e0a481c788de0a920b4c0110efd052e3be81f9013206e43bc814b03821dfa0a5c77d03f2103c04c87770052012424a84e104460a241124113838e1dfa008c14900221dd42a68113016e03f43b981550f02239c03c82a2802305240a58151029e1dcc3c5878100221de410982a28023236c0b4877b0f0a25ac392833f020200442a2878c802300441638007118119ee29e87848cd719ec13f866a8a130a3414182890cfd0f96481850907c9180630086e7052a1ac234ec6af0e120a54370469b8d361a8c14d86be8d370a6414b869a8cdb180414c82970d39196e4c0865b052a19b2330c6a10d650f961e583e48c3309fc330428d850e0a34140865c8c2f186430d82870c2d1ab636c86ad052a1bf2398c309077d031618a80c506691cbe13886748e530e0445a46a59066041c3ff468f820a1f12326c1ad12e50276326865108c2192a032c1ed013a0192303c1ad03d516f61b6885a896b024c25a42a1854203e2277c8d10b79137e1828984859b111c1d784748443088426f81a4857b0a2402a42b5856a0b3427782bc8c0b0e1419e460384e222f2300c70f0d820a6c35241b985fa06e2045c08b009100460cb82fd0021100e20184168b130adc17b82c482df05bc07e41d18b121cd43944195832a077c0e845ff92aa05840a045fb801a14e600985388bdb0bfc17a83ba88130bfc20440cf92f2008c06782488bbf0a6442a45d9880223e22e5c09905e6137209fc13f08b116a609b815f02520064462459985ee0adc161458d82b622522c4c109020e1ea22bec21912dd113622685908adf0104397856f0f7e041c3d8456f820a04243f0453f84fe16fa22bc457082b10542c84457850e113613f858c8637029418d83468897171c14c85a48843200c39f876a883b0a1c20ac2810b6502b605680a506690eae2a8890284670f7c107422f8a7e172c30286030c0210dc227854710a608cc11785ed07aa16a448e860706ae177c1b485fb062a18143008437089e1524231822f0bda0d6c19a857d018220da1b4c44700820c9420a4233845e17b41ea85a90c0a18043018437089e172c2a388530466111c48e8606846718143018601086e113c2a388530a92145c23182770afa08bc2f6804106ae177c1198355071210f430383ab0bf60c54496854b0d1e0da40608589023e25c41c385d9057617fa119c22f0bda0f542d486050466180421b842b064a257c2fd43d588960f5220ac3ab06a908ce0d186010c0a08cc427422f845e1802201c8e3089d0f5613884928693010c0208429084209aa117c22f0b5214fc128c07f00fa010c0208271046e09941358449054908be11780ed0afa2234128822f01da15f430284390086073c10c86050086113c2a4854f0a5a121c30185ff11ae104c4828417080600bc1af85df057613fc3ab83df0ed1094630284390346113c119c5490a5a235c2ff422f88ae))) (q (ReplayFast.packedGroup 6 0x1ec3bc407380e21de43c2807300a21dec108878d00f70f7c293407380e21de40088771007601ac44e84d100e61e3410884f50ef501ce3c2806b07be06ea038c00d0f1601c4106877b00a201ac103877d112a00443b8803b04261e040ac84a90a0201ec27684c5094e139c44e84b1010a028c0a480730eea0ab405f85330e4902fe0ac833f07620ed41db845b030a03b414f407b80ee1dcc3c2836506da24fc3c3407380e208343bd805100d6081c3be889500221dc401d82130f0205642548501010a00343c580770ee61e14039833f078603f442d878706ca24fa039c071040e1df444a80110ee2084c3c08159041a1dec0288079001a1e2c03580a3029203cc080889680e300343c580110ee201ac051801d029205bc03880730f1a05940df824f111605640e3878080e71e24392814b0f0901c63c4878500e207143c6407180221dc403880eb01da00343c5816f00ee1dcc05e8785007601ac0518019003a05240b28305037e13b40398087091a217c078846f089209bc134877703861bf405040718e4a00443b8833f0f1200343c5816f00d6028c00e80e5017e05340ac87750f0201c403d800d0f160f0c00e8149037e09d40c64071867e1e14090878d003201c2090c305092903f618085bc81cb00343c580770ee6007c0a4805300021e1c023830106da0b6424b83b105b613a447040bf85d2093c0df400d801a02fc127801d01ca1de410981be817f03943bc800d042600443b8815b0f0a0d0c03b8773017e02f403580a3003a1c740b7888b00a2014c3bd8787037e0fc4130842c801b05bc3c0800d0f0a028c008877101fa163425880e50ef2056c1a180770ee602f401d806b003a222c0fe877b041a05940df878d04d21464224845d0bf1003607e8785014600443b8858d096e13ec072877902b60d0c03581c30efa0b0c44a800d111503f6072877900221dc40ad824f10061df43bf889503821c943bb802901f903960b780110ee2056c3c2834300d603941ef878d02ca00443b8806b02b61dfc3c2834300ee1dcc05e80a301e6222c080824f04f1039646385fb059101de03b81570f1a044c3bc80110ee2054c027878500d6028c00c8149041605bc0728087013e1c943ba8789020e0bc443b82e90f16093c09040e582ae1e34008877102a6013c3c2803b00d60bbc181830509521e1c3c584fb056e0d0c16140778efa00443b881130ef201dc1298781049e057c0aa40778efa057c08987790f0a00443b88019029201dc17782f1010e096439284d50ee901de3be80770f0222540ab878d00221dc40a9804f0f0a01ac051801911160cfc1a1878b060a039423787e080ef057c44a81570f1a044c3bc80110ee2054c0278785007601ac00c8149030e128425385370246128c273833f06861dec3c5823d010e0fbc3c382b7059e0d9403b83b108b60f0c14f82ad0ee9061e3c280110ee200640a482ef05e2021c12c8725124a1dd20afc89502ae1e34089877900221dc43c2821704221e043bd825303e2048a0abc16f0f0a0bf4089877907be00443b88153009e00ec03584a7095221ec27d81570a7a1c940098005059203b444441578f0a0bf4008877102a601ac02781130ef20f7c24241238f0a00443b8804f02a6028c035888b06861e2c17481010076128425f812304fa04bc14e88b10ee905560a482a28243094c2a2878081fb01ac0cf877b00a221e205cc0b9009103d646180b9800a06da05bc8030ef101a612981b680230044034878d04161df410a8779016e1dcc10b878104221dec13e8197112a01ac39280b90202220424684d903a902e600880690f1a08543bc80b904221dec03c820b0efa085c3c084f50efe093c05b877304fa22540a480fd03961ddc0f481df032a196c15688b9031a1dd205cc01100d21e3410a8779016e1dcc10b878104221dec13e819700d60ca2034c0b9099e0044034877d040e1de4102877b032e19ea05cc0b70ee60044034877d04121e04102877b04fa081c3bc819700d60a92034c78500d21de43928039016e1dcc00882130f0208343bd827d112a01e4051814905fa12ac09780b9055a1dd40c3877e817322540ca873e80d320dc44a8069007a02dc3b9804f00d62274350878480d3004403c80b70ee601ac00c806902ae05543c5878101ca084c3c687250ef206e43c2401181721e3400c81490022021c07a877900d61e1404480bb83721c9205cc01902920044043808902be1e0407a8779007a02dc3b9804f017602e4035871d05f20b143c382630f7e10b41f682a90ef6093c0cb84f5099e134426684a3113a0754090835084c70be40a4815f04c61e02162c3eb058a10b217cc01902920044043808902be1e0407a8779007a02dc3b9804f017602e4035871d08d611bc216878b02ae0fac3c382f906ce12a42808350858b11ac131c263055100460b7815f0f020b143bf825d00210b1617780f50ef200f405b8773009e01ac253889d095221ec44d8501047a1e343c283df0cfe0bbc162423d85de0c1418187850f160d4c3c3415f81ea1de401e80b70ee6013c035815502be05bc11e82ef060a0c0c25487850f161e1c280835386ce13f2194c4cf054b13340ea423d82be05bc05b877301ea1de43df823d054a1e1a11ec15f06521e140b780b70ee6013c035815501ea1de401e80b901761efc2548501056e) (q (ReplayFast.packedGroup 6 0x13ba072c62310e100ee10e8405082500560a682b3005a131c262889b09620054276803b0a6a06d41e7840507c502fe076804481770ef442840b9862610e422889510a92151c2a884630a2a14a446a8861068e0c6c1dd802d029a040c0658097095a22ca05bc8e5089d02d628883aa81431a943b3409f90722014083876c811b112413382a104d5022641287ed020e1d5a042c1a310ad01ee03d861f04fe187203dc289094901e6094812b02d60dba03bc2e1100d00ce122803280e7157423a40718db20bc43d5406f816a251a035c3fb0455015e1fc82d2804300840ed8211126501461848410809725e4125404785760f5a022c453021612ec2a84039835a180a009c3fd03dd00460b883b2801b0bcc04682df06ce049426184c10a021274165800700ad000e001800d0ef200443c081f70965004600680110ef100363bf800303ea07343be40038f7e000c3bc800d0023004403c81490efe096c15140038292000c3bb8193002201e40068013091a221445181b68027000c3bb8725005201aa001c0130ee200443928045020e1dd412c8003091a01ca001c00d0e4a004c3b88045020e1dd400880890072000c38e8885008e13b403d815302b606dc27a87730f1606443bd88ed10d204e40f384671105011e028804f00161dec3b98929036d0116023877d001a004c3b8801100f21c940a4804b008a056c0a6878b0eea09643c284e1038e1e32022c0450021012e0098771002202243928051009e01b43bd8773125212ba023c00d00261dc400880890e4a027c3ba814d095e093c0238051009e1aba023c0130ee2004404f8775029a011604487250072012a006c0130ee2004404487250f020564022877d013e1dd4083800d0966011603880130ee21e040ac872500720044044804509da12343c1872500560044044872500060524051804704b201da022c0130ee21e040ac801101121c94022877504b2044c3bc825300dd0116392804f0ee600040098771000605240838735008901c603881130ef101ae035801080e7028c3c1407180261dc43c081590022022439288a7049e004c3b8878102b200440448725020e1dd412c806f8f0600ac0518879091a002c44281b68027004404487250072000c0a48085067e004c04f8775014213c43df806f0f6201cc3bf877904ba1e043c2814f03fe24da037c0b70ef202844428071049e13d43bd851b0022004c04f87750f12021419f80890e4a078c3bb853b10de1efc03782010f021e34441846f08b61e2c1dc83a2816f1acc038c013016e1e1405084f10022004c04f87750f12021419f80890e4a000c17882c70b321e343c383ef0ef607ec24f815100e1028600980b7091a0044009809f0eea1e24042833f01121c941a787850f160bc40a88881017204040ff877f03e61e02009c785010a0cfc05f848d09e21df405d877903ea004444280030f12028417882c3002606dc127854d0efd02fe39280110112058c02440b980220224392803901721e2205dc0030292045c35980f68173156400086d8810b000c0a48084802300443c240a380561b62042c11701f101ee127800302920404074876a80231e2403d81130ef207d439288950292138400882f10f1a02143bd8211010e01043b880a3000a014c0b04005807213b444e88790ab212342688005110203b40db40a382b202e43c0408582261de4392807b09c21e3400880850f02085c05180b911761dc205cc15b111e1e2a051c1130ef2065c02882f10e4a01ec0fa88950072000c0a484ed113a156424684d1067e22040db810101da028a042c1130ef2065c02882f10e4a01ec0fa88950072000c0a4808509da22742ac848d09a20cfc44081b70202094c051c0f90ee10216178872500f6044c3bc81f5112a000c0a481590ee202140db84d7110a12344618881000e040407c833f10fd02160ac877100f62254127816880f706f43be40778f621dd201dc2f10aad00463c2877903ea00fc0b382ef00060524351878d06060c143c3878b00a60adc00884a709da227443d848d11360b0c07f824f01c90046001814902a2056c3ba877100221c942cc84f909f621ec24b88810172040401d4073820e097a038c8bf0f1501ae04480488077093c07b40118006052419f811501f1003e1fd81ee801b229c3bc40038f0a07c43c4816f00e61e140088771001a000c3ba400d80ee1e340b2800d0f1605bc03980710ef21e140088771007601ac00c84df0e4a1df42ac800f09f213ec43d849701ea03a4440400f8f0a01dc3c6800d0f161c94008877100d600ec039800f02de05942ac859904461e1a03bc78500e21de40b7806b0175003e03980710ef21e14008877100d605bc03b878d07be003c3c082090efa1f143c4407780e601c43bc80110ee201ac051821704221e043bd815904a62242039c16f0f0a00443b8833f00e21de4006878b00ee1dcc051801900e605340ac80ef0eea1e041e181210e4a03f43c6878707be0adc03d878909c214ac3be84f711d6217c041811b0efd01ee1e18079010a216c093894280e701cc0b2807b0f1901ce008877100e603b401d806b113a1244112407381e21e04006878b00e602fc3c6830508de1032078c0110ee201c43bc803b00d6094c05f878d02ca227424884d101cb02e439240bf80e21de43c2806b07be121403dc78500e2) (ReplayFast.packedGroup 6 0x1524231807301ca0dec15183e708ed039646a85ea80e701f42118072815b0e2404780c50e56030402080e5015a111c1aa8311066a14442a8845281cb010c02080ef0ba102b6062801500820d6411781810e92023c39580c108320efc04987d702b60cfc45082fb0086022403f807d054e02840ff82530ace114c445854908c602b2047c0c50e56030402088a10086022400884310202005403f807d0bce0394121811f045e0d8c0c087d70e9205041c482fb02b6247c04780f3129216b415382530141023e2b8804300820c4407783350b5a144c12984eb0562023c002c1f50009050639580c100821084435834d0a4a148c249846310a616b447b84410bfa0da4308411f818a0d642fa80e5034600442f3872b0182235428785210c12235c30540e5818a005403f807d008222f42d682a30b7e0a5405040c5820201f403a818d01ca03141ac85f4818b004407285e7018a03040218041023e03b42d6826509260a4c224860b0c22050428888d48283158c230860e823f05cc08589650971039606280c102e60054072811f026710ec22885510976042c076812d84fe16e208fc07d00ea040445540e580fa01d4080818d06b20314060801101ca124c224890c81cb05942d284890b45031603e80750202063400a867504920f0c1e38359084a01cc062827f0b3d031600a807d00fe0a8c062815901da0a6435640c5808209fc3ff82990b810046080807d00ea00441ae818c80230054040807d0086010439588a106ae0d7406e822f03021f5c00885f501da0d0c2d6842104ca124c23683b28023010411781810fae22840218081018a039413284930892004421083430e3503960b284510aa214a42d28581068621c2062c0ed0e3502e61ef8854812f0374302842b0491011614c80a0802b174c00a807f00fa01d402185cf08ae17542e684370796240c42b804503460ffc20081cf04a2175c10c822b00d60a8c20188d3084a10a423c847307ea11541e081e505da08bc18485c2812b11242494045808615242a7852d090e0f642be8412802b174c05c85d7008a02542ea801506d20ea42e4822f06b60d5c22985790b8a15242a880e508c6145c294858511ee23a449d80c1023e170c1c38970802b02e42eb85d50b8e10e422785510a52151c28a8095008a03141d38015063e0ddc11780970af2115c438814e818b171c21c808100fa17241d8831906c20d741a385790b8a25142a580ed0b22030439785a0812b01142ea80c5012a171a062c33f008a10e442885470aa2145429480c5045e0d841ae85790b8a0c4c1a380ed0b4209c420a40c5808a0edc48780c5025309dc22b40c58af204b422b8871028215ba04bc35f002b08bc2ea85c70872113c2a385150a9e14bc2a484630ad200dc2e28363062621cc4a88861020221941a383450636053404b8307002a04cc0c140958172175c1b485c906b60d6448783570af2114c2b785c50a92030409440458baa173c1c480b90bae10dc227854709ca145402283ff012a08bc23d826d08e211dc2e38449052616841b0835d0af21714076896912550256022840505fe0ffc21b844f0aa214a42a4846307120314080835b0b8e0e2c1ca85c9012a015e02b842706f1025622785510a5215a401b85c30e620c24201809509da13140b48182818b0edc1c48579018a171c22b838b0b9204b41bb831f06f2170c3988179029f0cf40a0c0dd0b0904b61db8362818b01f403a818d025a15e2022c437089e153c24385490a2e118c29683890172175c03e8041008a171c223836906ae0d6c1aa85c906b217142bc842b125a23dc0628945045e030401685850b2201441c685c304960e1c0d1895511ae047c15a836a808b10dc227854f090e14bc2a484630712050411783610af201141a183e107961732022c04506ba1712022c0b90bae11ec3cb8585008a170c4a585cc808b0e041fc83c910b205cc2c880c900890506028838b0b86219c2e4412d8172175c03e8019088e0da41ab84710b92171422a88f7018a03042c2812d028102e602085d3029e08bc05c85c70baa059c1c4838f0b920c942e885a10b9e17642d9416782ce174a05cc5d5017216140b4c2850b65053e0a783590b8d053e2e985d5086a11442a38853029e174c2ea85690b9e0e6c1ce845b010201fc02180410802218c206816b06861fd43a081ff101605a440b416b808621143b781ff109621340b4c02b1001059e2ea843508a2151c429814f887a173a05cc22f025e116c040807d067e0e4c22b83b3047e02e42e280dd10a215442948393041e10fc101812f0ad200dc0b380bb0bda025c0b9814f09da15bc4834167886a21941c983570b8d059621c843b0b49058e196832b004501de17080770f360b8c4084161832e07ec0e9415f87f60f4c0ec83f482b31a3c3b34157809e150a095c3e9027d048e09581230c790556217885c829710ac190832312ce232a0a4c2bb0a62011a09cc309082d04ae45681238246194414d86268253118c47b4127886e0f92091c297052a18a2090c18102ee18ca08dc27f0db9045e11388a8822b0a5c2ad41138d361a7207fc6bf051618d203cc07906e502f605e812a80d307fc03440fd85ee23c207cc2f1114903de0ee850881eb09dc326408b804a022a079c4311201026e04d892e81e322dc46480fa81df108c32040e98576)))) (q (q (ReplayFast.packedGroup 6 0x600a8009030208bc1ae835902ea05f40b98005014210dc22885490a5a023c0208019021200040278003005200ac02687af00661f9a026c35907ba0b041ed85ee800708bc1ae835901420054022812f0092123c24b8499099613a415e8003009a019c17d82c1046617dc1ba85ea80cf023c00280410032005c3d7803301c61f9c11f88ee809b08bc1ac80a1002a10dc228854f090e01d4020801703ba019c16d804d101a0bd44ad830e809f10dc22885470a2a152c2ed82c1072e0d2a026c3df0582256c2f9400380821e64178879c800308bc1ae80a1002a10dc228854f090e0114097808f0082006400b8001009e012424784970932132c274804d00da01dc001879901c60f7c11f894112b60c343ce40778092123c24c82bc80db028400a843708a2153c2438045025e01043f3878f07be01543f4895b06190136002835d009e01242478499008a04bc04780150082006401980030392013402a87a9043621e2027c08f000a010400c8029004a000c019878e800308bc1ae80a1002a10dc228854f090e1524231852d009e0f740368001005200ac1ed807700760ce42f24077806e15642f08313066d01b6117835d009e0f7c1ac80a1002a10dc22885470a2a0124246848f092e221428d84cb09d201b443c800b0ad615b428681b70626177c1d0834680db08bc1ae80050142005421b84510a9e121c0478041003207d40d98287051200ec0d2830d0fd200cc0e487a8809f0114047800500fe01d402080190f5e00cc09d87e70f9a00a4027887903ea07ec3fd80890fed00260508015086e11442a884bb0a9e121c022812f011e01f403a8041006e005c085810f004e00243ed818d07860edc406880f01260bcc36c84ff091a123c24b82db093213a4186828900aa00ec3cc815701361f32004c07d011e01d400280a1086e11442a884bb021e042c01383df07ba029c056818d0786151c2a48045008200dc004881510120bec15981cd0ffa07d44618091091a13c40ab88a50fa20d0409b819b0a821e74054804d08f9002603e808f00ea00140508015086e11442a884bb021e042c01383df07ba029c056818d076e0f0c1e2893d0a8e14542a78487008a04bc020801701260bc436c84ff091a123c24b82db09b213c424c887d09d20c341448055007602e403b80bb0136031440080cb0b320adc004806c8197010401b881302ae1f3a062c053009e1f3a036c02701420054228854908c6151c022812f006e01b423e8199050e0334241833110c1002601380090636030c40083990bb902e60b0804101721c843cf812b0ff102ee040807f00820dc42d48076817301041f383ef0f261c7c09f40ad811e020403f804100361f8c3ef87d905e20acc038833f06c60edc27f82db05ba1f74206837505b1029e01380c1014211442a38045025e023c03e807500820cbc1ae8457031a08fc3ef86050db20c44247848310fa02a406640a18a7e005204fc2891281011600a804504fe160a04ac42b0679004e0318012811f04a4002404585160052002c045000a02360468014808b011400a835f04fe16da039c3430175011600a853f000a0054046804506c208ba022c015083a00140208045011e05cc0bd809506b6047403980c109150256020804304ca0a4c1a480ef0ae603cc249857b089210fc2bf408f808a0d24020804301de0edc20e832f000a023c2b980f306c5023e02283b706b6115c0a18493086625440c7883500821f5c1a18926808b0054022808f06b604b2047c08f008a0edc00a800500fa01d402180410aca06342ba87d7106a20943a4843b109e094c4a8855305f6056c27589190561023e0228015083a00140b9817b00e60d6c046c27f0aed01ce020857b0b2e161c06a811c808b0edc1978041067e2144189854908c60cd4060804502e604741b14045862621442a48463066a218401680c10aa214a419f83b7083a0cbc002807d00ea010403983bf008a12d4247836310fa04740c5812f0936032c05280a70f2a04dc3e4408983ca08aa039c16512a10116020873706861da2002c00508ad00461438594800b005403f807d0086010400880c5011222840478073000a17a404685a3054e0112046c0430082099414980b90bc5001600280950b4500162b580411142010c044884f0aa2154c29484eb011a0bec04f835906d208bc2ee818107221f5c3a483bf04a6024c00282b0813f0e240808019002e1cac070836308f609ca046c041109e154429485470a2a10ec0808421011a0d8c2ed83a701da177418c8346811b0d64435822e80e7005404780c50e5603040208011008601cc210808d0142099404f40a1811a031402080730842005404780110e5603042368493013f027c1ac822f083221aa04fc10106c605941d384510a9617ac2a385a7062603b447d408d818a01040398421011e22840218089002a0234050855b0c1a0f7c447809e811b010c020829304ca047c08a82990b3d01ce00a81010032004400b80c50e5603840208389015a0d8c0398273011a246c05080e5023f16bc14a85c081cb023c02080c5015a040400c8011002e1cac0708363071202340b284510a92118c06082731236028446a844a811b2434039c1010032004400b80c50e560384056836307020e2404780c10862010c45a8073046e0232039c47b00fe01f40b284510a96) (q (ReplayFast.packedGroup 6 0x1a4a019c0330c09002619e800906460c840d881ab0035010e1d68022808305b41aa403b92d617fa000c0010c4100de0008162806700040a540318002045a016c001009500ae000806e805300040674027800225e2012c00112cd008e000808680370004011401987a20c9a00bc3fd00c607b200ac94d08bd00460008892801b00044b6400b8002036c4bd4009812a092a003c0dd119610ac302400586fa22d2001c377119d0006000808f01190006003835900160004003835d000a03b4001890b0019000e050800706b200242a484630002000c08188d4801b168c13885948007001400a800706ba000400c80ed0006168c13880108007000400c80e701da028421c8017000a001c1ac80090a92151c0228381000600dc189848b020a0324063801b08620034013819b00d2133c014802b09020afc3a6893d08b2009403f822d04f6092c3b283fb033900ae1388566805301a4267823503fe15041e583dd034e1d4a013c0050002001c1ac801b001a005405080030012151c2a4855309d60064076848b018e0324082831301ce10e414482b104fe07d40cd81b7099e132c11a81a50a820f743a94025879a150200dc0a10032122c064844c8033001c1ac800a802f00140508015000e0d641ae808f0032005c06080e3003609c409985a4803702840028001000e005c047835d0032038c06080ed09160092006c5f104e22422004c45110a210dc2f84007802a08bc0c0807d011e01d40c68001008a001c004800d122a1d32006c0a1045e00540c08007001601cc000400b825a0052003c00b002a08bc0c0807d011e01d40c6874b00160054117818100fa023c03a818d0002041420e800d0992132c278848f10760d5c19f808f000a006436c80070052006c3dd80331041006e17882c2801b08bc03e808f00ea063400a818100160d5c0008105000a0064006881f00661ee2006c003013e0052005c015045e060403e808f00ea06340018001008a001400c801700161d3441e810501461eec247800909960d5c01980e3104208fc04f400b802a028400284530aa214a425d8547045e060403e808f00ea06340018001008a04bc005874f02220304052802d001a03e427984f70996217c00d833110d603242c6843b0396066c14481a50e85006e43e8015050e0332006c08100fa0cfc1a183630ea22444302400b85660054117818100fa023c03a818d0002011404081050056002c1b180090c0a1ef418f807107620d0c2b7400b80560acc00a80a108a61544294822f03020cfc03883be80070004022808f002a01f403a8043000608bc0c6818110521d1408287b3105a209c01582b300e20cfc004c36301ba115a001c00100060d741ac83b7014200540218009020605d4083875b00160d0c2f885db016a0032005c04300020024083808f000a00641ae81030e4e005c071875f023200540be8173000601141c083b70142020403a801b0ec20f0422c800b0eba009c16d82d907f60db40184027808601141c08761078211643ae83e70ec60edc18585070a3e010c00a80a1000a07343aa82ad03f2103c2ad84068017010c3ad800b06161414281889b094616242cc80fd086e03b42a5802584e2168a005c04305ba1d62004c001000601141c0835d076e02840478005002a010c00c800b004e00ec0828009105a1ecc4178723012600cc1e08459103a00a436c848d092e13c4274830d008220ac2cc80eb0049010603f807500860f9c418806b081e208a012c0530b1221e421b821d080a02da004c3b7025e0204021801b078621243e18135027a206c3d181530156009404584ff091a0b6c16f84bd0012211a01dc0430e8a0f0c3b040278002000c1ae8359076e0054050800502b60d0c2f885db086e11442a4854708c6139400680c90b2e09c42d282570b71003647b839f0a3a226c45282c3062e0cda005c3b7025e0204021801b10821d6c414810507861f044218135027a056c40c87a101560094045800d09fe123441f82db097a002616c83650249000e021800305e20bcc3ad8843020e0f0c414400380861d7c420810705f620b41e188488003010c02080010fde000c17887f08007010c02080010e66001400a800902fa023c00c8181045e0d7408487a700661f940148049092e13a424784cb002e038c11f81750142000c21b84510a9e121c3f8830d0076073443c87eb0016087c0d2400981420054001843708a2154425d854f090e010c02080010e661fbc022812f011e01f403a8037002e1f4c085818d0786009c1db87f10fe61b6404982f1091a123c24b84ff093213a416d830d0512015401d879102ae026c3e340038086010400087330fde023c03e8075006e149c00480030fa615242a8818d0786118c25d835906ba1fc43f9810b0be2178c04982f10682009c06187b708fe0acc19940098086010400087330fde0054050808f000a006400b818102fa05d4084822f0f4e0d641ae803301c617c42f187e504e2214421c8313005216ac2a3854b0092139428a848d04aa0d1c28d82991305000e050808f00fa01d40208019002e214442785f10b560d5c1ac83d50bc60634071859d01921e92000c001002a09fc2dd4001802a02840228005010201fc020843708a2154425d800902e6060411780010e7a04341ef80c10e8207340e8840d055a11ec39c888f04e5) (ReplayFast.packedGroup 6 0x16c0318013002e089c0ec800100160b441754001870e00040a3400584ee10c4010803907f6001c001837f035a016c0e6801303de01e403081d903ae00141b184470022038401580af00860d52008c24b005a10a41688960800b01dc47f80830022006c01a833a800700640108039000e0fec00281ad0006091c214808d009223f406d8975018208e40138009043200c41d7804111920ffc22985490a9e118c24384130162024c47b80150e2900660108039000e10c41fd80050e5206b4001897512e60d8a002c00506ae0072002c021000623f400280d90039001600e80050042000c47e8039035a0304123823b047210ac00f807b006d0016218802100720fec0038005003900260108039035a028c03c40038006008401c8007035a10c401780090482036c06880190022002c4a481d90342070c03c4009805e09dc00181cd004206b41258429085600e4003844708620fec39481ef00f2016402e81d7005a012401183af001100ee1d7842b088e00261aa8041001200ea017c0210072001c21883fb00061ca413b802f06c5012616a840b07e500be04780208007007421880210072001c1fd800504ee000c0d680df00ca07640248053005e01ec060803788a2151c28a8095013e013c05f8037013605e42228644806f09fc090400988aa0b32001c01d039a00840d6824b08560cf422a84250072001c03c81d700060fbc23988af08e1000e01081ad049600e41fd800906ae08ec13b80fb0312000c05e8429047e0fcc1ff8037009a027c0e887b50e8e04143ea404d8c7201ec228854f090e0624208804d01220abc028809a809b0254027809105ba1f74076809e806f062404a809f009e03b401b87d90f5a04c43e540378e5a1d2c081873a804f00dc05b4021804e013402f802100ad017e0138097009900be18e84310482034c06f802e804f009c019804c805f00444a4402784e2013402b806b010e01fc229843b0a92118c013827f0462219c054802f079601a2013c3f900ce219c05488f70182158402f8069004e258c42b4067870e0fe4144886705da198c02f88f7004e0304125808500d1015e035807f002a01f202ac3f906fd011e00c8362806b1194499402f862a245a014c27f0dbd001e014802f017606b400380c2805f00a403a81ad000e18e4017803504fe029201ac6c7050a1942017c1dd005e1004436850b10aa153c0ae8123090e104c1428953051607dc2d885b50b9500be02a806e8053022401480b5018a198405984610abe14b4017827f0a5a1b7c36a83cb0516011c31d89130d9900be37c87070d8a0f2c14280470c9e244c37840298112255c0148067089e1524017827f0dae1b84074828b0d9e244c31e402f8a5a1b1c38486fb050a0f2c328804712261bca014c957011208fc017802900ae01c42278549023614b401a4071852e0a6434f403584fe21541ff815f079606b436980470d9618e44998063001600d202bc6a70d861bdc382844f11f20a6c11883cb0a8e0ffc2ad8483014e0e2418a80570dfd00a601486e2805f255c0ee807110da10042a788550a5e121c089841310ae0f2c48281f712b200bc1f180990556064c110407180e6255c227854710a60274038828b04fe1b4431b80e912261b2204ec7030d8202e414289130139022605d807580ea022205cc0b901d21bb203ac957089e15242a785470a5a14bc243885300ea01ac03488d70796142c200892112a611840ae841307c600fc0ff81e10556162c2e540c58dd609fc38940c3818609fc142864e818718ec14586c480130df4004407987f6181a00ec62f00f2007205dc66b05060a2436240b98dee1be443186f481671c4413f86e88043022c1e88021016502de16b82b8816b1b9413f870c80cb01940f540ad885210ac05682b8803f007c0124079802a0242013c027004202d200fc01f06ee0b5c03c405385ae014a05ac4290166009a020c425085605c402040b385a20fda058c71711ee1c6201ac035005902b6168800c815702cc12640a18796052204ac095014102a635d82830ce5029e37b80e90ddd0296145863c80fb01f413f82890cbd010e1d780428147067c0e74095851609fc312404f8c86013c04a407f80fe0a2430c409f813e0a2c13f861281431a641428626813f1854142861a8137191c14286bc812b190c35c409181221ad4142863e81271b4c13f86f681230a2c13f862c80b70ff402d8228810710ac120893080fb01f4337402580920094126400d84ee009c006406d862a107a00ec01d01fd00a613f870a803b09fc036400d805200740064001828a020c000408f870a037400440738cda1802034c06900e501ee21b807a80670374019408b811a06bc0d4808a811b091c12680db004d022e0058027049102264bb897d0cf9021e043828904fe195a043c69905061962040c28d01ee194c32a407f8ce20a0c35b407d85061ad203dc43908761aaa03bc3fd02a901d603a827f051219a203ac67905061b0a035c665051201aa039c67705061b02038c27f0db501be32582850d8101b6142864880d70a0c35f406984fe0a2433340678e1e09fc3734055851609fc31b4053863e0ddc03c80b106e5013e1458630809b01ec1458291050a1972024c0df0091012e025828704fe1a22025c6c305021a52024c0d300350116022828704fe1a1a022c6bf0502))) (q (ReplayFast.packedGroup 4 0x5e01e803f024e166a00ac93b00a204e417f801183f224ec398801502a2004200ac09902fe0efa009c0010089004626e80011272164c13f858e801f0004001800f0502004400a86b680230004143800f802a18aa001c0030002003c346827f0d01003e0018281050e1ad2006c0010095002e0008685050e1af2004c35f0002185a003c0070d061a2a003c27f05021a5a001c0010006244c040400580020202001c28f0003000c0008011000d0006004800b0862015400281ad01ea0002005c0090016001401c81ad11a623f406080db0012002c0458239085225d40018027001a003a008c0390175003e38386a90e1a1bc437c86c50e020aec1e58443046201b2006c02904fe1b9436680a10da9002e0e68271000e09dc218800507f601e40ec80090e52003412080dd008e002a006c1cd0396001413880070496002403c81d7001e01641fd842900ba00b4024802308621ca413b803300760d8a004c0030185001605d8003804206b40018005048e23f400480d7015a0032004c0210012089c0018011035a0014123823b084a10ac47e843100720fec003837f00b6004c055806103da0d8c02182e706aa0fbc2aa80f08027000c01081ad000a091c11d823907f60e0c01282d105c900260028008802310c4010803907f6001c1bf81ad0003) (q (ReplayFast.packedGroup 1 0x153c243800503ba003449d830900a204e400b82ff119a0042005c005001e000c004835d08a61544294854f090e00040ee8281050e002c2d880150095) (ReplayFast.packedGroup 0 0x2001c009800b001e00241ae800300021a4422985510a52)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14714 : (runProg 6 (evenMask 217) (s14714,get4 s14714 0) p14714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h68 h69 h84 h93 h96 h100 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s14714 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7250 u28 28) u99 99),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u7 Z1148 7),Z2830,(R Z4654 u115 115)⟩,⟨(R u71 Z329 71),(R u62 (R u30 Z1507 30) 62),Z3319,(R Z5329 u93 93)⟩,⟨Z546,(R u71 Z2018 71),Z3670,(R (R Z5630 u96 96) u124 124)⟩,⟨Z777,(R u126 Z2390 126),Z4062,Z6892⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7404 u99 99),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1203 u20 20),(R u121 Z2955 121),(R Z4938 u93 93)⟩,⟨(R (R Z386 u68 68) u104 104),Z1598,Z3384,(R (R Z5429 u93 93) u124 124)⟩,⟨Z615,(R u121 Z2117 121),Z3756,Z6230⟩,⟨Z859,Z2425,(R Z4318 u96 96),(R Z6964 u99 99)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z7613 u99 99) u104 104),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1317,(R u57 Z3031 57),(R Z4981 u96 96)⟩,⟨Z440,Z1782,Z3446,(R (R (R Z5516 u93 93) u96 96) u115 115)⟩,⟨(R Z701 u94 94),Z2200,Z3835,(R Z6763 u68 68)⟩,⟨(R u84 Z998 84),(R u108 Z2486 108),(R Z4418 u93 93),(R Z7100 u99 99)⟩⟩,⟨⟨Z292,Z1385,(R (R Z3233 u61 61) u64 64),(R Z5225 u93 93)⟩,⟨Z488,Z1931,Z3550,(R (R Z5576 u93 93) u114 114)⟩,⟨(R u71 Z736 71),(R u108 (R u100 Z2286 100) 108),Z3883,(R Z6815 u68 68)⟩,⟨(R u30 Z1087 30),(R Z2634 u52 52),(R Z4566 u114 114),Z7199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7267 u98 98) u104 104),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u71 Z1163 71),(R Z2851 u53 53),(R (R Z4686 u114 114) u124 124)⟩,⟨Z334,(R u62 (R u30 Z1515 30) 62),Z3337,(R (R Z5337 u93 93) u120 120)⟩,⟨Z557,Z2044,Z3696,(R (R Z5642 u96 96) u114 114)⟩,⟨(R Z807 u96 96),Z2401,Z4094,(R Z6896 u104 104)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7416 u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1220 84),(R u121 Z2962 121),Z4965⟩,⟨(R u1 Z395 1),(R Z1605 u93 93),Z3390,(R (R Z5441 u96 96) u124 124)⟩,⟨(R (R Z646 u69 69) u93 93),(R u121 Z2125 121),Z3762,(R Z6737 u68 68)⟩,⟨(R u84 Z892 84),Z2433,Z4342,Z7042⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z7624 u104 104),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1337 u94 94),(R u121 Z3057 121),(R (R Z4985 u96 96) u114 114)⟩,⟨Z456,Z1791,Z3488,(R (R Z5537 u93 93) u115 115)⟩,⟨Z705,(R Z2213 u44 44),Z3859,(R (R Z6783 u28 28) u68 68)⟩,⟨(R u84 Z1007 84),(R Z2504 u104 104),(R Z4438 u96 96),(R Z7178 u28 28)⟩⟩,⟨⟨(R u7 Z304 7),Z1390,Z3254,(R (R Z5232 u93 93) u120 120)⟩,⟨Z499,(R (R Z1973 u98 98) u104 104),Z3613,(R (R (R Z5584 u93 93) u120 120) u124 124)⟩,⟨(R u71 Z745 71),(R (R Z2318 u46 46) u61 61),(R Z3923 u96 96),(R (R (R Z6841 u28 28) u68 68) u99 99)⟩,⟨(R Z1123 u94 94),(R u117 Z2755 117),Z4586,(R Z7210 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7278 u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1171 71),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4730 u124 124)⟩,⟨(R u7 Z340 7),(R u62 (R u30 Z1520 30) 62),Z3353,(R Z5345 u96 96)⟩,⟨(R (R Z572 u28 28) u44 44),Z2083,Z3713,(R (R (R Z5650 u96 96) u120 120) u124 124)⟩,⟨Z811,Z2405,(R Z4262 u96 96),Z6904⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7422,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u57 Z1248 57),(R u126 (R u121 Z2998 121) 126),(R Z4970 u93 93)⟩,⟨(R u65 Z418 65),(R (R Z1631 u28 28) u64 64),Z3425,(R Z5502 u115 115)⟩,⟨Z653,Z2145,Z3782,(R Z6750 u68 68)⟩,⟨Z907,Z2449,(R (R Z4369 u93 93) u96 96),Z7050⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1352,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4990 u96 96)⟩,⟨Z472,(R u117 Z1903 117),Z3501,(R (R Z5546 u93 93) u115 115)⟩,⟨(R u7 Z714 7),(R u108 Z2225 108),Z3863,(R Z6790 u68 68)⟩,⟨Z1044,(R u121 (R u117 Z2550 117) 121),(R (R Z4451 u96 96) u115 115),(R Z7183 u104 104)⟩⟩,⟨⟨(R u7 Z316 7),(R u84 Z1422 84),(R Z3258 u125 125),(R Z5237 u96 96)⟩,⟨Z514,(R u7 Z1984 7),Z3642,(R (R Z5606 u96 96) u124 124)⟩,⟨(R u71 Z751 71),(R Z2345 u125 125),(R Z3967 u124 124),Z6884⟩,⟨Z1129,(R u117 Z2764 117),(R Z4602 u115 115),(R Z7222 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7325 u99 99),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R u57 Z2940 57),(R Z4786 u96 96)⟩,⟨(R u7 Z344 7),Z1560,Z3373,(R (R Z5418 u93 93) u96 96)⟩,⟨(R u108 Z588 108),(R u57 Z2095 57),Z3737,(R (R Z5825 u114 114) u120 120)⟩,⟨(R u1 Z825 1),Z2414,Z4286,(R Z6910 u99 99)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7452 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1270 121),(R u57 Z3021 57),(R (R Z4976 u93 93) u120 120)⟩,⟨(R u65 Z427 65),(R (R Z1706 u98 98) u99 99),Z3433,(R (R Z5512 u93 93) u96 96)⟩,⟨Z682,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3824,(R Z6755 u68 68)⟩,⟨(R Z940 u20 20),Z2463,(R Z4386 u93 93),(R Z7074 u98 98)⟩⟩,⟨⟨Z287,(R Z1366 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z5209 u96 96)⟩,⟨Z482,(R Z1919 u69 69),Z3517,(R Z5558 u93 93)⟩,⟨(R u7 Z722 7),(R u108 (R u100 Z2273 100) 108),Z3875,(R (R Z6810 u68 68) u98 98)⟩,⟨(R u117 Z1056 117),(R (R (R Z2582 u52 52) u54 54) u58 58),Z4526,(R Z7194 u98 98)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1443 u96 96) u124 124),(R Z3263 u125 125),(R (R Z5244 u96 96) u120 120)⟩,⟨Z541,(R u7 Z1992 7),Z3649,(R (R Z5615 u96 96) u124 124)⟩,⟨Z771,(R u126 Z2382 126),(R Z3998 u96 96),Z6888⟩,⟨(R u7 Z1139 7),(R u126 (R u117 Z2806 117) 126),Z4619,Z7237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7254 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1149 7),Z2831,(R Z4662 u120 120)⟩,⟨(R u71 Z331 71),(R u62 (R u30 Z1509 30) 62),Z3321,(R Z5330 u93 93)⟩,⟨Z547,(R u71 Z2019 71),Z3690,(R (R (R Z5638 u96 96) u114 114) u115 115)⟩,⟨Z779,(R u126 Z2391 126),(R Z4066 u93 93),(R Z6893 u98 98)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z7412,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1205 u20 20),(R u121 Z2956 121),(R Z4939 u96 96)⟩,⟨Z387,(R (R Z1600 u93 93) u96 96),Z3385,(R (R Z5437 u96 96) u114 114)⟩,⟨Z620,(R u121 Z2119 121),Z3758,Z6298⟩,⟨Z864,Z2426,Z4330,Z6968⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7615 u99 99),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1322,(R u57 Z3033 57),(R Z4982 u96 96)⟩,⟨Z444,(R Z1787 u36 36),Z3449,(R (R (R Z5518 u93 93) u96 96) u120 120)⟩,⟨(R Z702 u94 94),Z2207,Z3840,(R Z6779 u68 68)⟩,⟨(R u84 Z1001 84),(R u108 Z2487 108),(R Z4426 u96 96),Z7104⟩⟩,⟨⟨Z293,Z1386,(R (R Z3234 u61 61) u64 64),(R Z5227 u93 93)⟩,⟨Z490,Z1937,Z3555,(R (R (R Z5578 u93 93) u115 115) u120 120)⟩,⟨(R u71 Z739 71),(R (R u108 Z2291 108) u124 124),Z3885,(R Z6817 u68 68)⟩,⟨Z1103,(R Z2635 u52 52),(R Z4570 u115 115),Z7201⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z7271 u98 98),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u71 Z1165 71),(R u117 Z2865 117),(R (R Z4702 u115 115) u124 124)⟩,⟨(R u7 Z335 7),(R u62 (R u30 Z1516 30) 62),Z3341,(R (R Z5338 u93 93) u124 124)⟩,⟨(R (R Z569 u28 28) u44 44),(R Z2052 u36 36),Z3708,(R (R (R Z5644 u96 96) u115 115) u120 120)⟩,⟨(R Z808 u96 96),Z2402,(R Z4203 u96 96),Z6898⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7417,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1232 u96 96) u120 120),(R u121 Z2963 121),(R (R Z4966 u93 93) u96 96)⟩,⟨(R u1 Z398 1),(R u30 Z1608 30),Z3413,(R Z5476 u115 115)⟩,⟨(R (R Z650 u69 69) u93 93),(R u121 Z2126 121),Z3763,(R (R Z6738 u28 28) u68 68)⟩,⟨Z895,Z2439,(R Z4350 u115 115),(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z7802 u98 98) u99 99),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R Z1339 u94 94),(R u121 Z3060 121),(R (R Z4986 u96 96) u115 115)⟩,⟨Z461,Z1893,Z3489,(R (R Z5539 u93 93) u120 120)⟩,⟨(R u7 Z707 7),(R Z2214 u44 44),Z3860,(R (R Z6785 u68 68) u98 98)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u57 Z2509 57),(R Z4442 u96 96),(R Z7180 u98 98)⟩⟩,⟨⟨(R u7 Z305 7),Z1391,Z3255,(R (R Z5233 u93 93) u124 124)⟩,⟨Z500,(R Z1975 u98 98),Z3619,(R (R Z5586 u93 93) u124 124)⟩,⟨(R u71 Z746 71),(R (R Z2320 u46 46) u61 61),Z3935,(R (R Z6845 u28 28) u68 68)⟩,⟨(R Z1124 u94 94),(R u117 Z2757 117),Z4590,Z7216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7280,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1172 71),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4737 u93 93)⟩,⟨(R u7 Z341 7),Z1553,Z3355,(R (R Z5346 u96 96) u114 114)⟩,⟨Z578,(R u57 Z2086 57),Z3715,(R (R Z5652 u96 96) u124 124)⟩,⟨(R u1 Z814 1),Z2407,(R Z4263 u96 96),Z6905⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7444 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1251 57),Z3018,(R Z4972 u93 93)⟩,⟨(R u65 Z421 65),(R u1 Z1663 1),Z3427,(R Z5508 u124 124)⟩,⟨(R u30 Z664 30),(R (R (R Z2157 u44 44) u46 46) u58 58),Z3784,(R Z6751 u68 68)⟩,⟨Z930,Z2452,(R (R Z4370 u93 93) u96 96),Z7069⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1358,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z5194 u93 93)⟩,⟨Z476,(R u117 Z1905 117),Z3503,(R (R Z5548 u93 93) u120 120)⟩,⟨(R u7 Z716 7),Z2234,Z3864,(R (R Z6799 u68 68) u99 99)⟩,⟨(R Z1046 u53 53),(R u121 (R u117 Z2551 117) 121),(R (R Z4458 u96 96) u120 120),Z7189⟩⟩,⟨⟨(R u7 Z317 7),Z1423,(R Z3259 u125 125),(R Z5239 u96 96)⟩,⟨Z515,(R u7 Z1986 7),Z3644,(R Z5607 u96 96)⟩,⟨Z758,(R Z2346 u125 125),Z3986,Z6885⟩,⟨(R u7 Z1132 7),(R (R u117 Z2766 117) u125 125),(R Z4610 u120 120),Z7224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7329,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1184,(R u57 Z2941 57),(R (R Z4813 u93 93) u96 96)⟩,⟨(R u71 Z362 71),Z1566,Z3375,(R (R Z5425 u93 93) u114 114)⟩,⟨(R u108 Z591 108),(R u57 Z2099 57),Z3750,(R Z5958 u68 68)⟩,⟨(R u1 Z827 1),Z2418,(R Z4293 u115 115),Z6911⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7463 u98 98) u104 104),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1271 121),(R u57 Z3022 57),(R (R Z4977 u93 93) u124 124)⟩,⟨(R u65 Z428 65),Z1729,Z3437,(R (R Z5513 u93 93) u96 96)⟩,⟨Z683,(R u108 Z2166 108),Z3829,(R (R Z6756 u68 68) u98 98)⟩,⟨(R Z942 u20 20),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4402 u93 93) u115 115),(R Z7075 u99 99)⟩⟩,⟨⟨Z289,Z1372,Z3211,Z5221⟩,⟨Z483,Z1924,Z3519,(R (R (R Z5572 u93 93) u114 114) u115 115)⟩,⟨(R u7 Z723 7),(R u108 (R u100 Z2277 100) 108),Z3880,(R (R Z6811 u68 68) u99 99)⟩,⟨(R (R Z1070 u69 69) u93 93),(R (R Z2584 u52 52) u58 58),Z4554,(R Z7195 u99 99)⟩⟩,⟨⟨(R u71 Z322 71),Z1458,(R u126 Z3293 126),(R (R Z5245 u96 96) u124 124)⟩,⟨Z543,(R u7 Z1995 7),Z3651,(R Z5616 u96 96)⟩,⟨Z774,(R u126 Z2384 126),Z4014,Z6889⟩,⟨(R u7 Z1141 7),(R u126 (R u117 Z2807 117) 126),Z4622,(R Z7241 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7256 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1158 71),Z2832,(R Z4666 u124 124)⟩,⟨(R u71 Z332 71),(R u62 (R u30 Z1510 30) 62),Z3326,(R Z5333 u93 93)⟩,⟨Z548,(R u71 Z2023 71),Z3691,(R (R (R Z5640 u96 96) u114 114) u120 120)⟩,⟨Z783,(R u126 Z2393 126),(R Z4070 u96 96),(R Z6894 u99 99)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7413 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1207 u20 20),(R u121 Z2957 121),(R Z4952 u93 93)⟩,⟨(R u1 Z389 1),(R (R Z1603 u93 93) u96 96),Z3386,(R (R Z5438 u96 96) u115 115)⟩,⟨Z621,(R u121 Z2121 121),Z3759,(R Z6713 u68 68)⟩,⟨(R Z885 u20 20),Z2427,Z4334,Z7038⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7617 u99 99),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1328,(R u57 Z3034 57),(R Z4983 u96 96)⟩,⟨Z453,(R Z1788 u36 36),Z3469,(R (R (R Z5519 u93 93) u96 96) u124 124)⟩,⟨(R Z703 u94 94),(R Z2210 u44 44),Z3854,(R Z6780 u68 68)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u108 Z2493 108),(R Z4430 u96 96),(R Z7128 u28 28)⟩⟩,⟨⟨(R Z295 u69 69),Z1388,Z3242,(R (R Z5229 u93 93) u114 114)⟩,⟨Z492,(R (R Z1971 u98 98) u104 104),Z3572,(R (R (R Z5579 u93 93) u115 115) u124 124)⟩,⟨(R u71 Z740 71),Z2295,Z3895,(R (R Z6822 u68 68) u99 99)⟩,⟨Z1105,(R Z2637 u52 52),(R Z4578 u120 120),Z7202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7273 u99 99) u104 104),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u71 Z1167 71),(R (R Z2876 u115 115) u120 120),(R Z4706 u115 115)⟩,⟨(R u7 Z338 7),(R u62 (R u30 Z1518 30) 62),Z3351,(R Z5341 u96 96)⟩,⟨(R (R Z570 u28 28) u44 44),(R Z2055 u36 36),Z3710,(R (R (R Z5645 u96 96) u115 115) u124 124)⟩,⟨(R Z809 u96 96),Z2403,(R Z4258 u93 93),Z6900⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7418 u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1235,(R (R u121 Z2964 121) u125 125),(R Z4968 u93 93)⟩,⟨(R u1 Z402 1),Z1614,Z3415,Z5480⟩,⟨(R (R Z651 u69 69) u93 93),(R u121 Z2128 121),Z3776,(R (R Z6740 u68 68) u98 98)⟩,⟨(R u84 Z901 84),Z2444,(R Z4362 u124 124),(R Z7045 u98 98)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7826 u99 99) u104 104),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1340 u94 94),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4988 u96 96) u120 120)⟩,⟨Z465,(R Z1894 u53 53),Z3498,(R (R Z5540 u93 93) u124 124)⟩,⟨(R u7 Z710 7),(R u108 Z2221 108),Z3861,(R (R Z6786 u68 68) u99 99)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R u57 Z2521 57),(R (R Z4446 u96 96) u114 114),(R Z7181 u99 99)⟩⟩,⟨⟨(R u7 Z308 7),Z1392,Z3256,(R Z5234 u93 93)⟩,⟨Z503,(R (R Z1976 u98 98) u104 104),Z3620,(R (R Z5603 u96 96) u115 115)⟩,⟨(R u71 Z748 71),Z2336,Z3939,(R (R Z6847 u28 28) u68 68)⟩,⟨(R Z1127 u94 94),(R u117 Z2758 117),Z4594,(R Z7217 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7284 u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1174 71),(R (R Z2903 u52 52) u64 64),(R Z4738 u96 96)⟩,⟨(R u7 Z342 7),Z1554,Z3357,(R (R Z5349 u96 96) u120 120)⟩,⟨(R u108 Z579 108),(R u57 Z2089 57),Z3716,(R Z5729 u120 120)⟩,⟨(R u1 Z817 1),Z2408,Z4274,(R Z6907 u28 28)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z7446 u28 28) u99 99),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,Z1256,(R u57 Z3019 57),(R (R Z4973 u93 93) u114 114)⟩,⟨(R u65 Z422 65),(R u1 Z1666 1),Z3428,(R (R Z5510 u93 93) u96 96)⟩,⟨Z679,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3789,(R Z6753 u68 68)⟩,⟨Z932,Z2453,(R (R Z4371 u93 93) u96 96),Z7071⟩⟩,⟨⟨Z268,(R Z1362 u28 28),(R u126 Z3202 126),(R Z5195 u96 96)⟩,⟨Z478,(R u117 Z1909 117),Z3505,(R (R Z5549 u93 93) u124 124)⟩,⟨(R u7 Z719 7),(R Z2241 u99 99),Z3866,(R Z6807 u68 68)⟩,⟨(R Z1049 u53 53),Z2570,(R (R Z4462 u96 96) u124 124),Z7191⟩⟩,⟨⟨(R u71 Z319 71),(R u84 Z1428 84),(R Z3260 u125 125),(R (R Z5241 u96 96) u114 114)⟩,⟨Z519,(R u7 Z1987 7),Z3645,(R (R Z5612 u96 96) u115 115)⟩,⟨Z764,(R u126 Z2377 126),Z3990,Z6886⟩,⟨(R u7 Z1135 7),(R (R u117 Z2767 117) u125 125),(R Z4614 u124 124),Z7226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7398,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1191,(R u57 Z2945 57),(R Z4923 u93 93)⟩,⟨(R u71 Z363 71),Z1574,Z3376,(R (R Z5426 u93 93) u115 115)⟩,⟨(R Z593 u68 68),(R u121 Z2112 121),Z3753,Z6030⟩,⟨(R u65 Z843 65),Z2420,(R Z4294 u115 115),(R Z6912 u104 104)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7469 u99 99) u104 104),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1277 121),(R u57 Z3029 57),(R Z4978 u93 93)⟩,⟨(R u65 Z430 65),(R Z1735 u36 36),Z3441,(R (R Z5514 u93 93) u96 96)⟩,⟨Z689,(R Z2187 u98 98),Z3830,(R (R Z6757 u68 68) u99 99)⟩,⟨Z943,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z4403 u93 93) u115 115),(R Z7077 u104 104)⟩⟩,⟨⟨Z290,Z1373,Z3231,(R (R Z5222 u93 93) u96 96)⟩,⟨Z485,Z1925,Z3545,(R (R (R Z5574 u93 93) u114 114) u120 120)⟩,⟨(R u7 Z725 7),(R u108 (R u100 Z2279 100) 108),Z3881,(R Z6812 u68 68)⟩,⟨Z1076,Z2629,Z4558,Z7196⟩⟩,⟨⟨(R u71 Z327 71),Z1461,Z3317,(R Z5246 u96 96)⟩,⟨Z544,(R u7 Z1996 7),Z3663,(R Z5624 u96 96)⟩,⟨Z775,(R u126 Z2386 126),Z4022,Z6890⟩,⟨(R u7 Z1143 7),(R u126 Z2818 126),(R Z4642 u124 124),(R Z7243 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7266 u98 98),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1161 71),(R Z2849 u53 53),Z4670⟩,⟨(R u71 (R Z333 u69 69) 71),(R u62 (R u30 Z1513 30) 62),Z3335,(R (R Z5334 u93 93) u114 114)⟩,⟨Z551,Z2038,Z3694,(R (R (R Z5641 u96 96) u114 114) u124 124)⟩,⟨(R Z805 u96 96),(R u126 Z2394 126),Z4086,Z6895⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7415 u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1209 84),(R u121 Z2961 121),(R Z4953 u96 96)⟩,⟨(R u1 Z392 1),(R Z1604 u96 96),Z3388,(R (R Z5440 u96 96) u120 120)⟩,⟨Z632,(R u121 Z2123 121),Z3760,(R Z6735 u68 68)⟩,⟨(R Z888 u20 20),Z2430,Z4338,Z7040⟩⟩,⟨⟨⟨(R Z163 u36 36),Z7620,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1336 u94 94),(R u121 Z3056 121),(R Z4984 u96 96)⟩,⟨Z455,(R Z1790 u36 36),Z3471,(R (R Z5520 u93 93) u96 96)⟩,⟨(R Z704 u94 94),(R Z2212 u44 44),Z3858,(R Z6782 u68 68)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R u108 Z2499 108),(R Z4434 u96 96),Z7175⟩⟩,⟨⟨(R Z296 u69 69),Z1389,Z3247,(R (R Z5230 u93 93) u115 115)⟩,⟨Z497,(R (R Z1972 u98 98) u104 104),Z3611,(R (R Z5580 u93 93) u115 115)⟩,⟨(R u71 Z742 71),Z2310,Z3915,(R (R Z6839 u28 28) u68 68)⟩,⟨Z1109,(R u117 Z2748 117),(R Z4582 u124 124),(R Z7208 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7275 u99 99),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1169 71),Z2888,(R (R Z4722 u120 120) u124 124)⟩,⟨(R u7 Z339 7),(R u62 (R u30 Z1519 30) 62),Z3352,(R Z5342 u96 96)⟩,⟨(R (R Z571 u28 28) u44 44),(R Z2056 u36 36),Z3712,(R (R Z5646 u96 96) u115 115)⟩,⟨(R Z810 u96 96),Z2404,(R Z4259 u93 93),Z6903⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7420,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1239 57),(R u126 (R u121 Z2997 121) 126),(R Z4969 u93 93)⟩,⟨(R u65 Z415 65),(R u30 Z1620 30),Z3422,(R Z5498 u114 114)⟩,⟨Z652,Z2136,Z3780,(R Z6745 u68 68)⟩,⟨(R u84 Z904 84),Z2446,Z4366,(R Z7046 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1341,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4989 u96 96) u124 124)⟩,⟨Z469,(R Z1897 u53 53),Z3500,(R Z5541 u93 93)⟩,⟨(R u7 Z713 7),(R u108 Z2222 108),Z3862,(R (R Z6788 u68 68) u104 104)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R u57 Z2522 57),(R (R Z4450 u96 96) u115 115),Z7182⟩⟩,⟨⟨(R u7 Z314 7),Z1393,Z3257,(R Z5236 u96 96)⟩,⟨Z512,Z1977,Z3635,(R (R Z5605 u96 96) u120 120)⟩,⟨(R u71 Z749 71),(R Z2342 u125 125),Z3947,(R (R Z6868 u68 68) u99 99)⟩,⟨(R Z1128 u94 94),(R u117 Z2761 117),(R Z4598 u114 114),(R Z7220 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7286 u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1175 71),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4785 u93 93)⟩,⟨(R u7 Z343 7),Z1557,Z3359,(R (R Z5350 u96 96) u124 124)⟩,⟨(R u108 Z582 108),(R u57 Z2091 57),Z3735,(R (R Z5776 u114 114) u120 120)⟩,⟨(R u1 Z823 1),Z2412,Z4278,(R Z6909 u98 98)⟩⟩,⟨⟨⟨Z88,(R Z7450 u28 28),Z88,Z88⟩,(R u121 Z1265 121),(R u57 Z3020 57),(R (R Z4974 u93 93) u115 115)⟩,⟨(R u65 Z424 65),(R u1 Z1672 1),Z3430,(R (R Z5511 u93 93) u96 96)⟩,⟨Z680,(R (R Z2160 u44 44) u58 58),Z3823,(R (R Z6754 u28 28) u68 68)⟩,⟨(R Z938 u20 20),Z2454,(R Z4382 u93 93),(R Z7072 u28 28)⟩⟩,⟨⟨Z269,(R Z1363 u28 28),(R u126 Z3207 126),(R Z5208 u93 93)⟩,⟨Z480,(R u117 Z1914 117),Z3506,(R Z5550 u93 93)⟩,⟨(R u7 Z720 7),(R u108 (R u100 Z2270 100) 108),Z3868,(R (R Z6808 u28 28) u68 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4466 u96 96),(R Z7192 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R u84 Z1434 84),(R Z3261 u125 125),(R (R Z5242 u96 96) u115 115)⟩,⟨Z540,(R u7 Z1990 7),Z3647,(R (R Z5614 u96 96) u120 120)⟩,⟨Z770,(R u126 Z2380 126),(R Z3994 u93 93),Z6887⟩,⟨(R u7 Z1137 7),(R (R u117 Z2770 117) u125 125),Z4618,(R Z7231 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7403 u98 98),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1197,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4924 u96 96)⟩,⟨(R u71 Z368 71),Z1578,Z3382,(R (R Z5428 u93 93) u120 120)⟩,⟨Z599,(R u121 Z2115 121),Z3754,Z6186⟩,⟨(R u65 Z849 65),Z2423,(R Z4314 u93 93),Z6916⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7612 u99 99),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1288,(R u57 Z3030 57),(R Z4980 u96 96)⟩,⟨(R u65 Z431 65),Z1779,Z3443,(R (R (R Z5515 u93 93) u96 96) u114 114)⟩,⟨Z693,Z2189,Z3833,(R Z6761 u68 68)⟩,⟨(R Z969 u115 115),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z4414 u93 93) u124 124),Z7079⟩⟩,⟨⟨Z291,Z1375,(R (R Z3232 u61 61) u64 64),(R Z5224 u93 93)⟩,⟨Z486,Z1928,Z3546,(R (R (R Z5575 u93 93) u114 114) u124 124)⟩,⟨(R u71 Z733 71),(R u108 (R u100 Z2283 100) 108),Z3882,(R (R Z6813 u68 68) u104 104)⟩,⟨Z1077,Z2632,Z4562,(R Z7197 u104 104)⟩⟩,⟨⟨(R u71 Z328 71),(R u62 (R u30 Z1504 30) 62),Z3318,(R (R Z5327 u93 93) u96 96)⟩,⟨Z545,(R u7 Z1997 7),Z3665,(R (R Z5629 u96 96) u120 120)⟩,⟨Z776,(R u126 Z2388 126),Z4046,(R Z6891 u28 28)⟩,⟨(R u7 Z1146 7),Z2825,(R Z4650 u114 114),(R Z7248 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14714 ok14714)
