import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s35882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 57349) (lf 57349)) (node (lf 1302681) (lf 8412670146501176623132) (lf 1302681) (lf 1302681)) (node (lf 13624713411) (lf 1103490771766001706) (lf 13624713411) (lf 13624713411)) (lf 14967070927)) (node (node (lf 352267) (lf 3473755) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 8634058110177997701172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933703852103) (lf 7305577262904345001996) (lf 48933703852103) (lf 48933703852103)) (lf 9076870067985174806694)) (node (node (lf 12013707411) (lf 1116991672695062580) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 9150503900445091135552) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724082829) (lf 891795195497594902) (lf 114912724082829) (lf 114912724082829)) (lf 1666396739890462770)) (node (node (lf 10330573028832560971784) (lf 7822284261949826400280) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638576050203) (lf 9150566961834990714964) (lf 34638576050203) (lf 34638576050203)) (node (lf 1531272257522516036) (lf 936856480538820676) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3547567))) (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 98967589650476) (lf 1400995) (lf 1400995)) (node (lf 55531042021381) (lf 1103496271069052996) (lf 55531042021381) (lf 55531042021381)) (lf 7181492323)) (node (node (lf 918828891648401540) (lf 3211625) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 164929965760554) (lf 105565330604086) (lf 164929965760554) (lf 164929965760554)) (node (lf 114912455614661) (lf 7453232280287582666764) (lf 114912455614661) (lf 114912455614661)) (lf 15638241481)) (node (node (lf 99516071190675) (lf 14227767307) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824083) (lf 9150611986836148224064) (lf 12550824083) (lf 12550824083)) (node (lf 1695823) (lf 882796790993584166) (lf 1695823) (lf 1695823)) (lf 2023543)) (node (node (lf 120407060603027) (lf 8634031073187070640152) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 16643981398) (lf 855786745484361882) (lf 855786745484361882)) (lf 103367511405016791359471638) (lf 3244303))) (node (node (node (lf 10000343173) (lf 3260743) (lf 10000343173) (lf 10000343173)) (node (lf 1876101) (lf 9150638997438796218412) (lf 1876101) (lf 1876101)) (node (lf 125907571875973) (lf 666607517547266056) (lf 125907571875973) (lf 125907571875973)) (lf 195720049893444)) (node (node (lf 1433745) (lf 3359091) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 9150611981338590085174) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 747678905762365460) (lf 1663051) (lf 1663051)) (lf 1071986469458690250)) (node (node (lf 7822230220957885309074) (lf 6641530511643681980440) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638307581975) (lf 13422477384) (lf 34638307581975) (lf 34638307581975)) (node (lf 14966972619) (lf 8560172049193664806954) (lf 14966972619) (lf 14966972619)) (lf 8121032761)) (node (node (lf 156132597465100) (lf 9150620972045170425880) (lf 156132597465100) (lf 156132597465100)) (node (lf 96111964126363120197550110) (lf 1103464381204840456) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 52232909840411) (lf 3490073))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (node (lf 1450151) (lf 105565196386356) (lf 1450151) (lf 1450151)) (node (lf 98531217821732469624815622) (lf 882780299661443080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131407277777095)) (node (node (lf 9731940489) (lf 3416479) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 9150503897146556252218) (lf 12819226795) (lf 12819226795)) (node (lf 1053955576194228418) (lf 693636811892932630) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1648378493358686254)) (node (node (lf 711652314142883974) (lf 810731501582188568) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9076653868811560468630) (lf 13690912844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912724066449) (lf 1071965570347876408) (lf 114912724066449) (lf 114912724066449)) (lf 16577847487)) (node (node (lf 4228112407) (lf 100066027552796) (lf 4228112407) (lf 4228112407)) (node (lf 12819292319) (lf 1103478675661520916) (lf 12819292319) (lf 12819292319)) (lf 1810651) (lf 3326247)))) (node (node (node (node (lf 548869) (lf 3506485) (lf 548869) (lf 548869)) (node (lf 1286297) (lf 1026906483659030556) (lf 1286297) (lf 1286297)) (node (lf 14161600707) (lf 1103492971191943216) (lf 14161600707) (lf 14161600707)) (lf 1826975)) (node (node (lf 80999653353768227677749252) (lf 3277151) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 9150611980239078457396) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166964745) (lf 8191020978444014092300) (lf 48933166964745) (lf 48933166964745)) (lf 66527500755017)) (node (node (lf 14161207443) (lf 12214255627) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 8634031095177303195712) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871693) (lf 1071939182068957206) (lf 130305886871693) (lf 130305886871693)) (lf 2007219)) (node (node (lf 10268876937) (lf 9150449835259330035736) (lf 10268876937) (lf 10268876937)) (node (lf 1414164371814563866) (lf 9150621005030519259220) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1531272257522401300) (lf 8781695121958818873412) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3277119) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 9150422824656682041388) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115943860034904068) (lf 134703462678598) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15369789603)) (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 112162400469046) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 855760899175546892) (lf 114912455614601) (lf 114912455614601)) (lf 61030076604459)) (node (node (lf 117110136283283) (lf 14630469643) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387139475112869908) (lf 9150639008433912496192) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 7449747535) (lf 91265371144230) (lf 7449747535) (lf 7449747535)) (lf 7986798679)) (node (node (lf 120409073901723) (lf 1026904284635775000) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 9150639022727563657306) (lf 12685107357) (lf 12685107357)) (lf 66526426882121) (lf 3178773))) (node (node (node (lf 1155205) (lf 3195211) (lf 1155205) (lf 1155205)) (node (lf 10846928735012479320070) (lf 8412535051706494795828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182341) (lf 693629115311538184) (lf 125908377182341) (lf 125908377182341)) (lf 15906676933)) (node (node (lf 1695879) (lf 3506547) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 9150639002936354357302) (lf 7449485359) (lf 7449485359)) (node (lf 99740291179273090748661770) (lf 936830091722686484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1071985919098699946)) (node (node (lf 1237015) (lf 7822122132363240767512) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 119860189937736) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16040845519) (lf 1044931877552980016) (lf 16040845519) (lf 16040845519)) (lf 136905708437736)) (node (node (lf 86322065875085) (lf 94568469331996) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405487) (lf 134699301666824) (lf 106115691405487) (lf 106115691405487)) (lf 1558297154224209946) (lf 3244315))) (node (node (node (lf 9739988966106397196292) (lf 3490133) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815463) (lf 8412616116499787612212) (lf 15637815463) (lf 15637815463)) (node (lf 127007083520195) (lf 8560181037701221892104) (lf 127007083520195) (lf 127007083520195)) (lf 131407143526599)) (node (node (lf 1187977) (lf 900803497418096664) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 12482953274) (lf 16040583343) (lf 16040583343)) (node (lf 1679437) (lf 8560036930209727168534) (lf 1679437) (lf 1679437)) (lf 131407411994799)) (node (node (lf 1253401) (lf 9150395792063801491480) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 125358016593996) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728595) (lf 1044949469739221048) (lf 1728595) (lf 1728595)) (lf 16510730430)) (node (node (lf 1302679) (lf 7379562406379015110684) (lf 1302679) (lf 1302679)) (node (lf 4362592313) (lf 1103496267847827476) (lf 4362592313) (lf 4362592313)) (lf 1810645) (lf 3260715)))) (node (node (node (node (lf 548875) (lf 3522871) (lf 548875) (lf 548875)) (node (lf 12953264273) (lf 119857237147676) (lf 12953264273) (lf 12953264273)) (node (lf 8338874188302428700867) (lf 134702925594680) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1827037)) (node (node (lf 112709673787525) (lf 3375461) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167022243) (lf 9150639001836842729524) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120437257) (lf 675616913677795340) (lf 44535120437257) (lf 44535120437257)) (lf 1621361843598311496)) (node (node (lf 1220629) (lf 900825487650652224) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 1026926274868330560) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 84668301377562) (lf 121509793800333) (lf 121509793800333)) (lf 1859795)) (node (node (lf 50031738740763) (lf 9150485864056349065240) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 14630469718) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003002017000365523092) (lf 1044946171204403274) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 1876131) (lf 9150485875051465343020) (lf 1876131) (lf 1876131)) (node (lf 117111747289283) (lf 1103509466014089296) (lf 117111747289283) (lf 117111747289283)) (lf 15772442819)) (node (node (lf 385035) (lf 3506539) (lf 385035) (lf 385035)) (node (lf 15906218155) (lf 9150539923744552026166) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 7305766414088694906892) (lf 128106595131529) (lf 128106595131529)) (lf 1630361895557480490)) (node (node (lf 117108257235077) (lf 15435874315) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170901) (lf 112163608428616) (lf 12148170901) (lf 12148170901)) (node (lf 6375989319) (lf 855775194571587622) (lf 6375989319) (lf 6375989319)) (lf 16712130791)) (node (node (lf 981886983952629915) (lf 1116976278525362200) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058221) (lf 128658162139236) (lf 12685058221) (lf 12685058221)) (lf 66526426865689) (lf 3326229))) (node (node (node (lf 1613957) (lf 3440973) (lf 1613957) (lf 1613957)) (node (lf 12282290339) (lf 102266661453876) (lf 12282290339) (lf 12282290339)) (node (lf 8412670170696942895236) (lf 891787497708126216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 61029942616103)) (node (node (lf 927837191354318982) (lf 3408249) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 9150449853951027707962) (lf 4228243495) (lf 4228243495)) (node (lf 129206509478091) (lf 7453367392674450538516) (lf 129206509478091) (lf 129206509478091)) (lf 15906676941)) (node (node (lf 47832447049751) (lf 85772107743256) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 9150611991234194735176) (lf 135802505322663) (lf 135802505322663)) (node (lf 12396576851988690042896) (lf 1044939574134423608) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2007277)) (node (node (lf 12684861581) (lf 810733700605444124) (lf 12684861581) (lf 12684861581)) (node (lf 12953575599) (lf 1103496267042521096) (lf 12953575599) (lf 12953575599)) (lf 122610245066955) (lf 3440925))) (node (node (node (lf 9740205143287027277830) (lf 3424599) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1908873) (lf 954862082821095476) (lf 1908873) (lf 1908873)) (node (lf 1035937878814244998) (lf 5534689831825006821388) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 135805726941351)) (node (node (lf 1712273) (lf 10469212171) (lf 1712273) (lf 1712273)) (node (lf 1369121227842879504) (lf 9150611983537613340730) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 44535388872717) (lf 891795194289520662) (lf 44535388872717) (lf 44535388872717)) (lf 16040911023)) (node (node (lf 31337759301641) (lf 8412535036313332006936) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524816023605) (lf 9150639015030982262860) (lf 66524816023605) (lf 66524816023605)) (node (lf 14698586323) (lf 1044957166320730168) (lf 14698586323) (lf 14698586323)) (lf 991297)) (node (node (lf 12819095707) (lf 105563585773596) (lf 12819095707) (lf 12819095707)) (node (lf 12953575601) (lf 134700241453078) (lf 12953575601) (lf 12953575601)) (lf 14832803997) (lf 3457325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864778000343957648) (lf 9150620974244193681436) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 55530505183301) (lf 16442392632) (lf 55530505183301) (lf 55530505183301)) (lf 1859683)) (node (node (lf 112711552835717) (lf 3506533) (lf 112711552835717) (lf 112711552835717)) (node (lf 1053944578930204834) (lf 7822284278442500816950) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57730333810761) (lf 7305604284502109274124) (lf 57730333810761) (lf 57730333810761)) (lf 136904835915977)) (node (node (lf 46732801187861) (lf 13422878792) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 8634058116775067467840) (lf 12550856883) (lf 12550856883)) (node (lf 8707800064226900869260) (lf 1044919782925336602) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2040053)) (node (node (lf 87421711769747) (lf 954846689658306584) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844221098) (lf 15435874390) (lf 855787295844221098) (lf 855787295844221098)) (lf 48934106488855) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 1417349) (lf 1116987273641639980) (lf 1417349) (lf 1417349)) (node (lf 125907840344261) (lf 1103512766159634536) (lf 125907840344261) (lf 125907840344261)) (lf 57731139264581)) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 1116992771199778870) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560226109437932765320) (lf 909804096448970764) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131407411962059)) (node (node (lf 117110136348821) (lf 1117021359509012586) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638441930791) (lf 8412670170690432434248) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027448519) (lf 7453277332776530870314) (lf 14027448519) (lf 14027448519)) (lf 16577781943)) (node (node (lf 15944730714125) (lf 8634103130781108699160) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 136354877866086) (lf 1564735) (lf 1564735)) (lf 103972048106303450790821912) (lf 3277079))) (node (node (node (lf 319495) (lf 3211601) (lf 319495) (lf 319495)) (node (lf 15503646887) (lf 864790090273521716) (lf 15503646887) (lf 15503646887)) (node (lf 56630687899719) (lf 999873890375630856) (lf 56630687899719) (lf 56630687899719)) (lf 65428391780423)) (node (node (lf 5435957261) (lf 3506553) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 8486403096093294919738) (lf 11879702695) (lf 11879702695)) (node (lf 129206509461699) (lf 936830092259754004) (lf 129206509461699) (lf 129206509461699)) (lf 1957999)) (node (node (lf 84023517546408279781031942) (lf 6715425574329711493144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161190) (lf 9150639012831959007304) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 114912858317001) (lf 936857579513495608) (lf 114912858317001) (lf 114912858317001)) (lf 1941693)) (node (node (lf 1302559) (lf 9150395794262824747036) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 1103463281961631756) (lf 12819325111) (lf 12819325111)) (lf 999920078253867162) (lf 3211559))) (node (node (node (lf 13490135177) (lf 3342681) (lf 13490135177) (lf 13490135177)) (node (lf 58826892337187) (lf 9150539922645040398388) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535120453701) (lf 6493920523659648335884) (lf 44535120453701) (lf 44535120453701)) (lf 9076870068535266394278)) (node (node (lf 1812111379) (lf 819754097288069172) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 900825484362317888) (lf 106114751783085) (lf 106114751783085)) (node (lf 1495239061920055308) (lf 1044917583901818902) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 974899)) (node (node (lf 48929945329673) (lf 837753099346460696) (lf 48929945329673) (lf 48929945329673)) (node (lf 11511308765289750364184) (lf 1035944469373567060) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 14698569875) (lf 7674737355146901635140) (lf 14698569875) (lf 14698569875)) (lf 3260675)) (node (node (lf 14966841503) (lf 109961632350236) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 134701314932774) (lf 4765294659) (lf 4765294659)) (lf 12913148743045081579550) (lf 3211569))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 90117) (lf 90117)) (node (lf 1581215) (lf 8486457122796149047324) (lf 1581215) (lf 1581215)) (node (lf 14161584323) (lf 134701986021424) (lf 14161584323) (lf 14161584323)) (lf 1827035)) (node (node (lf 614411) (lf 3490139) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 119858847760436) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874311) (lf 7453151215494289850380) (lf 57729796874311) (lf 57729796874311)) (lf 1908841)) (node (node (lf 14161191059) (lf 864791193073483830) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 954868679890862144) (lf 12953460881) (lf 12953460881)) (node (lf 121509793849541) (lf 909809594007109654) (lf 121509793849541) (lf 121509793849541)) (lf 2023669)) (node (node (lf 10268893333) (lf 864774697110732824) (lf 10268893333) (lf 10268893333)) (node (lf 32439015923739) (lf 125358553464916) (lf 32439015923739) (lf 32439015923739)) (node (lf 1531272257522515988) (lf 8560226106682844512324) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3383707))) (node (node (node (lf 1204359) (lf 3162431) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 9150395803058917769260) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 134703328460868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15504023779)) (node (node (lf 918828892453732493) (lf 3228009) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1351106279510458380) (lf 9150449851752004452406) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 128106595147973) (lf 7453250294686092181516) (lf 128106595147973) (lf 128106595147973)) (lf 16712016073)) (node (node (lf 117108257235091) (lf 1117009264881107028) (lf 117108257235091) (lf 117108257235091)) (node (lf 6863008549520194945170) (lf 126456722931776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465227) (lf 891803990382542886) (lf 5436465227) (lf 5436465227)) (lf 8121147495)) (node (node (lf 120409073885339) (lf 116558433779736) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559227) (lf 125358956118106) (lf 12953559227) (lf 12953559227)) (lf 48934106603593) (lf 3260687))) (node (node (node (lf 1122437) (lf 3293511) (lf 1122437) (lf 1122437)) (node (lf 15369412741) (lf 136350985551916) (lf 15369412741) (lf 15369412741)) (node (lf 125908377247941) (lf 675614714654539784) (lf 125908377247941) (lf 125908377247941)) (lf 15369789637)) (node (node (lf 1695889) (lf 3391859) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 126456051843126) (lf 3288719403) (lf 3288719403)) (node (lf 50033081294923) (lf 765693304271880212) (lf 50033081294923) (lf 50033081294923)) (lf 1071986469458690218)) (node (node (lf 7822230218758660702340) (lf 6715317487938654404632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65425170161703) (lf 1117002666804428872) (lf 65425170161703) (lf 65425170161703)) (node (lf 16040714443) (lf 1044928579018358826) (lf 16040714443) (lf 16040714443)) (lf 8120901689)) (node (node (lf 10537361557) (lf 128653061865496) (lf 10537361557) (lf 10537361557)) (node (lf 11732417495893667069982) (lf 1103473177297993736) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 50033349713947) (lf 3522841))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (node (lf 1368201) (lf 9150449850652492824628) (lf 1368201) (lf 1368201)) (node (lf 98531217821735768226848774) (lf 8560172030501967134728) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407277777063)) (node (node (lf 1187981) (lf 3383707) (lf 1187981) (lf 1187981)) (node (lf 16040452267) (lf 954865381355978810) (lf 16040452267) (lf 16040452267)) (node (lf 1053962173398221003) (lf 8559982887014198624278) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 13503516619794991923246)) (node (node (lf 819738705199775878) (lf 8412526029114077249560) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35737953558581) (lf 1117004865827684428) (lf 35737953558581) (lf 35737953558581)) (node (lf 14027432081) (lf 111056580591672) (lf 14027432081) (lf 14027432081)) (lf 16577716415)) (node (node (lf 6375596055) (lf 9150404801462079504412) (lf 6375596055) (lf 6375596055)) (node (lf 7084410014100092207262) (lf 134700106973204) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 14832853205) (lf 3162411)))) (node (node (node (node (lf 155655) (lf 3522869) (lf 155655) (lf 155655)) (node (lf 12953297041) (lf 1053928081825906716) (lf 12953297041) (lf 12953297041)) (node (lf 15235342531) (lf 1103496269726875696) (lf 15235342531) (lf 15235342531)) (lf 14967070927)) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082649251) (lf 126455917625396) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729259986953) (lf 8559955859918876213260) (lf 57729259986953) (lf 57729259986953)) (lf 66527500738633)) (node (node (lf 12013756563) (lf 1116992772206690358) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 116561118134336) (lf 3959857203) (lf 3959857203)) (node (lf 130306155323589) (lf 747682204297248794) (lf 130306155323589) (lf 130306155323589)) (lf 2023651)) (node (node (lf 84122707067016) (lf 7822320290746845429784) (lf 84122707067016) (lf 84122707067016)) (node (lf 1414162721943142426) (lf 128657088397396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 117112149942421) (lf 936857580050448454) (lf 117112149942421) (lf 117112149942421)) (lf 3260681))) (node (node (node (lf 1597587) (lf 3309887) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 105564659515436) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342723) (lf 1103509465343000646) (lf 112713432342723) (lf 112713432342723)) (lf 15772475619)) (node (node (lf 385041) (lf 3391851) (lf 385041) (lf 385041)) (node (lf 130304007577771) (lf 9150503894947532996662) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 882782497342423052) (lf 128106595147913) (lf 128106595147913)) (lf 1630363545429098570)) (node (node (lf 99516339658901) (lf 1117012563415990362) (lf 99516339658901) (lf 99516339658901)) (node (lf 169328347856916) (lf 136352327729216) (lf 169328347856916) (lf 169328347856916)) (node (lf 5302214727) (lf 999890383050047526) (lf 5302214727) (lf 5302214727)) (lf 7986798647)) (node (node (lf 120409073868947) (lf 1035911484024733720) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559221) (lf 136354072559706) (lf 12953559221) (lf 12953559221)) (lf 48934106505241) (lf 3195157))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 8486322028001467220020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172896167502018) (lf 747672308692598792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9003074085041039229124)) (node (node (lf 1433759) (lf 3539315) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 136351656640566) (lf 3154468903) (lf 3154468903)) (node (lf 99740291233317385855918090) (lf 81369766494228) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 15906726117)) (node (node (lf 30238650343447) (lf 702645110525100056) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841255) (lf 9150566955237920948296) (lf 105015642841255) (lf 105015642841255)) (node (lf 8781650092566125297862) (lf 1044931877553242160) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712122612)) (node (node (lf 10537312397) (lf 9150359765465805717532) (lf 10537312397) (lf 10537312397)) (node (lf 106115691405471) (lf 1103489669972656136) (lf 106115691405471) (lf 106115691405471)) (lf 1558295504352788506) (lf 3277083))) (node (node (node (lf 79791760533807327459983364) (lf 3539285) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637733513) (lf 109963242962996) (lf 15637733513) (lf 15637733513)) (node (lf 127007486189767) (lf 936823495189987336) (lf 127007486189767) (lf 127007486189767)) (lf 131407143526567)) (node (node (lf 11879456905) (lf 83571944112152) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 1116994970223034426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921925) (lf 765694403783507990) (lf 44535388921925) (lf 44535388921925)) (lf 16040943823)) (node (node (lf 13745439023113) (lf 7084369463003828371480) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023607) (lf 9150611993433217990732) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839167571) (lf 122052099637304) (lf 5839167571) (lf 5839167571)) (lf 16510599358)) (node (node (lf 1564831) (lf 864776896133988380) (lf 1564831) (lf 1564831)) (node (lf 4362543153) (lf 134700107235348) (lf 4362543153) (lf 4362543153)) (lf 1810637) (lf 3309867)))) (node (node (node (node (lf 286739) (lf 3277113) (lf 286739) (lf 286739)) (node (lf 1253521) (lf 125354795368476) (lf 1253521) (lf 1253521)) (node (lf 1613893) (lf 134703328297016) (lf 1613893) (lf 1613893)) (lf 1827025)) (node (node (lf 95118293082253) (lf 3391845) (lf 95118293082253) (lf 95118293082253)) (node (lf 837765199746654370) (lf 136351522422836) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57730333745221) (lf 7453160222693544607756) (lf 57730333745221) (lf 57730333745221)) (lf 1621361843598295112)) (node (node (lf 29139004497941) (lf 12886007872) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 1035933474257289280) (lf 12550840499) (lf 12550840499)) (node (lf 130305886822541) (lf 1044919782925074458) (lf 130305886822541) (lf 130305886822541)) (lf 1859763)) (node (node (lf 85231410240267290920763402) (lf 8633995044390051610648) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 1117012562409111638) (lf 105015911276699) (lf 105015911276699)) (node (lf 1098999269653250196) (lf 1044949469739286608) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195149))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 15369347235) (lf 116559775957036) (lf 15369347235) (lf 15369347235)) (node (lf 125907840311491) (lf 134705073340504) (lf 125907840311491) (lf 125907840311491)) (lf 15772442787)) (node (node (lf 647179) (lf 3539307) (lf 647179) (lf 647179)) (node (lf 130303739125901) (lf 1026920777310191670) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 7453340366678639755276) (lf 128107132035209) (lf 128107132035209)) (lf 131407546245323)) (node (node (lf 117110136316053) (lf 1117019160485757030) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058197) (lf 9150503904843137646664) (lf 12685058197) (lf 12685058197)) (node (lf 7449731143) (lf 8560145025396877279270) (lf 7449731143) (lf 7449731143)) (lf 16712130743)) (node (node (lf 981886983818403986) (lf 8634058094784834912280) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685058205) (lf 9150639028225121796196) (lf 12685058205) (lf 12685058205)) (lf 66526426767385) (lf 3162391))) (node (node (node (lf 1105927) (lf 3457357) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 9150422829054728552500) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172895966150788) (lf 909801896486043656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 57731273252903)) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 7822320309438543102010) (lf 7449468967) (lf 7449468967)) (node (lf 120410282221763) (lf 7674728321559367811092) (lf 120410282221763) (lf 120410282221763)) (lf 15906676909)) (node (node (lf 84022336846697872777953286) (lf 9150287705672744402968) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 8634112164368642523208) (lf 135802505322647) (lf 135802505322647)) (node (lf 1513254010252525584) (lf 891820483057057848) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 2007261)) (node (node (lf 14832345229) (lf 8412526031313100505116) (lf 14832345229) (lf 14832345229)) (node (lf 12953575583) (lf 134699301928968) (lf 12953575583) (lf 12953575583)) (lf 122610245066907) (lf 3473693))) (node (node (node (lf 10268778629) (lf 3178841) (lf 10268778629) (lf 10268778629)) (node (lf 15637815433) (lf 8412670159695316156468) (lf 15637815433) (lf 15637815433)) (node (lf 1035941177416278150) (lf 5682263784414951669772) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 131407143297191)) (node (node (lf 14027202705) (lf 1116978478555529244) (lf 14027202705) (lf 14027202705)) (node (lf 1369129474381430800) (lf 126456320278586) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1495239061920104516) (lf 909809593067438102) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1076488969238724782)) (node (node (lf 48929945346057) (lf 100065759117336) (lf 48929945346057) (lf 48929945346057)) (node (lf 66524279119897) (lf 136353133035596) (lf 66524279119897) (lf 66524279119897)) (node (lf 14295916739) (lf 1071984262045827128) (lf 14295916739) (lf 14295916739)) (lf 3187075)) (node (node (lf 14966579355) (lf 9150449837458353291292) (lf 14966579355) (lf 14966579355)) (node (lf 12953559217) (lf 1103478676064174106) (lf 12953559217) (lf 12953559217)) (lf 14832738461) (lf 3506477)))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 128653330300956) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 134705744511032) (lf 55531042054213) (lf 55531042054213)) (lf 6913040483)) (node (node (lf 112711552966797) (lf 3539301) (lf 112711552966797) (lf 112711552966797)) (node (lf 1053944579064422562) (lf 864791189785149494) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48933703852041) (lf 7453178237092054122508) (lf 48933703852041) (lf 48933703852041)) (lf 16712016103)) (node (node (lf 83417800140907063963435012) (lf 1117002667811340360) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 119859653066816) (lf 12282388643) (lf 12282388643)) (node (lf 8707854109071898132620) (lf 765703199876530214) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007269)) (node (node (lf 102815008792731) (lf 8043735262827291246616) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 1117019159478976598) (lf 855787295844221082) (lf 855787295844221082)) (lf 52232641372183) (lf 3326221))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 1876141) (lf 125355869110316) (lf 1876141) (lf 1876141)) (node (lf 112713432342661) (lf 5460866824533992112136) (lf 112713432342661) (lf 112713432342661)) (lf 1603338648727339076)) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12684992653) (lf 119858981978166) (lf 12684992653) (lf 12684992653)) (node (lf 1044945627757707400) (lf 1044912086343942156) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 131407411962027)) (node (node (lf 117110136283269) (lf 16643981319) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930775) (lf 116561655005256) (lf 34638441930775) (lf 34638441930775)) (node (lf 14966989007) (lf 891806189405798442) (lf 14966989007) (lf 14966989007)) (lf 2039929)) (node (node (lf 156132597514260) (lf 125354526933016) (lf 156132597514260) (lf 156132597514260)) (node (lf 35738356244535) (lf 136355146301546) (lf 35738356244535) (lf 35738356244535)) (lf 12691900403601495359512) (lf 3293463))) (node (node (node (lf 581639) (lf 3244369) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 8412580087702768582708) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687883331) (lf 1044909887320424456) (lf 56630687883331) (lf 56630687883331)) (lf 61029808136231)) (node (node (lf 3288473609) (lf 3539321) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 109963645616186) (lf 12819243183) (lf 12819243183)) (node (lf 129207314800843) (lf 1044916484390453268) (lf 129207314800843) (lf 129207314800843)) (lf 1648378493627318318)) (node (node (lf 100615582834835) (lf 7084360455804573614104) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220161174) (lf 136352864600136) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14027448525) (lf 108857557303352) (lf 14027448525) (lf 14027448525)) (lf 1810621)) (node (node (lf 2080595991) (lf 7084369465202851627036) (lf 2080595991) (lf 2080595991)) (node (lf 12819325103) (lf 1103478675124649996) (lf 12819325103) (lf 12819325103)) (lf 999920078253801626) (lf 3227943))) (node (node (node (lf 7379382255801213173892) (lf 3359067) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 1035926877187522612) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964805) (lf 666609714423037964) (lf 48933166964805) (lf 48933166964805)) (lf 8781695141208057757862)) (node (node (lf 1812127763) (lf 864790093561856052) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 8633977051981774651456) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082885) (lf 855766398478565398) (lf 114912724082885) (lf 114912724082885)) (lf 811091)) (node (node (lf 48932092846101) (lf 102264782405656) (lf 48932092846101) (lf 48932092846101)) (node (lf 11511308769138242404376) (lf 14227783764) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 981901281160872082) (lf 891820484265033796) (lf 981901281160872082) (lf 981901281160872082)) (lf 3318163)) (node (node (lf 12953313437) (lf 9150485866255372320796) (lf 12953313437) (lf 12953313437)) (node (lf 5033730115) (lf 1103489671985922086) (lf 5033730115) (lf 5033730115)) (lf 1576312102422429726) (lf 3244337))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 155653) (lf 155653)) (node (lf 10537345169) (lf 116558702215196) (lf 10537345169) (lf 10537345169)) (node (lf 15235326147) (lf 1103489672657010736) (lf 15235326147) (lf 15235326147)) (lf 14967070879)) (node (node (lf 1155085) (lf 3162463) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 9150566944242804670516) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120453641) (lf 7674512144379207122956) (lf 44535120453641) (lf 44535120453641)) (lf 66527500755045)) (node (node (lf 10403111059) (lf 1035927978913873974) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 8043735284817523802176) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 112713566560397) (lf 936831191771381782) (lf 112713566560397) (lf 112713566560397)) (lf 2007267)) (node (node (lf 84122774184073) (lf 8412580072309605793816) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814629418) (lf 9150611997831264501844) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12544182333624451366932) (lf 1044942872669519940) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3178761))) (node (node (node (lf 1335431) (lf 3211583) (lf 1335431) (lf 1335431)) (node (lf 1859747) (lf 100067101294636) (lf 1859747) (lf 1859747)) (node (lf 97926681079912863791333380) (lf 1103509465208782916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15772459235)) (node (node (lf 918828892453707908) (lf 3309929) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 164929764409356) (lf 109963377180726) (lf 164929764409356) (lf 164929764409356)) (node (lf 110514274869385) (lf 7305703363693911605260) (lf 110514274869385) (lf 110514274869385)) (lf 1117020816129425608)) (node (node (lf 99516339626131) (lf 1106006) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 9150620994035402981440) (lf 1482805) (lf 1482805)) (node (lf 5436465223) (lf 909818389160460326) (lf 5436465223) (lf 5436465223)) (lf 8121147479)) (node (node (lf 102815008776339) (lf 9150539907251877609496) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107381) (lf 126458467762266) (lf 12685107381) (lf 12685107381)) (lf 66526426882133) (lf 3293455))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631024772) (lf 7822239241346715402292) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 117111747289221) (lf 675614716802023432) (lf 117111747289221) (lf 117111747289221)) (lf 15906709733)) (node (node (lf 1302663) (lf 3424627) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 9150620988537844842550) (lf 3288719399) (lf 3288719399)) (node (lf 58829979623499) (lf 792714902036152340) (lf 58829979623499) (lf 58829979623499)) (lf 1071986469458493610)) (node (node (lf 7822230220957683957892) (lf 7084252369413516525592) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 8412697192288196706376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14966972615) (lf 891809487940681776) (lf 14966972615) (lf 14966972615)) (lf 66527500640313)) (node (node (lf 10537361549) (lf 9150638986443679940632) (lf 10537361549) (lf 10537361549)) (node (lf 11732412989545260630046) (lf 1103475376321282056) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1558297154224275530) (lf 3162395))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 1908903) (lf 7822320306140008218676) (lf 1908903) (lf 1908903)) (node (lf 98531217821735768159698950) (lf 7674737322161552801800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 135805324288199)) (node (node (lf 11879456909) (lf 9060401163) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (node (lf 1053962173263995074) (lf 747680005273993238) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16040943847)) (node (node (lf 819742003801809030) (lf 8486313005409049673752) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 31339772813337) (lf 119860458373196) (lf 31339772813337) (lf 31339772813337)) (node (lf 14027399313) (lf 1044946171204288568) (lf 14027399313) (lf 14027399313)) (lf 16040845503)) (node (node (lf 6375858207) (lf 837755298369716252) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 1103489670777962516) (lf 1581121) (lf 1581121)) (lf 14832853197) (lf 3195179)))) (node (node (node (node (lf 155659) (lf 3359031) (lf 155659) (lf 155659)) (node (lf 1286289) (lf 10469687324) (lf 1286289) (lf 1286289)) (node (lf 14161633475) (lf 134701986283568) (lf 14161633475) (lf 14161633475)) (lf 14967070879)) (node (node (lf 81000834017446539126980612) (lf 3342687) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361715875) (lf 9150620987438333214772) (lf 129204361715875) (lf 129204361715875)) (node (lf 48933703852101) (lf 8781316788803793485836) (lf 48933703852101) (lf 48933703852101)) (lf 1621353597059760200)) (node (node (lf 14161240211) (lf 12482723851) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 9150539929242110165056) (lf 3557187619) (lf 3557187619)) (node (lf 114912724033677) (lf 765696602806763546) (lf 114912724033677) (lf 114912724033677)) (lf 2023635)) (node (node (lf 1269787) (lf 900803494129762328) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 9150639019429028773972) (lf 105016045559979) (lf 105016045559979)) (node (lf 1098999269653364932) (lf 8560226107782356140102) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3293449))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 1417379) (lf 9150449846254446313516) (lf 1417379) (lf 1417379)) (node (lf 117111478853827) (lf 1103509465611436106) (lf 117111478853827) (lf 117111478853827)) (lf 15504007363)) (node (node (lf 647185) (lf 3441003) (lf 647185) (lf 647185)) (node (lf 12684992683) (lf 954863182332723254) (lf 12684992683) (lf 12684992683)) (node (lf 128107132035269) (lf 76971719983116) (lf 128107132035269) (lf 128107132035269)) (lf 1630363545429098538)) (node (node (lf 117108525703317) (lf 15301640203) (lf 117108525703317) (lf 117108525703317)) (node (lf 169328549208084) (lf 7822338331533634011208) (lf 169328549208084) (lf 169328549208084)) (node (lf 6375989323) (lf 1044926379994841126) (lf 6375989323) (lf 6375989323)) (lf 7986667575)) (node (node (lf 837756402579759250) (lf 1053925882802651160) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953559213) (lf 126459138850916) (lf 12953559213) (lf 12953559213)) (lf 66526426882073) (lf 3227925))) (node (node (node (lf 1220741) (lf 3342667) (lf 1220741) (lf 1220741)) (node (lf 10847144912193109417990) (lf 100067638165556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7822338331541218279556) (lf 765686707202113544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1892455)) (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 8633941019886220738618) (lf 4228243499) (lf 4228243499)) (node (lf 99740291233317385788735498) (lf 999880487445397524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15906726093)) (node (node (lf 47832447000599) (lf 8412417942723020161048) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 8486529204579442917448) (lf 105015642841239) (lf 105015642841239)) (node (lf 1712209) (lf 891817184522125368) (lf 1712209) (lf 1712209)) (lf 136905708437736)) (node (node (lf 12684861589) (lf 7084360458003596869660) (lf 12684861589) (lf 12684861589)) (node (lf 12953575611) (lf 1103490769484300296) (lf 12953575611) (lf 12953575611)) (lf 122610379350219) (lf 3293467))) (node (node (node (lf 9740205138888510980100) (lf 3359063) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450121) (lf 112162266251316) (lf 1450121) (lf 1450121)) (node (lf 927851487757353094) (lf 8560226073697495678984) (lf 927851487757353094) (lf 927851487757353094)) (lf 127008828350631)) (node (node (lf 14026940553) (lf 10201653272) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 765694405930991638) (lf 44535388921869) (lf 44535388921869)) (lf 16040943791)) (node (node (lf 31337759301653) (lf 7822239225953552613400) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279136281) (lf 126457528238156) (lf 66524279136281) (lf 66524279136281)) (node (lf 6107603027) (lf 127550328864824) (lf 6107603027) (lf 6107603027)) (lf 15973728446)) (node (node (lf 1826975) (lf 8412580074508629049372) (lf 1826975) (lf 1826975)) (node (lf 106115691421873) (lf 1103509461987557396) (lf 106115691421873) (lf 106115691421873)) (lf 1810589) (lf 3375405)))) (node (node (node (node (lf 548883) (lf 3309881) (lf 548883) (lf 548883)) (node (lf 1581209) (lf 9150611967044938924060) (lf 1581209) (lf 1581209)) (node (lf 55530505150531) (lf 134703462531128) (lf 55530505150531) (lf 55530505150531)) (lf 1810641)) (node (node (lf 112711552868493) (lf 3424613) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053937981860438178) (lf 102266795671606) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 48933166948361) (lf 6125012663782550487052) (lf 48933166948361) (lf 48933166948361)) (lf 128108608659657)) (node (node (lf 46731190542357) (lf 12885426187) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 12885606464) (lf 12148170915) (lf 12148170915)) (node (lf 8707854109071898132676) (lf 8560172040397571784730) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1728691)) (node (node (lf 85232590831888008332066826) (lf 112160387203096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 15301640278) (lf 105015911211163) (lf 105015911211163)) (lf 52232775721031) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 15369412771) (lf 9150539918246993887276) (lf 15369412771) (lf 15369412771)) (node (lf 125908377182403) (lf 134705744511064) (lf 125908377182403) (lf 125908377182403)) (lf 8634112179769926238370)) (node (node (lf 385055) (lf 3162479) (lf 385055) (lf 385055)) (node (lf 12685025453) (lf 1035927976699150390) (lf 12685025453) (lf 12685025453)) (node (lf 1044949476249747652) (lf 882782498684698636) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 131407546245291)) (node (node (lf 99516339626117) (lf 15704580202) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098981675319574676) (lf 954873077937373256) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7449862223) (lf 8560172046994641551398) (lf 7449862223) (lf 7449862223)) (lf 2023655)) (node (node (lf 981886983952621714) (lf 119856968712216) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12684992669) (lf 136354743648356) (lf 12684992669) (lf 12684992669)) (lf 12691900403601495457864) (lf 3211543))) (node (node (node (lf 73735) (lf 3490125) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 7527136372163099492404) (lf 12282355879) (lf 12282355879)) (node (lf 8412670172896167501956) (lf 936823494652919816) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 61029808365607)) (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 900822185827434554) (lf 7449600047) (lf 7449600047)) (node (lf 129206375243971) (lf 8560172037099036901396) (lf 129206375243971) (lf 129206375243971)) (lf 15906480301)) (node (node (lf 84023517438318590189256710) (lf 94568200896536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135801968320663) (lf 126457259802696) (lf 135801968320663) (lf 135801968320663)) (node (lf 1513254010252492816) (lf 107758045659192) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2007229)) (node (node (lf 103914386137229) (lf 8486313007608072929308) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911309487) (lf 1103509461182251016) (lf 105015911309487) (lf 105015911309487)) (lf 122610245001371) (lf 3490077))) (node (node (node (lf 13490004101) (lf 3227993) (lf 13490004101) (lf 13490004101)) (node (lf 127555161342088) (lf 8486457135990288580660) (lf 127555161342088) (lf 127555161342088)) (node (lf 1035941177349128326) (lf 6124985642184786214924) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 135805189808295)) (node (node (lf 1204243) (lf 11543085067) (lf 1204243) (lf 1204243)) (node (lf 1369129474381414416) (lf 136351925076026) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1495239061920104460) (lf 82469278122006) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 974947)) (node (node (lf 48932092846103) (lf 9150404799263056248856) (lf 48932092846103) (lf 48932092846103)) (node (lf 66524816023577) (lf 981901273039814740) (lf 66524816023577) (lf 66524816023577)) (node (lf 14295916691) (lf 8560172060188781084734) (lf 14295916691) (lf 14295916691)) (lf 3195139)) (node (node (lf 12819095703) (lf 7822320292945868685340) (lf 12819095703) (lf 12819095703)) (node (lf 106115624304816) (lf 1103509462390210586) (lf 106115624304816) (lf 106115624304816)) (lf 1826911) (lf 3522861)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 9150638988642703196188) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 134706147213368) (lf 55531042086981) (lf 55531042086981)) (lf 7181475939)) (node (node (lf 774704907479523460) (lf 3457383) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1417261) (lf 8486367065097252634678) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 8781343810401557757964) (lf 57729796874249) (lf 57729796874249)) (lf 15638257865)) (node (node (lf 83418980732527781374738436) (lf 13690830859) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 9150566950839874437184) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 792724797640802342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007253)) (node (node (lf 120407194837147) (lf 8412670144302153367576) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844155546) (lf 15704342614) (lf 855787295844155546) (lf 855787295844155546)) (lf 103367511432038939215151174) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 1482885) (lf 9150611975841031946284) (lf 1482885) (lf 1482885)) (node (lf 125908377215173) (lf 5534689829625983565832) (lf 125908377215173) (lf 125908377215173)) (lf 195720049893474)) (node (node (lf 1187975) (lf 3342703) (lf 1187975) (lf 1187975)) (node (lf 15906218125) (lf 9150566945342316298294) (lf 15906218125) (lf 15906218125)) (node (lf 1044949476249747592) (lf 675621311724306452) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 131407411765419)) (node (node (lf 6641530511650192507012) (lf 16644104312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 9150539933640156676168) (lf 31339772698647) (lf 31339772698647)) (node (lf 16040730831) (lf 93464394399786) (lf 16040730831) (lf 16040730831)) (lf 8121147497)) (node (node (lf 156132597514252) (lf 9150611964845915668504) (lf 156132597514252) (lf 156132597514252)) (node (lf 35738356211743) (lf 1103458883646619656) (lf 35738356211743) (lf 35738356211743)) (lf 12691900403601361141784) (lf 3326231))) (node (node (node (lf 1122439) (lf 3293521) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 8486367063997741006900) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 7305793433487435923464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 108203214782563847118798918)) (node (node (lf 5435957257) (lf 3187075) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 9150485882748046737466) (lf 16040468655) (lf 16040468655)) (node (lf 129207314768067) (lf 6272586621870053474326) (lf 129207314768067) (lf 129207314768067)) (lf 13503516619794991923246)) (node (node (lf 100615985504407) (lf 7379508360984463310872) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107986125593821334) (lf 116561923440716) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14027448521) (lf 999907975236206648) (lf 14027448521) (lf 14027448521)) (lf 134156258083004)) (node (node (lf 4228112411) (lf 7822239228152575868956) (lf 4228112411) (lf 4228112411)) (node (lf 12819325087) (lf 134699570102284) (lf 12819325087) (lf 12819325087)) (lf 990912328639266970) (lf 3260711))) (node (node (node (lf 106507) (lf 3391835) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 12080300084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259987013) (lf 7010429357724455305228) (lf 57729259987013) (lf 57729259987013)) (lf 9076843046387410583718)) (node (node (lf 10134659219) (lf 900818890580885556) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 109964048269376) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301387) (lf 8560145016600784257046) (lf 121510062301387) (lf 121510062301387)) (lf 811059)) (node (node (lf 48932092846089) (lf 9150422813661565763608) (lf 48932092846089) (lf 48932092846089)) (node (lf 1531963) (lf 1117009263874195540) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 8560181070686570725444) (lf 1744981) (lf 1744981)) (lf 3326211)) (node (node (lf 1302685) (lf 112160655638556) (lf 1302685) (lf 1302685)) (node (lf 5033746499) (lf 1103490771497566246) (lf 5033746499) (lf 5033746499)) (lf 1576312102153994270) (lf 3309873))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 286725) (lf 286725)) (node (lf 12953297049) (lf 9150539909450900865052) (lf 12953297049) (lf 12953297049)) (node (lf 13624729795) (lf 1103490772168654896) (lf 13624729795) (lf 13624729795)) (lf 1827023)) (node (node (lf 42334217805837) (lf 3211615) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204227498147) (lf 125356405981236) (lf 129204227498147) (lf 129204227498147)) (node (lf 57730333745223) (lf 666609716570521612) (lf 57730333745223) (lf 57730333745223)) (lf 57731273498697)) (node (node (lf 12013723795) (lf 12214919222) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 8412670166292385923136) (lf 1466419) (lf 1466419)) (node (lf 121509793849485) (lf 1044917583902081046) (lf 121509793849485) (lf 121509793849485)) (lf 2007251)) (node (node (lf 10268893321) (lf 105563317338136) (lf 10268893321) (lf 10268893321)) (node (lf 1414164371814629402) (lf 126458065109076) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1531270608053633044) (lf 8560289157077627813956) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211529))) (node (node (node (lf 1597575) (lf 3244351) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 9150404810258172526636) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 1103496271203270726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15369789635)) (node (node (lf 139275) (lf 3342697) (lf 139275) (lf 139275)) (node (lf 11879686315) (lf 9150485880549023481910) (lf 11879686315) (lf 11879686315)) (node (lf 128107132035271) (lf 7453277316283856453644) (lf 128107132035271) (lf 128107132035271)) (lf 1925227)) (node (node (lf 117108525670547) (lf 136348502523990) (lf 117108525670547) (lf 117108525670547)) (node (lf 169328549208114) (lf 128655746220096) (lf 169328549208114) (lf 169328549208114)) (node (lf 6376005711) (lf 936839987327336486) (lf 6376005711) (lf 6376005711)) (lf 8121147447)) (node (node (lf 120407194820755) (lf 981868287690981400) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107373) (lf 128657491050586) (lf 12685107373) (lf 12685107373)) (lf 48934106603545) (lf 3326223))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 819754093999734836) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 693629113164054536) (lf 125907840311429) (lf 125907840311429)) (lf 15638241477)) (node (node (lf 1433735) (lf 3473779) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 128655075131446) (lf 4228259887) (lf 4228259887)) (node (lf 99739700883462732043010058) (lf 891794094777892884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1062978719843958954)) (node (node (lf 7822230220957885309060) (lf 7379400274593406222360) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 8486484168583169130568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16040714439) (lf 96762929283120) (lf 16040714439) (lf 16040714439)) (lf 13872496543862660726840)) (node (node (lf 12684861595) (lf 136349643374616) (lf 12684861595) (lf 12684861595)) (node (lf 106115691405495) (lf 1103478674856214536) (lf 106115691405495) (lf 106115691405495)) (lf 1558297154224275482) (lf 3195163))) (node (node (node (lf 40133852209157) (lf 3473749) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879637129) (lf 900818887292551220) (lf 11879637129) (lf 11879637129)) (node (lf 113812943986883) (lf 891787498916200456) (lf 113812943986883) (lf 113812943986883)) (lf 128108608413863)) (node (node (lf 14026940557) (lf 819738704125280280) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 9150539925943575281722) (lf 16040452263) (lf 16040452263)) (node (lf 1053962173398212802) (lf 747680007421476886) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 131407411994831)) (node (node (lf 819742003734659206) (lf 98966247473176) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524279136309) (lf 9150566957436944203852) (lf 66524279136309) (lf 66524279136309)) (node (lf 941365585509941392) (lf 114355115524152) (lf 941365585509941392) (lf 941365585509941392)) (lf 16510730462)) (node (node (lf 1302683) (lf 102265050841116) (lf 1302683) (lf 1302683)) (node (lf 35738356228145) (lf 1103490770289606676) (lf 35738356228145) (lf 35738356228145)) (lf 14832853149) (lf 3244331)))) (node (node (node (node (lf 286731) (lf 3408183) (lf 286731) (lf 286731)) (node (lf 1581213) (lf 1116978477548617756) (lf 1581213) (lf 1581213)) (node (lf 15235375299) (lf 1103509463866605616) (lf 15235375299) (lf 15235375299)) (lf 14967087313)) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129205167055019) (lf 128654940913716) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729796874309) (lf 6124994649384040972300) (lf 57729796874309) (lf 57729796874309)) (lf 13282196222757368004680)) (node (node (lf 7748434236364146507923) (lf 1116994971229945914) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 981890277923536960) (lf 3959873587) (lf 3959873587)) (node (lf 130306155323533) (lf 8560054946807259938842) (lf 130306155323533) (lf 130306155323533)) (lf 2023603)) (node (node (lf 50031738724379) (lf 109961363914776) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559963) (lf 136353669906516) (lf 105016045559963) (lf 105016045559963)) (node (lf 1098999269653364884) (lf 1044943972181147718) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326217))) (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1482915) (lf 109962706092076) (lf 1482915) (lf 1482915)) (node (lf 125907571876035) (lf 134704133767248) (lf 125907571876035) (lf 125907571876035)) (lf 15504007331)) (node (node (lf 253963) (lf 3457387) (lf 253963) (lf 253963)) (node (lf 11611234445) (lf 116560447045686) (lf 11611234445) (lf 11611234445)) (node (lf 114912455598217) (lf 1044912086343680012) (lf 114912455598217) (lf 114912455598217)) (lf 1630363545428901930)) (node (node (lf 99516071190661) (lf 1117018060974129252) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996995733) (lf 8043699260418551283784) (lf 103915996995733) (lf 103915996995733)) (node (lf 7449731147) (lf 1071947978161717286) (lf 7449731147) (lf 7449731147)) (lf 2040055)) (node (node (lf 981871590655615122) (lf 10201251864) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953559197) (lf 9150621013826612281444) (lf 12953559197) (lf 12953559197)) (lf 66526426865737) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 9150404814656219037748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 882780298319167496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 61029942616135)) (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 105565599039546) (lf 7449468971) (lf 7449468971)) (node (lf 120410416455883) (lf 1044916484390191124) (lf 120410416455883) (lf 120410416455883)) (lf 15906726061)) (node (node (lf 47832446984211) (lf 8486204919017992585240) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642742935) (lf 125357748158536) (lf 105015642742935) (lf 105015642742935)) (node (lf 12396576851988690042896) (lf 104459510726712) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16712106216)) (node (node (lf 14832345237) (lf 7379508363183486566428) (lf 14832345237) (lf 14832345237)) (node (lf 12953575607) (lf 1103492968507588616) (lf 12953575607) (lf 12953575607)) (lf 121510733373595) (lf 3375389))) (node (node (node (lf 9740205143286557491204) (lf 3408215) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1908913) (lf 9150503893848021368884) (lf 1908913) (lf 1908913)) (node (lf 8486430125394151096454) (lf 1044909887320686600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 135805726941383)) (node (node (lf 1450129) (lf 1116976279532273688) (lf 1450129) (lf 1450129)) (node (lf 11215908654132681342992) (lf 125356808634426) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 42336231399437) (lf 792716003695263766) (lf 42336231399437) (lf 42336231399437)) (lf 16040911055)) (node (node (lf 48929945346069) (lf 819738700836945944) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953542169) (lf 128656551526476) (lf 35737953542169) (lf 35737953542169)) (node (lf 6107619411) (lf 130849266401336) (lf 6107619411) (lf 6107619411)) (lf 135255903944894)) (node (node (lf 10671579287) (lf 8633941003393546321948) (lf 10671579287) (lf 10671579287)) (node (lf 12953575613) (lf 1103478675795738646) (lf 12953575613) (lf 12953575613)) (lf 14832804045) (lf 3440941)))) (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (node (lf 1581201) (lf 126454307012636) (lf 1581201) (lf 1581201)) (node (lf 46734412161093) (lf 134704133701688) (lf 46734412161093) (lf 46734412161093)) (lf 14899970256)) (node (node (lf 95118293049477) (lf 3457381) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944579064430763) (lf 9150422830154240180278) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 57729259970569) (lf 7231817308207136849932) (lf 57729259970569) (lf 57729259970569)) (lf 15638257893)) (node (node (lf 46732801155093) (lf 1116998269764829248) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 1116998268757917760) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 8560181047596826542106) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1108019663920054450)) (node (node (lf 85232590957989897410068490) (lf 9150503878454858579992) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 1117018059967332438) (lf 102816351084699) (lf 102816351084699)) (lf 52232775720983) (lf 3260685))) (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 1482925) (lf 11543429164) (lf 1482925) (lf 1482925)) (node (lf 117111747322053) (lf 1103509466953613406) (lf 117111747322053) (lf 117111747322053)) (lf 1876069)) (node (node (lf 647199) (lf 3244399) (lf 647199) (lf 647199)) (node (lf 11879686285) (lf 12214517814) (lf 11879686285) (lf 11879686285)) (node (lf 936859236700815496) (lf 8560172032700990390284) (lf 936859236700815496) (lf 936859236700815496)) (lf 130307900137643)) (node (node (lf 117108525670533) (lf 15704342539) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 8043735289215570313288) (lf 1499191) (lf 1499191)) (node (lf 14027448523) (lf 1044926379995103270) (lf 14027448523) (lf 14027448523)) (lf 2023607)) (node (node (lf 1286173) (lf 9150566928849641881624) (lf 1286173) (lf 1286173)) (node (lf 7084401006900703232156) (lf 128658296356966) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 12691760790363645214744) (lf 3227927))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 7822284277342989189172) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 74772696727560) (lf 1630279) (lf 1630279)) (lf 56631493189671)) (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 8412616119798322495546) (lf 11879702699) (lf 11879702699)) (node (lf 129207314784459) (lf 7674755343157132083220) (lf 129207314784459) (lf 129207314784459)) (lf 1067481769849749676)) (node (node (lf 84023517546408279848181766) (lf 9150359763266782461976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 855784546461073558) (lf 128656283091016) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1513254010118275088) (lf 1044942872669356088) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1941725)) (node (node (lf 8117414155484147122316) (lf 98966515908636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911309471) (lf 1103512759717183496) (lf 105015911309471) (lf 105015911309471)) (lf 999920078253867210) (lf 3162407))) (node (node (node (lf 10268844169) (lf 3277145) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 6272559594774731063308) (lf 1646665) (lf 1646665)) (lf 9076870068535266394310)) (node (node (lf 1543675923) (lf 1116987274648551468) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 7822320312737077985344) (lf 11879702701) (lf 11879702701)) (node (lf 1495237412451287052) (lf 999881586957025302) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 974931)) (node (node (lf 31337759285257) (lf 7822257240352062128152) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511056563710617616408) (lf 1026937269984608340) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14698569923) (lf 1044939574134636606) (lf 14698569923) (lf 14698569923)) (lf 3252619)) (node (node (lf 14966579351) (lf 8412616103305648078876) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 1103478676869480486) (lf 1597507) (lf 1597507)) (lf 52232909938767) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 136349911810076) (lf 1368227) (lf 1368227)) (node (lf 55530505150469) (lf 134702925807678) (lf 55530505150469) (lf 55530505150469)) (lf 6778806307)) (node (node (lf 918820095555379332) (lf 3178857) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055131661) (lf 8633941017687197483062) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745161) (lf 747674507715854348) (lf 57730333745161) (lf 57730333745161)) (lf 16712016101)) (node (node (lf 83418980840614172431630340) (lf 1117004866834595916) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 125357211287616) (lf 12550824099) (lf 12550824099)) (node (lf 8707854109071898083468) (lf 855775192826708006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007221)) (node (node (lf 102814874558611) (lf 8486457120597125791768) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 1117021358502264918) (lf 846779546229620890) (lf 846779546229620890)) (lf 103367511432038939215151126) (lf 3211535))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 1876149) (lf 126455380754476) (lf 1876149) (lf 1876149)) (node (lf 117111478853765) (lf 666607515399782408) (lf 117111478853765) (lf 117111478853765)) (lf 195719848542276)) (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486540) (lf 125356540198966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249731208) (lf 675621313871790100) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 129207851638955)) (node (node (lf 7822122132367603810436) (lf 16643981323) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307680295) (lf 1053952271081717832) (lf 34638307680295) (lf 34638307680295)) (node (lf 13893198023) (lf 1044928579018096682) (lf 13893198023) (lf 13893198023)) (lf 8121032793)) (node (node (lf 1279038238836817932) (lf 126454038577176) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148527) (lf 1103463281693196296) (lf 34638576148527) (lf 34638576148527)) (lf 1794139) (lf 3408153))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 8633941016587685855284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 7674728314962298044424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108608643271)) (node (node (lf 5436219409) (lf 3219847) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 112162668904506) (lf 11745452199) (lf 11745452199)) (node (lf 981897982156300482) (lf 693636809745448982) (lf 981897982156300482) (lf 981897982156300482)) (lf 1648378493627121710)) (node (node (lf 6715326495144419672198) (lf 7527082313574408159256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107989974220062870) (lf 9150539935839179931724) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14027432137) (lf 1044943972181000248) (lf 14027432137) (lf 14027432137)) (lf 16577847519)) (node (node (lf 6375596059) (lf 819740899860201500) (lf 6375596059) (lf 6375596059)) (node (lf 12819292335) (lf 1103509461450686476) (lf 12819292335) (lf 12819292335)) (lf 999919527894007962) (lf 3309863))) (node (node (node (lf 221195) (lf 3440987) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 1116991671688151092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 7231790286609372577804) (lf 40136939708425) (lf 40136939708425)) (lf 9076870068535266164902)) (node (node (lf 10403094675) (lf 12080021515) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 112163071557696) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323595) (lf 8560172038198548529174) (lf 130306155323595) (lf 130306155323595)) (lf 679987)) (node (node (lf 10330573028832560988180) (lf 7527136356769936703512) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638576115739) (lf 119860995244116) (lf 34638576115739) (lf 34638576115739)) (node (lf 48933972254741) (lf 8560199085085080240196) (lf 48933972254741) (lf 48933972254741)) (lf 3514795)) (node (node (lf 12953313433) (lf 9150503880653881835548) (lf 12953313433) (lf 12953313433)) (node (lf 13356277955) (lf 1103509463195516966) (lf 13356277955) (lf 13356277955)) (lf 12913148743045081579550) (lf 3326257))))))
set_option maxRecDepth 524288 in
private def p35882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0475147cb80fe1f2a2fbc5f702b21eec41583c48bef17dc75783c488eb018c23a47cb832e0a0474f87ca9ddf03c42b3482b911620aa755c0db02e239823efceab0fbd3bb63ad83f49ca70cf473047db85a207741c08e53078a1f6c4668826909b20b442647c591ba1f12775c02b08a53ba60f98ede9dcf07a40684ee5805a114a731ce63050136de55d8b1b06d62eaa3d1c0451b6d092e02c824a81771e8c05d4ee381e63b8629c80d09dbf03cc76ec53b01a13b6e17d80d08f5f22e43d74ed981023a4276bc83b0f093b563e3883c9d730ff475c4e759cea02ea769c2cb1ca53b2e41e884991be212273bc2d701a11e7602a80bb0f3a23743c2806d000e395a41fc0bb1cee05523d0c0bb0f3a1e8446e88cd0f0a20fc765845c9da3018416c80d09d9f12442a74ecd80aa3b2e004806c9d930d047304ec786823a4275ecebd09cd3b16019808c9d6b036c2958eb49d83148c02a83fd1d813b0e02a8ec1890a117a75fc8570aa13af601380d08f4f1e9c05d4ebb81761e7446e878500d93ae635484cc9d6f1e2442d4eb589161dde02a87769d671e7405d4e579cae092a757ceaf0175230e47088c30e013ac63c487fa80e301540384e7d80aa00dc24b806a9cc3015473e888b0fbe092400980071cc139f602a878d0f7639f273ace7504993abe3d18829917220a2756ce790f911fae44587ea906b233441a4845905a2112755c88b0f993aa67248e9a8f3f1e7c05d4e65870202ec73281929b8702ec2aa8dc30f393a9e02a80d5011201ac752c7890f293a8e07d815284fb0e0413e4ea1810209f2401c8e11005206647088189d3f22e43f44e9d90be20b43cd47998fd6222c3cc4e8b81ca0adc745487d91c221f2469c8d511a51e963d280ba90c723844314df586160ca23f1c30b070d0bbe3f18df505dd3a6e18583269cdf038c73747ab8f56237c3c34e998a7a03423ebc0e10fad3a5e0c78e8f86163a3a731c0bb1cc61f9274ac8dd0fc53a4e46687da8f1323343c44e8d80b23a32748c057017639dc0ac4e8f864e1d241c3481791c6205a6f6c0411bd93a3601a80689007200c193479391be1e4a727ce4f05e1396e3808e5b11213a2e024809c9d13237c3f24e759cea1f6a740c0591d0139c605d808b0f3a23743c847d7807e02723bdc03f0082075a3b9c7d70fbe1dcc3bd8785108639c2743c7a101751dde05d879d0f421dcc3bb8785107e39c6738806c9d0b233441f4e838fbe222c4214e81843a092a73fc3fd0b3611923dbc05701b605c405d879d0f421dcc3bb87850f6e39f6034800502a539ee29b80d09ce739cc05d4e79919a1eda73bc7b71ceb23343d04e738f46379c0a947fd8ef61ff2738c00908bd39be0e58e3c8f6723743d94e4d80d202ec72687849cdb22e43e54e6b8942113a72fce5f0fad39a60ed81529ccf23743eb47c791be1f1a41dc8dd107539963e38e6391be1e7a3dcc7b911721f72730c15300d21ecc72fc8dd0f09397646f87aa9cb7238c4604e598ef61f7a455c8e11155395e3ef80bb0ef61e9272ac2e1052d394e10e82489ca304140da4e4f81761fdc726c8dd0f3938f6023809c90231c7421b85ef0b191e063c088108e9338f440b46998e321a643a44e4b831e06ea724c8d11c8f23844014e438e3e390a722c72908b21672721c31106693906399874a9c7f3784017480d91c6203271ec8e3100138ee38e831302660cd271cc56d0b0538de0a683468e971c643a548c5918a1c0271ac7d110cb2354432487b90f6238c3e747c18e5e1da23bfc77f0f811e0e3c1887b0b8938ce2e38387103f220c447881e9c632184717c8e310f538b62e3870110fe23544624e2b8b3a2184436c8e310d938a61cd839d063e0a52713c3291c4b1f44402c8d51009388e2b785c69c4300a401586349c3f08ac17182949c3b0ebc3ae4e1b85c20a4a70cc2df0529385e2f786d10886145270ac6cd0bca135c28a4e138e36192c3ab858c9c23168c707c56b0b01383600e802b0899382e1cd839f0442382617082949c0f088415682929c0b0f341cd4dd18a4a37426dfc4071b7d380e29f840709cd38060c18dff81fa04f26fecb691bf72dcc3428b6c9bf337e4635848318cd37e66f78c6d090e3192000c00700020b1412582f11bef1f5c6fac8dd0fed37ce1d3839e904723744114df1875a1d726f7c499090231a2236c06308d937b602e80e9031201ea6f5c009000a000429284810b3211740aa8de99082379e45c87b89bcb11bc332c65f0cca1c5a6f1c0c9005d378611182250e2d377e031853f08d937762a084e69bb7290c1d38af49bb303a40f481870431375e2a480d09bab040c2bd4dd38bd6146a6e8c0090002120c6e2845c8e631cc43a645538a46154a442c8dd1109373e07e813e9b9b17ac28f474f8e321d3a6e5c7190e5e1d2a6e4c3f31b8f03bc1824dc58a9e20ec6e1c8dd10ad370639787350d4936fe29f84de9b7b18543ae460f8c1e1d726ddc6110eb936d62008db49b7314e403184a107fe11ba6dbc05d01da12bc03d4db589f636ce29b84de9b6314e4254846c8487090c11a802e9b5f17cc1da875c9b5b17cc3ae4dab85c60a5a6d4c2270525224e47088929b4f1b546d2c5eb0eb9368e26285ca9b4319cc6cb4d9f8aba15940684d9d821a06ba6cdc5730aea00ba6ccc30f07760e126cbc22705be097a6cac56f0b89) (ReplayFast.packedGroup 6 0x202c1934ff98bc615c42c74ff790c6224c31d86fb0b013fd62b885909fe710f42c94ff187561d727f7c3ab06693fb63a48df49fd70a246f94fe990ca206a7f3c6250d813f962f284d70bad3f8e2f38fdc9fc301e425f4fdf89a6175a7eec1a30bb13f6e43f88650b053f6621c851e9faf20cc42c4fd5826e16426f7c6291bdd3f4e2b885d69fa31c342eb4fcf874e1d727e6c20d03fa03427e5c12d0b1d3f2608c81be9f8f1fd415247cf902e1f3a7e2c2890d853f0e14483989f83214c4404fbf86160e2a7dec22105293eee04180811f693ee617e83f49f6f1d8c1cd41bd80fe01f40de4fb58c3a1ac27d9c5430de53ec62b685ca9f5f01644218e851cb23a1c007824a9f5b020c297888e9f57038c0684fa98eb21d6c28a4fa78bca17727d2c04b013d3e8e1c083c49f43138c27384011b993e7e3c9883c9f3b117c76b806c9f37079c1068f8c9dbb07b40788edc9f33015c2cd88cd1bd205627cbc03701b6125c0364f958c561b027c9c03f013d3e46303860301a2008c0d74f8f83de04140d64f8d8ba636727c5c33b02a53e260f0834102a53e1e07f81e7038606b27c2c3ff1e653e0e24c87450d213bd63658ef49f0306b40d8810d0bad3dfe2cb81589df718cc77d4f7d8056040408184751ef719a433787169ef318d438b4f778be21d727bac2db06093dce39b87668817102c20487169ccb02041668e649cc7020416683811cc53dc672f824a9d3f0d0474f87b904913dbe73f844c87e70fcc3ae4f6d8a7211ba7a9c1cb1ea53c1e15c8f069ed722d443f85c49ed30b6c07783f106093d9e2b685c49ecb0b743b44f63894611ba7b0c05f03ea03427afc033092213c40358f5d9d4a022a7adc78f10be15527acc6cd0d8d3d5e37587669eab18943254f53830608627a8c3391da53b9e02f8ee69e9f186c31f4f4d81aa00cc0344f4b859e3a1a7a4c1f907c50f2e1e580d09e8f0b6c0fc8ede9baf07e46eb4f4587f2117277ec1f500be3bf27a1c161005611b27a0c33d1cd13cfe19b824c9e7b0d4c1a687169e77151423a4f39858a194436e4dd785d2375a79bc08902361eb43ca4f359d6e153a799c54508d93c167828ed29e631f140ca4f2f86160e12796c4f101153cae19b83e29d4f0a7c7534f298a7211b23bcc1551bce1de2793c6490eb93c96016844e9e471c643ae4f218b36056275fc88f1d7d208641087009e3f0494117802e9e3b15fc08e4ead82aa3ab40ca4f0d9e1a0f8a78dc6c70c4a18cc1224f1987fe11d278bc64d08e93c562f7875c9e2737841224f118f1201b272bc0db0936395a787c77d10013c3617487668d27228c3494f0b9de6027a784c53908e93c1e28780a09e0b1f7440983769e070dc44b34eff85d23b8e2a380d09d9f040c4084ec587fe128c22842bb8092038c15d81d101393b0e19e8ed30f7239a275cc78900e13ad63c087009d670ffc2284eaf8d9e0afa753c0890f3209fa741c1d103a61d7273fc40508061c5a15ec2bd1dfd39d60ef888e9caf14a42a84df9901a20026f7c627005d0d7e02381cb1d5d0d5e1ab870f06bd37961268e8308bd0dee3a2837a8bef07942fb42ef85860bba6e8c0591cad238e02c8e7491c3018c6f248df81063ad23b9c05b0ee51f6e02c87da84fb020413e48dd81ba3b3a46ac0831d7117fe29a85fe919b14b473f48cb80fa3a9a464c0df1ba123163418df8917f018c77148bd8a4a3b0a45dc07d1d8922e624d8dee80db0154036406980aa01a2037c05500dd01ae02a806a832701fc0c9424980b20922046c07d0119023e03e808e84ff020413f419580fe06520cbc07f032d118602d846088bf016c22f408980fa0222264c0830991117602d845c88cb016c232446380b6118a127c059049d093602c824c82b3015c0ac415580ae05520abc05702ad054e02b8152898f020c26344cb8106132a045c07d01150a060408280899b020c26648b591aa2312438c8d510e1225646a8894909f238442748a3919a228a43ac8cd10e91eb646687ac911f2374759484791ba22d2417c8dd108d20864178820901720bc40547f5905e1fd23e1c82f0f85220e447888290d3223c4344855911e21523eac88f0fa922be45f88ae913b22fc44e4853917e214a44bc8bf112d1df6471877c9153238c454482d905a22f2453c82d114d2236416888c90f320b443c485f905a217a41cc82d1071222e44588ba914b222c452481591162052444c8b9111121de45c8876902722e4409477591be1dd2419c8df10651c064658700918f232438048c1918e1c023bec8c10e0100663be80188ef31de400c47758eea0062780c38103ba0b341e04ed380b23b4a734c0fb00ae39a271dc3a51c751cc638c87309b63018c6d84da180c2368212fc06104bd163e38e858e88df018c237415f80be057a0b2c05f02c9059e02f816680f7017403d416380be058a0b0c05f02c1192e38d864a8b271c742c9458d8e3a16322c8c71d0b210cd638f83348e9b1c643a6447180c611c2239c06308e5377e2038dde9b2f01846cb4eff85761d7277ec2e91d310bbe177827e9df718c40174ef98d9a1d7277bc8070fe322fc3f84e8d81b63a3277ac6250d8d3bce2878dbc9de31b443ae4eaf81c6027c04e86d505763692412c05f03d2061c0af47e580fe07741c082d1043a0d0414087e511be20941e24ea38daa145274fc1dd00b2)) (q (ReplayFast.packedGroup 6 0x85432383e31b7a0e9c1995149a272018c02e8c5118ae16544924dc9890e124c62e42b5a292031c15a8dc8a29311dc031805d2282454c6288c57179211ec8a48c4ea2a7450423b80632276356c60a84952292354a89dd14108ee11fc244913b1aaa452689b8dbca283018c8a09147a28e45246ad5151a2a235ec24f8d7ca2a3125424b8d8ea29b11fc24584891b09450e24484850916364a89cd13922861224242914d1acd453e10e8dd0a29b44e48a184890c2635aa199c01b004a0ccc122514ba136190289dd13b1845451e24484851acd450e89c80632286451c8a4c49b1ab1451e0318d5a9d030b2c74051438c26450a89bc0c9017a44da8a2c6e51f29450e0318d5ca27344e48a0c06300ba314462b848118a944e63099138a27f31a423d8c62a27b1b943b4513b804e006c38e871b08a144e602e8c58a26f142c2b351138e6e444a6d6c71b0da236b289ad135093612746c751359b16127c6c651338e8e1df4467513190823a146f38e87001a0552897c47d18bd19fe1688ec88cf719fc385867aa25b1b546f846f98df2127c895c4891abd1be66ad848b1ad9167637f86f90b3944a636a809b0a3d449e1fe84c69f3b005c0038f9ca24b00dc035842510661e1a891c61b0c7539162b58e4499d709ec6754f9f9f3e022a890cf0f064d447e7fd90149d633ac4178511d849e1ee40ac511b8e661d326d6c3b31b5944662f3875ca22f045c6fa880910d2422288ad0811be9444e030805f07b20c641b0511180c60184887c6230cf94436030805f079e0d5a885c2c51ba1394e0b88e528ee71dcc125510985360a5418c9107874e0e6a882c3f908f61172881c2d3049544062f8858ca1ff153c788cf1110b543f601f80e100f525162a3846e9283254c4a28371128143ee28290f98802137a87bc0f9037206523e6c7370ed11e6616480d71d0d174e2e981b484fb0e0414f827d03260014009879884fb1f3473687eb0f2e09f40038088a1eb0f9c17950f3875236b2878c5c1032d43be0f282d507891e661618798a1db076c07d8158a1d7015c0f187a4a1d3103c38b50e783060582872c5d51b7d438e165824ea1c304240b350df83c2056286ec6a9043a092c3f0882d0db9436e59186e5164d43662a186b9081e1382814c8af11014066454880094e705841b046f78e461c9439387210dee1bd43b88a731162220c55b8b15124a2e6486583cf0bea180c30486070ed22e4437885c701a206341068a0d031e2ba418c83a3073529ce55b8b15124a2e6486583cf0c061824303876917221b6437886e501a22e7435586ad098a09dc5b09029146e09ec5748a01874640624e9c80110161df446d86390e8d25364e98a73129a045c5004a73822604644ce49d392c6274c08a8a72a1af017c0684e2d861e063c71650bd810e42f286ac3a30eb9434e39a87669e1312ec78484bea1a3106c867c61d0c75433637b86f92109432e39b83cf0ed543262b886130bb23e1c7fc50c783d640ea802c6251dea401436050c589ae1472856c62321593ff632580511ff9115630e84550d55430e30e889111521aaa860c3b50daa026c15f4441885e110401750bf80f2062a85ec1c11c6a161a775c01d1dd542ee02580a4a173312c690847f1a4542de68d8d250d5234ba85ac61d0c7a3fee7fd889a9ee33dc403650b39a7e32bc14f8d48a163045484450af8c561b9436450ad8d2a192a855c3b90ed142a636c876ca14f1074463c8c7214b21a42c050a384f634f2850c869118d427e2f9851aa13b18f484dc897100d426618481130651425e1848328a12b14bc849c6e111161e92848c61d0c79423e26286aaa11b187413d86aca11713142e24e378e5a38da844c56b0b4e160a843c61d04f6131435850858b06420e1949081901621aa83fc5f50ed541f62fa85c6a0f709ec1c586ad115e207283cc8970c75343e13d818f1a1d205640a8376a0ef188445a50759032203a40ac8150f193fc638f8ff09d4b00cc0358ea5117541ce393830f06ce0ca46fc8346a0e3012c050506f8dea1bec2ce506d845208ac38b506b8e2e08ac1cf506981020b0c3d250679ffe0ed404f4ecb8a560ff42328ecb09993d8e1ff8f62a0cb14bc1fe865b08c9418e041852d111d418616881e51d0d417e0f8839503594176077902ea0b703bc82cc1ed01a1415e2a38472a0ab0b5c153905384420a4a828c04300f5413e3458b54a09b1a243428b4ea097187431f504989da13ac63f5047990e05cc63850458a8e1d9a750c0f101c632123ccc29f01121e6475050438ce6097a820c1db01f6064a81fcea501113c7601e8f1ca07b1aa436f503b85c2034281cce031b7e40de36686c2a06b15fc2db47ab892a15fc3d5806aa06703dc07d8c728f571eac08e5031821606d2817c1eb01a120fe02b883ea05b0144017502b8c5a1ce438b502986020eb436a8095057d409e299864f08bd40960f7810502cd408e2a28472a00714fc801502186220ecc19a501f83e20e5417083e2a03b0e5470d501b81ca028280cc3c706320e6280bcd290676339a80ac61b0c79404e0958334a02304cc19a500f8bd21d72806c5e90b19051e07f81ac8283051c00e8140a0171c4432550098ae22042803c5710b1940161718e06a007101c23750018d3e1d3222ac63b112a22b2225c44b004211527ffc0e701413ff6200844c9ff7) (q (ReplayFast.packedGroup 6 0x42b28cac35b231b07bc08281aea3172344723886306521bfc2c15013879a404a462cdd50e2d22e646288b89c6315b47d88e310b013afe06f8ebea313201443f4fc990f63f228bec7030eb945467df914d8e923a6a8a3c621104144a645a88ad0d6143fe3948e5aa1eb106c70850f18abe185a873c363212d43261b39096a18b202c84b5067943e04645c7506183ce034282ec367153d413e2fe8588a087089c16f829aa0271db43b587351f394046397876aa00b03fc0a24fe786ce014a7ddc0dd21fd09f6163827c9e3f08f478f4ea781ae3a9a732c1dd1cc9398e0ee8e6285df02041774fa3858e43d23ccc07d0f313e6606f82f29f2301648304f8d83c63e627c5c2cd1f453dfe0f98f909d3f0b4474f4f7d8a8e3df2755c2c51d552ce62a68b389aa703e46a94d9980b236626a2c48b1a893d7e8a691509e5b1d648024f0783be43c270fc5e52189381e2f490c89c0b078c7bf4da98d0a413a69cc0d91e5932ce16d905c994f07847c54ca381b23d7a46ac52b11a917fe0f285fe919b016c46648cb8066232a650c5e71a7124762f1891c898f148c2634c9d83e6451a64dc3b3202532562f99128992707a487349378756404247ac2e7208522ee07390669167039c783488381aa22ea42ac3a31c092076189917c8fe71b2c7f345d383e6174a27ac2e11c0d0ae60959020855707cc7c641bd8d76387a059c2df1b51029e05388b300fa020c04086cf11ea0a943f988550fda13d4717807f232e17d48c540b180920912053c8ff00fe020c03e8081110624dc15c81bd1946326c0538e1911ea32848c4881d232a24341ca8cb30ed61cdc48490250682324a053c07d0102020c65188b3014e02cc058829d0da60aac4968fbb194d1f4e386876a837b0ae447f8883116613a43ab807f0106466447a91890fa620744409195121a06f44788c95233624a42728fb1080210342c689209933138c27085710802164264ac07f00fa38647ee80cf0a8614fc14a8297005a08ac27281a30bb2325464e8c990e1a46327eec4e309c200b42068fdd053146862a187570ece1db438683950bb1467e171876ca33b196c3b942b991fe220c8ce80e3126e0ae445984e90eae01fc04190710146028402388f5231220744409195121a34e449485cb1f6215a42c889209a73068c2ed42b99166029c05980b1010601f4040829d0da60ae4159892d1a723eee7dd88b105e221543ff84f709ea217c20c8554a33b23fc44180e3116613a403f80812332028c050801f0042139427080cf052a466c47a890d23120c2c40e838aa3371d643ab81a30bb21c541cf5199926e22cc041807d0da624b47dd88b110aa13d48cbc54d2325465603f80811f7d464e3ab86169107220c49b51918a92463e17180d0a31b196c3408930910722cc2fa888300fe020c47a91891102462e2e486031251462603e80810fe20a92441c75700fe020c03e86d3125a3eec4588855110613dc2e48413083a24a480389209f8f1c3c1cc491d834645c2459c8b30da22472459c92d00fa02048c4891d0d9a24dc47a8fbb1f8e22ca8c4c6d51239461e18c8358a30b045c844518388264032351c6a30e9d460634d8730a2ff0f3c3e6517d874a0e628bdc7130cf945e638a835ca2ef0c4c1d2839a88c30fe4230517581ce028a7cec54305c61af437947739f3a1dca871c21d21c5450e0268144a26b10748254c3d8bd2163a0bdc17b187941364dd8995083a268a59cc4852271231682688c494d30e7c1538e0a9173413463688b918dd27de5348b39023227da826d14322692d365a8904d169940fe019903e8ba704342e94f9381c23e4a8b9c04101fa061409f51718ae217628b7c1f3028d45b6317802ea2d70ffc79444c787f613ac26351698cc225128b3c0ed096601ea70cc2271c314596168833911c540fe06a903f00d13d4e0f480e31ea53dce7b983e2a2c71b3431884d50d81458610f825e9b870b1c06f8dc2a2bf012c04e4c41988205c465f4fd7891a13c406c852507f23f5c6e291049faf1234278803b01b2169c2118fd70a9d457602284b100f5456e6f88218a207196c88151598bde16428abc1c5013d45562b68580a2a71f6412551478baa06ba703c38d1c0d450619b901e994301f40418ca09abb15ec38b48eb8b360ccc89b405380a601744758d5d02d605bc62b4d5d9aba017c02e8c43091233d2475d141228e3574029811100be01743098c57031631642ca88eaa28f45046ae848900be33d46ae848900ba3574029811100be062c3098d6b0b3623aa89bc1e3225f166c0aa4d5da25e014c02f806319e205ac02e8111228e356c0c58613226e35728a4c4fb1b6a44ee7fc844ca27344e424884971b1944e66bc849d1af944de2cb88eaa25f018c02e8c509b33020410e87749aa700e40dc811c9a8b120c8974c4f8f0a01a2472c27b1b311be61d481ae8bfb21ac405832c86671ef444685fc856b0ad462884951aa50ad6244847b189d014e0299140818b036c162888f107e1e14002806880a7452403186f9056a44e423b806100be014c013801b018a332c6ad8cf51a52351c298847f2276078c2cd82c501b63554472888f0f22191c15d8333089e32b414e84e91175031603186f9227211dc06380c500c2017c24a84891aa6331c6a28cf11a46305489b80db03c605cc2cb82c51cc23b2447583371a9a) (ReplayFast.packedGroup 6 0x1ccc5bf92dd174e2e444608abaa5bb21c49688a82a5b7181c3b64b2f88362cba48bc3db233e0e62488c911122d4b5e96b92d98c0e3f3296bc7670dde3f3296ac56d0ade2df27eece7f081e3f72969d2490ed1488e15c9222a5a30ea494fc1c3066949ae7ee926b09cd49360cd83a90e1a15ec0138e7f081a3f748f1c3db249a0e627eec5ed1942071428b4ca18ac6156c0684871875217b40d18603073638240d48ca123c60f6c0128fdd041a21c406852158e2a4a7a814c5f10b1d29268148da292e325c4524836d12c5475690a8326a097475482545c98d5640a42e452cf8e2215cc91f516d8c5a45b2961c72725854b362188590a5430444960524f8bea493a44ac895100a0cb419381110dfa4a842c852c18826164a835c3d9258124760d183a907361c742b8891d0ec641aa965c22f047a00ba964c73904b218b4234867ca26b10748e791349d3b3a742a752c7952647b456552c59936271a961c30906ce231c4e98326a2430c241b39120a5831cdc8fc52bf91a2224c84845618e5a158295ec36b06d2269295dd0810b0d49fe93f88008ac305342b052b9883a106c59852b786120d948fb4df99bf20ca295ac86922a9485684d904a8ac315842e348c1861218742b5872d1182225c90a90909f83469482544f39f8213ca3c1c78311214ace36b875ca46b0ca491a859ea563104c30c863ea55f42842c352ad817622242fc51f9863247e292fc3a90052497a955c3090ade1cb478791eca5531cb4953c3091e1d4a962b792a386121cb445a52a1882618fa77bc2a51dee0cb2835d06b1c114a7e7ea843124b54a7672387bea5371f042a4901090e3182c26785da8ac321c42cf45598ab2158294cd0290d553b8e0318ee29f6b00b42bd481d87b61f04171881c9c63131420e91551c62219c0c688af1f6a0e7a94ace09073e00a494a5297881611d294ac02d0af641b2949c41d22aa4a468d28640a51f10748525085861215b48424629805a18a2946c7290ad6231a945c4591b1d4a2643f9274a50f04240b152858e6a1da2941c05312314a0672e883ca4ff38bc2e351f7822e47da399c3d90e6549f62a084e0a4f71a24591524f8db21d9a8e3d1c7249d498e2e292630b9549e62fa85c4a4ef075c07180a0a4eb15b46d14a9986e22a62939c43924e31a843254a5786121c9c1a2495b87520e6c1ce831f24a925664b5895912b60dac4b44a4594f2295c1b58a4491fb014c47e4629805215ec3145267a4b60e6292ad26724c1494e236867a92d725ac92a9252a4df0c4c936c139066949ae2a0854323dd498e0c69262a4d31c9c3928a46a4cf031c14a5265a4b60e6a931c5f524ad49861d4925b005e497e0cf8e08a4470ea491c819f075248e4911819b02c149761ec873723f1496e18f8321005d496639387251535495e8e39246a4ab0dc41b1836f12e9494e5518365131125ae1b3837306e225aa8dcd1b90a39494616b8294a49f0f34714839d249b0b8c3b4522386320f6439b922306c1492e2a48768a4930e640de8716a48f0f343b552459236242c477836500a5490e20084e08c531c6c18f86290e2d48c62f89230a4831ce412c86230d2e19e28f8c73923e148fe33e8679247b151c23650ad8da242b291dc71b0da243ca399c73306320ea48fcd1f907311d3634d874ca4730c641ec839aa46f0c641ec8398a46b391c437520588021392438c87110fd404e1d19013240948ce0e181aea46304b42c9522fa1364052916c087037d401e2f19006a457178c2b8922988861632913cb1d23da2af2912c62f0e2d488e70c83989c130e7c704839a92e30d9c1b98970a443126424984871af1389e3898398837f0c2408983651c4e06fa90fc363144d47fe8ff904aa43b0c641d050a5a14a433a90dc56b21a3106c86890a5a14a226290cc56d242f15ac5c952158d061d3a909c36f12ad48464458842a41f17b430b520d80a211427fbc41d1fed476612c91d8a41701e425e52098bd6185a903c1af234300a414a519b81c602727eec757233646847ee4fb584ee3ed2902c3cd1f8d420e8418588a39f473c44c41a983520f743e985d8a1cf0c2478790e6a4070c24395877ca4030c2419351ffa1360cb28fec73906b9474639c91d0a3f7032c10c4947822e251a8f1c3a90346478a8fcce19230d47de8419184a3eb06340dd51f38e8218f28f8c25906b147be3978766a3db0c241b183269ff7186c18483631ff618fa8f5c049014947a61848367064d43a620690e8a3cf021c27b51e58db219da8f1c5d90e0e1d728f0c0870549477e184832aa3bb150c06851db87460c641e3839aa3b31ce48c351d78092027a8ead09b065541761b8905ca3a714dc30b51d184b219f237fc6ff0b0d473e4348588a39b103c31a51cb8db20ee43b651c98af206ac2ec51c78e1e21528e2c53709c1431608c90c4a3870f6439b876aa3831074707502b863240aa8dfc4070a7e13827e3cfc70ed53f267e48fb0a37b1a2c53551bb8d1627e28dcc4e70a6e147a7eac5ef088a3f527f3c367157d244648d890b06c6014a481c91712063f9c48851b7903e0e2a8dac62122512a46548877114bd46ce0158021028546c68408580a35f00a40da51ad82220ca28d5c771164d15862b080d0a3530f6439b876ea34f1d2479751a590d222628d1c18f1a21466639b8358a32f1cd434050ad8872)))) (q (q (ReplayFast.packedGroup 6 0xc4c19a4177988205dc0b68c44a5b307bc082815ea5af07c40da52d3880200ba968c0f702a94b1620684dea57b0d741ac81f502c14ace2a2846e833306640f4810ea53f09ec152529588fa319a5bac5e70af206845ba927d0bb92dd62f38b750bb213840d08de2a42f4b5490b8b80a5071ce486e8716a4db0d74935c1090e2d497e241849d18a14956092802ea49b0c5418b802ea1bb0c6c18e802e93030b4c86e40c580b2031234cc9810d31427e2f88d9b005e049c2c7409b8136427a913c71506b1485695e8ab09fb3040408187169cc71b3c3ae4ba78be63f625c9c31d06b12dd62f385d6967f087473149a78af217621e5c5ed0eb90f261e483ca8d331a645864981930216944c085b11305256e4ad85a50b62269a57bc01b004e01740318453096d2a662bb84e09337006c013805d00c6114c25d428b841e0a2a18fca7d0b5229aa145c31f051526462a284bc93032c0c2d6898092b7266c2d68b748e672e3c4ad89c68d332c5c2d38988863f0ea418c923707b21f3454882e30e650a2e18f86990515256654c873b06ce29123a5c5af0b66266234cc74b13221a641048af712b22cfc2d989ac92b31cec5c9868b0b6625844ac8ba712dd2e4e3b88af895ef16a4564c5ad131d2646104891d923a23ec3b88b02923b1694488c5b1135d23ee2d689a28e970ea4189926d0e961dc457e8b150b462c2a438caf70b522c0a3a5c31315220ea42f6855f0c2e181c106929f0e9513fe27f875c8d33402447d428b8d320c7c6e5828b10e2157c104881c90e317b430b86030412247496a8a9317262b244c4474b8736382492a839e851717b4145871510221634488921485171d2c14546999b96082434c9223063e20765c78b931322168c4d8469986261c7c91188710d32082491389c68d330c4c548871f0e5e207434c8717258a00940138634a44f0c7c91186a317272e3c4adc5a7174121c6438925f07521c349269294923b2e045c985a7136d23e68a583268ac3489c448431f841e158447c85ed0e2a163c935831f026e0912481c5ed256523e62b0891d11f123f61b88373130d23e647c895b0e76158438e85ed075221c43ae86d711fa23ec4818371250523e62b0891d11f1444e3428a8a923b1c742f683a9222623f495948f98ac21c742f683a92566256c9358561123a23ec47c88fd95220a2c1ed92c491f717b421b855f1022164c2b985ed0c2e072c6ee851691f323e447e836b11f54b1e386858ca4ab009481d4fd596560dbc4e3495b8bda158438e83a90eba1b5c963828b0e2a163c2c68fd50862070c4ad428b8bda0ea454883990e660a2c17187690e1a16347ea843124a91cce39992c4a58f17b42b0871d07521d7436b926b0e961c5418f8fd504891d2e1ee83db07b217b41d492c5004a38240e18c3d0b261c3421b874b12214b162f68ca1256b4b6430b52a987fe11c2953c61d0d553af62a18ebca4df414413a526ba446158292ec6871771488e1d4926ea0bb014c48d4a9f91a21d1a2b0c20f0ac1297e2b6856b17211cce01282948ac31ccc2b0871506260c6454f87711612498452f4a9f8ac20c6418987150e662a7c3b88aa114c24984587907c9633053467a4a9f92d61cca52fca5f16322a7c82e83090ada1c9c193880913a64ad283ec61d25852e9e18490b48ac321c42b087330ee21bdc5308b0b16362c9c2b6861d22422e9c55045618e6617b41d4871f10e24acc3b88561164d245e3b88a2a8ac31dc437b922312d62c6c550856d0ac2245c95f8746922f0db464d89868ac3488c5508b1b12262a4438f83a90d0a2c8c39a8c9b252a2c5448b8987031a17d42b04b0f8ada15ac587496b8ee22c2a3a6c41d20f91cce3998dcb041e0c6418983070e2a49845dd8a9324ba18743a692d5041225ac193896b10021df48668ac9022e26223a6cb930ad61d3292ecb7d171a2ac45868b810ade4972930c6031fc5489e2b7877c9f833f048aa491192222402791c55f1fc138c64248858918315bc2b04733841e17b41d487330e061d7436b87370e5e21c45d592d511822cac564c325244d2306397887117561cbc54888c115252a461d483dd03360e6a460c72f0e6e2b2c49e8ba125aa23040c689170bea158496249178bda0ea448b8ca10c2d23061d48e0a8e670ea43998f2311824b545488b8f15920f648fc4ac99c622ca45b88ac9083a46c48f64e318c3a38c45808b631fba2aaa548c7331e4623041d485ed171e2a4438f92b2a0fb106c5994a9194de38c45484f23875217b436b8f22965f38bc83e4935883a2cba399c73311824b5449a871f15262cac5d39226a4bb18747ee522797762e849638acb0c3a4aa27eec72d254e47b25d3c3a924b924d646092d510e2497c1d49295249a4b4c38b83d90c3224d455ec32516562b2c5d092a9258d24d61d4925f10e24a5492692d307b61c5c0cd893d15263f7411e8de124c123064388baa8e9b2af495492268e6721c492f83a90e321ccc94a924d25a61c5c1ed8ba725ba1d349358925126a2304483526b83361c644388fdd25ae1a8c31a801f08a249aa3a6c56d0e321c5c3a692d1151e0ea438c92d307b64b4496b8a8b0d4629ac20d868721491d3601280270e9a18d296ecba7075221c438c92950e664b741d4925f10e24a5492687170c322c2c55792ab16f54b769688a76974f0ea44388719252a) (ReplayFast.packedGroup 6 0x4142a1dc485092250eaa27c37514b5513626886c0a8971a144df543ba87630aaa24c4851855511e8898a86a883037406d8c0aa87b1bf419348039006203a522ca45288250f408b89aea88b01bca21ced7269950f638c871f14fe16c4a1e54418e3a2deaa1fc61b1cb7396c31d543d8e3e259aa1dcc25283b0144a0e5439892a126c61054379dae01baa1ac8770b6d50ce41d88309b8b14946e2934ca86314947dd542f8a0a114aa16c50d1f4950ae30d9202a85304645374f9f81b24d342768f9ea84f0784968542581ba0c02a05c4ed1f75291638e871f28162dea4acc959148a2ac41b18b0ca84704644fd542184aa0d62a0fc0451d65507638d871d1d65506e38c871d171d505e38d94130b62505c4dd5419940e045c4ec5417a8261a14a0ac5b1137d504e38d871d28232e0ca07c685170d50363788678a81729f41048119141950262d889a8a80f045c4e3496192c2252c08c8998a68f00f49a349eb94b204644f545c9898a1722a02c30b280709ec1c554018d9e18ac36153ff9a5a33e41a08d50a61f07b40f39256a5370f3494d90110f820e8c98753fd872e0aac92453fb8c564fe637286c29eef1c741da8f76881b10342e884e6a7ef1c749fac35906ba07d493681609f730eb41e78fb8a7e70f341fa53f187b247628b7cfa722de175a855c6d921554fbe37286769e4b007c79253ed808e02929f5c6e522fd48a62f79228a61b152498653e98e6a1b9433c53e78e363a0c28986d320e14f962f085ed035d4db62f8936ca5f300fc97c47838ada187420e863b098a1e0a9f1c04f0b1938ae707856b1c55422e2b7908aa7c31b3c144839d07321c4c0858c9d0d8d4f7e07f81030bb14f762f88590a7b70ce49ea53d985c64c726a6cd4d0ca6347a9ebc71f0e2d2e6e365927093832e6c4e085a717114f56168824ca44f1c349134de58ca60b446f253d39c360a5462087f304894676299919ca7a3035403653cf8de615243b553cd85c60a6a9e5c53908e54f26985876aa78f17bc2c953c581e2185a9e1c029027902260198088a78303ec0aa53bf9fb204f29dec0fb03294eee374828d0d854ee68368292a76f07c41ca8f80a76b150487c53b38bd207dc2c7857502c14ec62df81aea75f41b470d53ad8b3216da9d5c4a122d54ea61fe852b08bd4e9e019806aa74b02fc0668566a48714dc9215399803a4e629d1c02b003a1b34365844e870f0c3c1c353a186ce259a9cfc1f303594e760fb8164a737190c9ba4d99859636629ccc02b089d1f9663e8c7118e631d43f28c76a72f00b401583231cfd4e5616182f2991f323c19c8c90a72720e43cd52dd820a4b726ffc0411bfd4e460208142a71f14fc2038474a71b3ebc22f938b8022005c6e85389880249f29a2c6cb2689454e29a86e29b3336648a95387875a3ee29c2c4d71f4d4e0e2f086030bb14e0607e8162a6ff07d40b2537d8c02474c2eb537b8232425a758c0db1d6201b29bcc30906ce47da772c0511dca09129bbc5230aa14dd60288244a6e74934017812106694dc609c9020881f1c442ec85dd081e49f29b7c54109bd221e2fc81950f8e221a9b6cd9b0b194dae26e85d6a6d30144969481f903e171a9b3c05f24ca04140174ac58cb619446af4a8d958a2c941b18a8ca6cb079c0788e7aa6c7079c0d6536181be154200cc84500313aee02a8ebaa6bf037c178855126bb217c3ff535b867a3b4a9acc1e30b2e4b429abc53122094d5629293538b32441208fc7b51cba047a9a8c4071c0640e43158474a69f0b7c068534d8a560ff422e429789423e12115c297052608ac360534b820a32723d5c0350f554d261f7875c9e43078c790534787f211ec2bf8422a68b189436151718bc645c26a7c3411a9d4d0e35984e0a0ff0ee483f534181b601b299fc62b1f89389671281baa67b1af4270533b88fe360a99cc5f11c394cde389870b06b94cd6185877c9bf30c246fc83489f870e9c7e153339f8a0a247134fc58d9e3f12998c2e320da4422878c5eb21e10d7e3a8835e9f330b247cc4f8b83ba3e2a755c33d1d553f2e2f88fcaa5931a749644e1f8d9a387a0d0c5e7034131061d28c40992703f46494f0b81ce3c2a2fbc0570bed425604190949ce7015c739513185ba0c1228cc0572261145e28c87570a2d4cbe16387a50ffa3e8a180c491006e01aa17cc30105f20342996c72f0ece0ba4808532b808201ea994c7350de21da2993c2570cf11106325823108814c9608c8df4a6470ec43ae5321809e113298fc167062e0cd298ec0f11d314c6e72593199c4a37d298bc76905c6478c1ce810b035d4c5610b930aa62715b408a85831c6a392a988d30b0ed21dac987c3f5261b0b7482d530b87a60f4406853098a7a1d9a983c73922224b2412090dca60b05dc6658c5702d633d2981c6c301661a0294acf5f18c24a54637530182b60d7297fc70d0e1e043a97ec62325f71ce412c923ea5f3038405052f78c4e10d4325427d81ae09f24acc95914894bd6389870b06b519c63388716a5e715b42c352f18e7219f2977c1e703694bb60278142a5d70c740da4af984f60a82438c8710b4a16bc57c52e987520f2a973c80b11b61d1a972c4350ae616428d7d1af0525269e69e8d47053e32b20d0c1a1134d4b8e16b82dd0d854b8616b8292a5bf09ec1c252dd83de058269cc03b1a71311611082989883)) (q (ReplayFast.packedGroup 6 0x14a46408c83191232349c7930d0cd231e21a6c247066e05a4a678c8929a632049c78ddf052e534439c84a718fe19e41a69458a9a715340ae8169066e017c75094cb190d5346290815d00be4e3ca6686f101a1533e05680b90a6a14c46468c81080e4e3c6ef8db10c9a19cc33084a1187631d46458c7f1cfa397c12654cd815a02dc75080ef0a4a148c293852918f232046418c89191a19a49c754cb815a02e429084890a66323406882e318ee0874a63c24906a7397c038434d866e321c1a7834d06a6531c63a54c9880e36c2a63c05f02d202b405c852117b2061c61d8037092a01ac3c28e671da6093463b864d218e4a5c7508525190140b673f902ca98b0f9c63d54c383ee0582a60c76518f9435e0b38c7087870f9c1e14f838b32321a6e1c0dd00d9116e22d8c7f07f2531222dc0e929320174292805b298a004400b83fd19063e0ca60854321ae194c22d8c7505ce3b9c0688c7103b207ac63e8dc318f2530c63d87bd0e8a05d443c85baa1af03a4a4c805d0a4a118c2cc859518e232240f4818725ba435c9868dd718e60b9c63c8c7d03ba31d406f910a9f0753141fe8c830d0652642928457191a3e643278c7918f61d147c184630b3216546388c8903d2061c9ce81610a06446c13381090b1e19ec4e04f8398f6193c42188a51f055316a4c94c5191a193c8138843114a3e0c63d54c581d2526429294c108be117432985990b2a31d46388c8905ce07a42a490d6a98703a402e82dd261a32cc63d80d11dce322463e81e718e240cc19d8f20a9833a1442d94990a4a52fc1368c78a97f037c2aa54bd87ce4e52a5dc64f0d523b2ca5bc595190d10362a0840ca29f02048a754ad84e2322ca5682711916196c2998c8718f61d14348889f1076399ca5b54b98cb614cc7428e93296f117ca5ac017220552ce7cc8c8b295e52c61388c3aa95f037c16984852339490e27d9242a95b121c64354ab8baa380aa52c0a90ca23a043f0882d0db61aa4a528c82a9531944162821b001e005c003821d18ee0b8414a829b053a0e541788c730ff63a143c4902700da320461d94a9191214d40ef94a6a953018c2a281f901d240ea36dc651058a1b6aa53c2c500b237443d28e4f04360874445829d18ee1b7427a901d1c361a9c1c88e08a90319447b89480a94b076405b90e10a9a3a84a50c4070a7e018c32882c5207631dc74087e11cce20b43c286dd0d4e46fc27d8c7f1f2e36c461d50e18ca202dc0ec82c5190a3e6464080630a7e101ca5094a318fa438481d8c771d021f8442f882d26c21b7427486a709c1528e0f281dd1912175463954a1880e14fc6df84e709d21a9c2a88f39293f222c42e50e185da091c870549d905a1b82870c0e90d0609d27b8c003001e3dc2334c64d03da151403186730cc231d464582c50de23b740688c8501d230ec24e8ec9190619a46ef4ec98106148c3ce46698cc2322c64280e9187612743398c750c9a07b45ec876518fa19a46388ec9068231fc9ea8e5f1f2d19a623486690c9a018c870833727aa399c3c2807100da05a4018816102124a0a764c3ff0ce631c4764927d21ca1a9c35e87650fc93b263398c7500c64c3463c82c509d213ec64280df0eca31f40f080630ce631d420081ed0a822f6463e949f18e6175487284e7293a1ba476480d101d230eaa4fcc7d0ce631d420081ed0a822f640c6949f293a438493e86bd18ee48741c08adea93f3b2461d84a508d952767c2866900c6100421d843721c24a0c08485d10af543860b390e1020e3dea764cc71208e3b227ccd49d1f320b243278525293e22dc370549f8c9e120c45187710d21527632782c90a4a1fdc42386e0a93731e4164852501be1214a4d8c8b293a3b36421878d1d9a409aa4ec64f11161b82a4dc2c901be12148ce826518e952662408c86a2cf07d4a4c815f003a321c2408489090e321461d916719155266a4b81871875525e2448c86a92b1d946465493a2063202a48c65b07f214cc2324fed9fda1f8aa47c38d076a386a7adc52901ba3d6c0385169894645a2a46d48d18c212146c0548d88f211fc6354b019c862956026813e92bf257c52a837306de2c0252aca5506ea29ba94cc56f2531522e2f9851492bf265c4af837112fd334e8248cd299af522c66b84ef1909522e27884eb19053c4606e8f112905522602884529d4b03547525487808e0512a17c04b0e361c74a175485809e0512a17c401285d520e2759376a9030b4c3ce547f81ba126c2aa8eb700d551f6167903c940720fc28c89d5802a11724a7c94f1406045c4ea4fdb8ada3f6c2e2547b821606b2995c0ed265551e60c78e32a8ef121423c8c62a8eb123c6c545cd9ffa112a281c5030b9a4ed2847c621211d44863939120a8e7096413a5471810e04640e0546f8ad616942c1546d8ada04542c1546b8bd23fc2a34c43d20164032a33c5e91fe54a6626292990b8936be36a8daea8cb1c3c3898676a8c706e415244f9810e13e2a30c56f240544e6341848b227145ee387917aa8bf17842ee545d87b24872a2dc2590cfa516638983589dab0e8c1ce48cd919a3b5478353ef8e6a18ac9f75457805a00ac191539f8da2192a951c56f098a4a8c45686aaa44b1cd49124fa7805615dc7d3939f0bad515626786010bad514e34e8ddea8932f54a248c30a80f1c6438e871f1526501c5c7545181d2) (q (ReplayFast.packedGroup 6 0x19c6160802305a200ac00e8bd924b62334379866b8cd619c2466c02b0046007492d837d05a20b0407a8029021215e40868c7109ce31cc64195070c9a19cc6409509119a535aa84d1071c320e82a83c25f07b2442490e42d1804631d416882c518fa31e46598c7505a632341658c77058a31e416080290dd60a9c14a55058ec21aec38b55038ece1c2c3605377aa0a321a180c477225e078c0ef8c7118e60414a8283010f1e217c9bb84070a7e540aa82c17d18f5540e1e1847502c219840b48f5b1919540602a80630a4e44bc1e18bd91d0e223c3c48857060223749bb8169208e13a4203853f1b7e16fc23a950102ca197c00e85792505540602a912f07863a1c95687890b2e0c0463894ff82d20582761c65105a6092c3f0882d1d8553ee36c862f29f61ce412d826f0cf153f62538f28a9f700a41e18166a9f303bc06854f78a5214cc64288bf190153d60778ed0859b0b3463b54f384d2322a7a8cf5118f54dde897854d1906335c9bb4e9985ba3a62a75c6d908ae09bc33d54e78fc2399c422878508be00240374e5398e2078472945198a321172a72ce5921c5529624d8c86a25f0374a784e9f88f23d121e1d4f1225e0f0c0f48c70878752941e18c751d3e322c0ec867f01b609bc63c4e9f878631d40f481e703d631c46398c7d06825294a738e9f0f76379c0038e590f1653ac32693d4a9030b4ca4050338c561af433c4fa389f6159a1e1c3c301d607a4411d04718751b6e24e94e48787208c3d983c318f631f40f486db29cd23d606d94f08787208c3d983c303ea40cc6388c811f46323410f88f4a25f07ac63e503383b207d40f881f918e240cc8978c8890471e1441194f181d630eaa77c2c905e5208e41194ed84ca322a411c82329d3098463c482381b6447403843c384b203ac61d826104ca31e464580db07861e147cb807118fe127424594e919090f0e1308c7918f60cdc0ec882303d631f416383c2a9d701a403780dd092e122c6428c7f29d336e464054e783d2079c6388e6918e553962938ebaa9c71ef44228462a9c307cc3b554dd91122102a52c1e9208d52862cd84629f4707ac0758c3b1f4650de0b88c7a9f4730ec63e82d503ce07b46398c890a6a09847d180db18f1447624f8c869f4703ec03f81d908b639ca79cc597190d3bfe03180d120760b0417282db18ee31d463c8081043a3bfc12580db22161f84a52882d093a3ce464286a92942320a761c2d30a421b82702c64f091650dc2314df78a8e11d26f2c0ef1dcd2d0e29183fb09911f6e1348c7884d712ac645426784ce09ac63c8f9919151b6e19d8c7081d7098c075445b867631ea075cc870db631d41388c8b01d201745a18c7f0926116c642853d01d632041fc87db18ee431c1718c7d1dba3b9c6448c710a620d046f247db98ea09c464580eb1902194c22d8c85168631fc2498e810fc22114230859529bd03ae22d8c85095203aa22dc6db18ea09c464580e900ba116c640854729ba31dc6fb80d11dce07ac0f38c7118fa31cc1a087da9bef1b6c63a82e905ba31f463c80df18f60ce47d18df71da503ae07480eb18e20dee0c3905081d703a48288c750db6537463b854702d20dec63d8c791d860b7463981e701d52d0e36d82711916447403c8b43190a116c64083ff24792d0e1388c8b223a31ec3a2818718e201e43a78e051902121c2cc8b429c0b447403c916a8db709c46458e05190e447403c86db0932121c642916b19014476643804504e2322c074807b0f461294642845b19011b6e6438271191631d4646865105a61b6a702c271191631d4646865105a631fc64384930db709b463c8c7b0e8a1a4444f8e67108e4f6c125911d18fa52a435386da86f708741628271191603a402e8169030e31c463d833d1c0a092406887dd05d2204c63e83e706f53d0e0f481871e85537e3098c889c0b0b0c0ec81ed03d6079c0f48c8918fa31cc63883e707020cec81983c1104e39e470254dd8a8e03a402e90c705c631f40688ee705a207640f681e718e232241a090331c0a1eec4158c7b04da0f0c63c4e059c0a321a2a9c85f0aa53bfe329865119023bfc646511d81be321405580d300ba3a041268c7718f60ce419e8c7d18e2431c77e8539191a52b4640509385be31dc04082d918f20b9c64680570582037c2949092849f0e040cb401383c2015c1a0911d1d0e3a447498013049d4476006800f2239536e17294b318e943b616082d905b631d463e821d0682093c3dc90ec930314bc4c054d998e20d3c63e54d78eca3222935c10724d553560af8c70a9a7526c61d50d78b36435a0abc83b0f66534c19b834f18e231ec0b88156a9a736846cb8c810c9a198c23194d18916322a729ce5318f5533e353829aa9970cf463d5459802a005c0aa87b904953b5e42088431bce39640aa8013049503ae02e80eb01a10d4e245845f1dae01c21a6c081059a3a1a0aec15d00be05a419b8521030e30ec64394cd069a320429994cb191a31d417380d0869b017c0c39459190a533461d80ad0a4205740b48337069a11cc9c78f19094e320c63f8c8b0a5e39f40688c8d0f0a0b9c1718e6718ea3b4c63b434d80be061ca2c8c85190e30ec056815d02d20cdc1a98c8d0a5e14d46418c89069a3b7412e8c7486a719349ec86730cc231dc63a8c8b21c6127c1a95459815a02dc29285230a4e) (ReplayFast.packedGroup 6 0x31d40828c73021244bc2ff8c85191a14e429d8537190232242ef8c830cb617040758c3b01b631e4643848929d615745a3433f8a420b3463a810518e60a9c19f81df191215242a2853b01d632346408c851876196ca4c8772867f14841668c7500b20414639807f054e02ec3d28e870f4e39b472c8e85109a0cfc64685c30a7e14dc6408c850cb652d435dc5212932117a2e1c10518e601fc1538521059a31d402c80bb1cda1e9c426833f191a3a1c74280c3049e31f407a801d0052320c266829b06fa3c1c64485450a763204642865b07fa3b0422f8c3b08ee459c0ad807a899b320c646852100fe0a9c02c87a7109a3a1c3c487a511161a9c3f983c10b8232242a28c810cb61b721e0c5210056007426684cb07fa0fec2748c8118fe113c23b84a518760d569bb8070867f148407a80290a8e15242a18c811912320c2e08f0707fa533a127c2cd18ea01640828c7300fe041c15380f500520ee40ee83c10bfe541c736824f0a42151c2a485430f4e32046448c83109a170478383fd07021fa4266424faa0e39b41e085ff020a31cc1dc82cd18ea0424083802917b2093c3268f7b19020d0c19f8c768687077415380f5005608741c0914f1d02065c29587d90b7e320c74484e70d4e0a0219fc6e506a9093ea838e6d078217fc0828c7303ba0ee41668c750212041c07a802b00525374a8a833f190654441aa8ddd18ee16fc127433f80560f04a8a85ff020a31cc0ee82cd18ea0164083810929ba541c4148e6d077203d40148bd90d760d5463b875f070239947c58717032e0d0c19f86190b8622d43e881c08d7701645ec86a70ebe1c5c35d8b3eaa2b0f042ff810518e601fc15381dd059a31d402c802b020e0424a6e87a7109a541c73683b901ea00a4644951519061704783838118ee0d543539517899a0ff4a87551598e65444a89c4e709c217942ec551180b21a9c35e8b3f967e31daa6ed4dd191214c4a87cdf7190153765ec8df7190253742958c82aa0f0f042ff810518e607741668c7500b201fc0848107054e2f6405d95070a4a148c6408c831ef64e3aa83c3c1020a31cc0ee807f054e0b3463a80590bfe02ec01183c30a424cc2a6ec6f329771ae48a9c75f0e2d17fe01183c301a644bc068853d19090f060828c73059a31d401183c3191a0f04069912f01a2321429c853b0a6e32046448c830b8252dc2ff47e98d4e0d5463b45ffa0ca53742ff43c1991a1fa40828c7300fe0a9c0ee82cd18ea016478087a7109a1e94445802b297632241e0865b0ca23204645938f08e253f464184a3190a17042638c7e87830a9c8a986a7078152ee1668c75020a31cc03f81dd1e0200ac79d8c810cb645968b28c7a9e0314cc2978c81271e320a3f4c7350fd10f060828c7303ba0ee41668c7500b2041c153802907811fa63268c8d020a31cc0ee83b9059a31d402c8109020e0a9c0148bd90e2e18ac1e0c35518ee08741c083c105021aa4641914f0056008c1e185210a5214cc2708c851902156479443c180fe0a9c07a87e91d1239b43cf81970a6614bc2df8c811c06320a1aac29b220e0a52166c2cd069e0d5401183c30782034c89780d1190a14f429d876e878352ec640805b020a31cc166834f18fa077463d810702122f641aa8717066e01fc1539507191a543c64285250f4a20ac1e083e729d10f060ee82a700523c041e08c7706fa1aec9e6550f820a31cc166834f18fa52ec6409507191a542e01183c32639541e02d81dd00fe0a9c01183c30a6602ec44487772662321429981dd0a6e14ec6418c890b8217ea3bbc53304ce30eca4d848504d21ddc3278c8aa9770b341a7810702122f641aa8717005619b46fb84750a8a1dba166c109020e00a45ec825f059a3204168c66d0cea1c5a166cbd90212041c014825f0cd63234326810518e60a9c16680eb187652ec16881df191214ec64294d184c2526aa5dc53301ea00a489780db190a31e429b853b04d2320c6448c8b07fa1704245845f297620f463b87c710923c1ca67c4cd06fa533a168cbd90cd603ac61d8c8d0a66193403f82d0859b2f6408481070052097c3358c8d00460f0c06882cd1876099c0768c84859b008c1e180d101a62f6408481070052097c3358c8d0a6619340828c7300fe0a9c16682d1a9a21dda166c023078603440ef8c891d42416ca4d42a780522f6416082d12a0e3234a85825f054e31c408381090cd50a9e1668c81016a03d415380eb187650dc7c18154aa1b3e0c0ac42a78582008c1e182a72a0e323401482d12a16097c37380d10cc6322c32682cd190202e43de88451d42120c7c18462aa170cdc1668c8105a202d405580f504c231e41638c7d069e31c463d94f102e2054c6f3878b00e2534613294d0aa0f0b2463c826105a10b3616888cd191a0b5463e8023059a320c29f82c9196631e2166c2d1059a233464682cf059231dc82a8c78919b00ac46653319d420342166c2d11882130401582cd191a23363398df6859b0a9c00e80290db20b3c3f98c7705120912153c2d1059a323416782c918ee31e41538e188ce34cc40ac42cd85a20b0407a80290ce214f42a385490a8632146408c891906233412f833729320b34638859b1e424cc66f4934c859b00a416882c1119a097c5ec810502120d541a78c7d26620b32466c6ef0ce30b4416080290ce20a6c63b82c329d1))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c07a85210a8a14fc29c8c89190632140f18083225e0f041e2883e8783016463885451e7232221a1c05918e20a9c07a83430a42151429f85391912320c64281e3010644bc79c8e90868700ac236805908ee0f046f3878b01d630ec3368c75068631e482388f500e11aee25384a1208e322c73e8c7e8bf714a42fd434387860d0c16c94f70bf519b60758c3b0782379c3c587bb1cb211dc15386690cda31e405683428cdb11dc153865f8cbe01b2334d3410cbf001c12443c180b231c43348c7d0cbe02dc0ed8c73021604341e08c75054e00ac5ec84750c9a3dec1268c8d293a1f821e0c2e50781197e02c8c7101ea197a334c05918e203d40f0865f82a60f160758822868701646388057054e03d401583c505ba0b6416d82d7191a31d463e8c7703c202041a18e87225e321423684a7191619448718e5909521eec61d90471f1117de3dc90e2878b008c1e194f88783008c1e180d100b231c40158bd903c6076c6448c731f36042c2fb426b878609ac63c83c118ea0f14a7a45fb919a32322efc05908b631c21e2c26b18f20f0463a82d900b231c40f0808100ae0a9c01485210a8a14fc2a380bb0f4a32246418c8d1052222c35490ef066e1b8c326825e8783016463881e10102015c1538341078a14842a2854701763224646882921dd09ae02c8c7103c2015c153802b04d631d41a083c10a4215142a39069191217ec646426b84d631cc086810b00b231c40f0805700522f6416885df019e14842a2854704be41a46448c8d066e17ee41590ee8bbf2f641358c730216043416885de8bef0b4423a43c580b231c40f082a700560d041e0c343104e0f121a1ce931e2e438a135c05918e207841dc827701ea063413581970b7e0f041a185f71906380c35387e48bef03d402c8c7103c209ac0cb82a7010216fc1e0834318ea0d042fb8c89005611d432689810cd232321e0c5450a7e32242e08c8286870a9c02c8c7103c2015c13b834320d2222c01583c1191a177c326866d2072320c35486dc868700ac2908343078319cc23a43438a4232342979351190509ae02c8c7103c2020402b82a70f9239b43c480bb049e31d413582e7191a14a4642852100b200ac6d8846d187611dc166d04700e109ae290802b00460f0c06884750ce632342948ea0849f1f24749821d0682092202cc02b04d632341a1950f049e09ac64682e718ea0ba463e82e318ee01647a84297867231ea02cc24f04d632341738c7500b2041463982e918fa0b8c63b8381043a0b7463c88f5059a033c03f82a701ea00ac3ec8e931d121f1c7438281032e14ac35382968687093c1358c8d05ce31d41718c77043a0b7463c88f505d231f4067810518e6042408382a717b219347bd8c8106861f7c125426b849e09ac63c82d705b231dc63a83c10fb217ec3268e808bf70f043ec824f04d631e416c8c7505ae31dc10e9493049e033c2efc02b08e90f060828c73049e09ac63c82db18fa0b5c63b838105b231d410e82cd019e0a9c07a802b1d121f1c14081970d4e1aa414bc5bf09ce320a135c297190209ac63a824f019e00ac12b8474852f09ac63a80eb187601540828c73049e0b9463e88f5059a01fc15385330f4a1ff4a6288f529dd09ae47a82cd049e033c0828c7300fe0a9c0158297191214d41e08c3b295a32042ef864d0ca209ac23745df91ea453c63b82e122ca31f2266c79d1d765204326803719163d8c63f42978056133429485330a5e3c046428c871902320c3268f29052e5324a7e847718fe30ec6458f970f1a2294348874518f5133647a94f107830b3402c810518e601fc1538e87049e033c01583c11902525ca5c43c188ea11b432684770f390b3612780cf018204146398109020e0a9c0158023015202dc0ef81dd191231f46eb80eb05ca323461d8c75059a320419fd49723390b361e18bd91dfe322c3328474849f0424083802b00460f0c5ec82cd18ea0cfc06880d3078232342668c830bbe32040788de518f2093c23a846d08ee43843328c8a849f008c1e1833f01a23a841e08c8d1bca31e429480d3049e31f41668c75020a31cc03f94a70bbe32042668c830c9a4e3a2efc3c1191a008c1e1833f01a20b3463a82a70bbd13361e08c8d00460f0c19f80d1059a31d415384cd1902177e06980eb1d42170ea4c919d187513361e08c8d0a5e008c1e1833f01a2034c1278c7d059a31d40848107054e00ac5ec847508da193439a84770e2e18ac32f8c8b0dc222dc7498de5049652a463c43c180460f0c19f80d101a6093c63e82cd18ea01640828c7300fe042408382a701ea00ac0148bd90ec21d9438b8c8903be0f04641852d0b8202ec3d38e6d109a3c1c1be84cd053631dc8a7864d0de51336353862b2a2d0f0635c9512867f0b3463a85c3067e31dc10e8521049e01640828c7300fe04240a482a701ea17ec64085450a7e151c64485df190632340ef85c11f5a1aa43d287a71ba213343c287cb1cb221343288ed30782322c11f869f150241cc5d445fb8ebe32141668c750b860cfc63b852100b20414639807f054e1aec64685490a86322464181df0b8202ec44485fa8d770874290810518e60a9c881865b0fc2453c42281df0d7632241fe854119051d7e2e1833f18ee1484061824f18fa0b3463a810518e60a9c29c8efd0a7632046468c890cb6077c8a745c3859a) (ReplayFast.packedGroup 6 0x14ac6468c8919061754a5d84e68027008c1e181971912004c0ac8c8d0a920344750826b190252640ac8c8d032e32240758c3b00b231c41538057069a004c13483c106861e820acc013032e322401180bb18e6056463c8ee9190a09ac640824f18ea09a415380eb0b8505661358c81049e31d40cb8c890026008c0758edd187652bc6424013869a093c63a826b1902016463882a704ce05642ef8c8d0cb6004c63e82db05c231e463b94db1d0232143f0884520ca52446418db518fd0566067834d049e31d40cb8c8904d6320402c8c7101ea02a489788f5190a31e433682dd05ae05646468c770f76196ca7245df869a093c63a805918e20a9c07a82e905c631f463b81e106823b62133c34d049e31d40cb8c89017631cc02c8c71054e03d42ea8c830106099c2ef8c8d05d231f40f08ec68bbf099c05d8c73032e32242ea8c830b7e0d341278c7504d6320402c8c71054e196c0098ecb18fa1aa41708c7684cf033c1a681971912016463880f5015244bc47a8c8518f219b416e82d702b2323463b87b5109202ec639826b190216fc2ea88d51905093e02c8c7104d632047c180eb1876099c16c8c7911ea016463882e518fa078416f8c7701020a9c1274267832e322405d8c73021a042c02c8c71054e03d40148bd904d20d341338c8d0cd60f0412f83371d220d0e0f094c084cf0d0c1338c3b04d65344640434d84d6320402c8f8318e1099e135826719010d0e0cb8c8900463b74642426980460f0c069912f01a214ec6424197817631cc2fa834304d20cdc014819718ea0b9412f8bd9021a042c33590d284d3065c63a834305ca016463881e304d632042cd80bb18e6043408582a701ea00a45ec8f210f7a21141348e910102020c0088c77190611941ca864d2086097c35f83510e2d09a61358c8111ea17fc1348c79069a32321a1c19718ea09ac6408023078631f42ef834301a644bc47a8c8518f23a6416c8c8d04d20d3632794f2868731f41358c8101ea016463885df1e421ef44228e79032e31d40f1859b017631cc0858057054e00a4748834d002231dc23282df0c9a097c39b835a832f0d0c63c826b190217ec646865b032e09ac640805918e203d416b82db18ee31f41a085f71e41065e02c8c710cc609ac64085fb191a196c02c8c7103c6166c15381968bf70d0c63c805918e2078c1358c810b3602ec63982a701ea0f0c16e85ff078220fc7488169066e0d0463e83f101de0f8c0cf8218878302ec639802b005202040418c770782320a1a1c34329e1116e32d8196868723d402c8c7103c609ac640859b017631cc153802b0052065c32d8c8d068602040418c7719060b8c1e0c5430d7a0a6c0d584e68687016463882a703c609ac640859b049f03d4823883e832f3ebc9c58464817702ec1a18c8d00460f0c16e85ff29f20d0c646805918e2076c03f826b1902015c15385210a86152429e87a719063224642884507fa166ca4c845c8177016463880bb18ea532c63c819704d6320401183c3078231e447a87b8832f23d41a18c8d017631d402c8c7103b609ac64082a701ea00ac06782e905c631f463b83410702093c3dc81970a5616fc64186ed09cd0d0e05d8c7500b231c40ed826b19020a9c32d853308b61d7c63c88f506860d042fd8c7c8ebf116c1358c81017631d432d805918e20b5c63b8f8321d9116e1358c81017631d432d805918e2116c331d4cb04d1116e02c8c71017631d4a65834384d63204299805918e2076c153807f017631d432d88e284d309ac640805918e203d401183c301a644bc0688c850a7614dc6448f8d190502ee1358c8100b231c407a802300520f0c05d834301a644bc47a8c8518f20b647688e991dbe097c29b8c8d19120cdc1348c831916193c7c6434386860164638866305ca31f422d87b88cc701fc02c8c7103b60a9c05d834304d6320407a802904be0cdc3af434384d6320401183c30a6614946468c8505ce4c7205dc18d00b209ac05d8265068502ee3318c8501760b94a854663831a02ec172879d0c9a016463881db00fe09ac6408057054e14943bb87a7191a21143318c8b09065284a6b479d84d6016447a85ff18f209a41a140bb8176322c3ce88f50fb51e7602c8c7118fa02ec6458663191a177c1358c810a661e723dcc26b19020164638879d80fe076c07a82a70ebf3e0c74840bb98fa06341358c8100b2008c1e1868306860b9c05d83c18a42149499840bb80b209ac0c6868306860b9c2ff8c7103b601fc6408057054e03d405d8de70bbe54321a1d2ff28ca19dc388810e84d70164638805704d62f641e0834318ea1d7c63981db054e01fc3398c8d04ae19d4326802307861d9c3708545105a034406987a68ebf042c08682d08bf70b6c1708c7918ee23d48a7434380b231c4a65834284d753c402c904704d602b4290802b00e211dc236426b86860164638826b190a14a42938c8d191217ec63a8341298109ae29080f5016e016463887850f6605541a18c870b2e32243368c79299a1e343fe87851cce02b429083c10686008c1e180d10ebe31d433982e5269e323463e8c7729de0eec135475f878219341a1805918e2008c1e183411d021b7663e903b18ed19b602c8c7100460f0c33643c180560f0423a466d9e8e03cc63e8ed1068231d21e2c037225e3c442a88c8309d243921e0c05918e2)) (q (ReplayFast.packedGroup 6 0x9240b48341032f0584638410d81d630ec2428059015631d416288f500260f0c0f08c71021a0924733878529fe01c2086c0ab052e31d2055c05905da03ac61d819705ce32341338c850156526c64040ab84ca02ac0cb8c8b04ae400c08640ab832e0b9c646805904ce321429482df18ee02041728c7d0582018447a80eb1876004c1e1821f060232040558c8b069e32242e1864d04ba059c63881e121250d3e0758c3b00aa004c0f286db111e00c442b85fe86030bb407594d2815703ac61d86670156170c6444267832e016413382c105ce323416f8c7705ca31f41aa88f5069e0e443fb83008723211c36f434f85ce323416f8c7705ca31f40758c3b11ea14cc64084a70942322c63f834f1f2d0d560758c3b11ea11dc35386a91906490c63f803700da0d3e3c687fd060352f463d426780b2065c1328c8b021a03ac61d82e518fa0b9c64688f504ae400c63d8c8104ce122c3fe8ecc821b087c02c80eb1876065c16f8c7705ce323406780610026320c354810d1f2e31fc028802f07fe101464086c90916193c12b8b52832f01841e18301190a39ec641834f032e32021a7c301190a01841e18ee0832f03ac61d94970602321403094ed07fa016447a80eb18760f0c068853d191a193c76681970ffa229442294ef0d221e3c63d837500e10c06030805911ea0bb40758c3b00aa0f0c1328c8b093a034429083010bf632047cc8c8d043e15242a1825f1912320c19b85f701060d54638834f18f64cbc63e43558b3619c49a68005108a1e3c135430181d630ec645805911ea004c1e18355190219cc2a2853f191a3224641825904a6059c18085de86ab193429080eb1876127402c8f99191a150c6418ec11d0a216ca5f430183c631c202cc05918f10b5e2b382d722590b4e2568fa2854f525c3b9426b890a370a02cc05904de322a05dc4911e2102ae2518c7f190e11dc0758c3b0602540202cc2a700b20f0c3288653191a320416e8ee280b3016402f806118e231d405580bb2996241205dc05901561a0c88d893318f61d1464340ab80b2018c030805f0d0645ec8fe805900c203ac61d8c7500be31c463d8171067a062c473405980b232340758c3b0786098463a80ab1cee034463b80bb1d02399c3c2835501d6447461d415f82d2057a055c2d301d630ec1e180cf0a4202ac1348c81117e151429f8c851912320c24e8ec91d86077c0f2821d18e631f463b839520a909a62458772815703ac61d8013078609a413580ab108605a472c8f3f02bd01660758c3b0786016416e8c8501a244bc29085470a8615246408c8319123b0404188431d0a39641308c751f223a0463e8c770dd6415427a8395072229a22ffc02f07fe101c63f8c83091e520a1e0cc8118ea0b1402d912f0a42004c1e194b3191a150c2a48c831912020c1fe949907824e343d2888f1d0e194c72c87851d0a322c22e90d7066e197ca5843c180260f0c0f18c7101d652dc61d934d1086211472c878f00e2197c0b483c08bf731e410f853f190615146448547191a23d4009825f0bee53c42efc49d0bbd17de0f181e529b1177e02a80830592148475f8ebb209200c41ff8de28b87151423a83ff18fe00dc2038c83190e126c788445f80260f0c2cc8c71069e059a1f3c2c511ea004c1e187891d2601c43348169208e0f0619b815e86f3122424a8c8118fe14e47b1434d9f3a320a1a1cc7720be31ca056c0ad18f223d4645853d078631ec1bc84770966129c2568c3b1902321c63f817d00e20d343c2883b1cce03c41328c75078231dc9ec8ee7068631c405b9352878303c429e935b1dce31c21bcc0ad19160de42a68ea086f331ec63c853d0786321c1a680d1190e017402f80631876062c8238c81091223a21a6c8f505d20b8c1738c7d18ee31d419c8ed31cce1e141388c3b02fa01c424a848918fe32041ff91688687017402f8c3b1d5631c2056c0ad18f50b5e2f58566815b321c6e580ad00ba017c61d818b208e1d0c47740ad87860162055c05f00ca23d463c912f190a02b405580d3078602ec74c88bf1dbe09ac6468c811912210c3278e59296e3814003824b054f098463a426991ea31e48978c850786019405d88bf190231c47c1904718e223d463c912f190a0f0c03280bb117e320424580ad015202ac1348c891dbe018463a865328b23b5c22f4269a08e31c447a8c79225e32141e18065017622fc640848b015a09a413594a100c2194c63a4269891621044228de70f1e44dc002806e817730ec47a8c79015a004c1e182dd05b20b5c6468c7518ee194474082691902122c05d94e684d330ec47a8c7905b631f4153826918f50a9e638904711ea31e416c8c7505b631f41a082dd191a194416b8c771d02399c3c287dd1bce44bc64280a902a600140378477092e45ac63f4269987609a463a833911ea31e48978c85015a034c1e1805f1d32323432893db0fba1f847338813108a229c3c2826b05ee321c0be8745093e01bc1bc868f29ce00c401b83250c6e320463f824529f636e2135c3c301a644bc64288f518f23a6464688bf01a2320429b819707fa320a134c8f529d1099e1f394ee849f06d463941978916409a0acc1e529bd04361e18061269e31dc3c2884701a20b9c646852f28f902ee0b48161208d01660798e9880272f64015826b190202ec639810b021a004c29085330a62) (q (ReplayFast.packedGroup 6 0x3ac61d8055001e034c0c8888f0f0a057c63f82490062093610f800f018202f40758c3b0026097c326802f25a60ffc64182651902237c6454249815a31c463e81e101d630ec02a800f01a60644a1b8e4c832331f40568c71001e02f40758c3b00260204041800d18ee320c110936918fe057c3c287b318f605c4653415f801e03ac61d814b1d41056663e815918ea057c0c88c7f0026020463b82270106320c00780bd26d106460af800d015a31c40f0800f1d420cdc0568c7101d630ec0c887b3286e054a0c8c0eb18761e140a5415f815a31c40f080eb18760cdc0558c790f6e31ea0aec21f205905660568c7118fa078400780d301d630ec02c867e821b3214078800e817703bc63c40ad80260f0c0b08213001d02ae077800f81d630ec0868c81015a32140078547191a0164643849b1eb5016607593771875003e0758c3b00b2411c0868c81015631d4007805918e2078463e83c300c640ec63b81590f0a399c9ad8c7a80b302b4642810d190201640558c75058a03ac61d80130786059c0b0833702d205643c28e6704920934003864d271e3c6464180bb18fd05660568c85021a32040758c3b00b223d40a5807118fe11dc1ff846c801f02b4642815d021a32040318059015631d416280eb187623d41e1819118ee056463f80370922052c75d87850106003c7338c83049214fc81d829718f905660c88c7702ba0434640806300b202ac63a82c501d630ec47a805507860ffc0ac8e870106320c29f80d105c632340af864d1ee2065e23b8dde82bf04346408083190614fc0558c751ec624c43288c8a82b30434640815908da05640ae810d190201640558c7511ea151c29f8c8d1906020c238864d02be529c63e4191815a32140ae810d190201640558c75058a03ac61d88f500aa02048a790691d0e19344458789029631fc1ff815920062514641903d191905660758c3b00b202ac63a847707cd052e01b84911b8502b60ae810d1902018c02c80ab18ea0b140758c3b11ea01541e18539029602b406882e318ee02040ac8e87229e1e243268f971b7231fa0acc14b021a3204031853907860344174815882970434640853900c603ac61d8059015631d447a83c304d2056481d8c77032219346dc8c7f006e065c42587891d2601a40a58ed2832f099c0868c810a720644326846f07ee065c6418c8d0786018c1348159207631dc354815d099213a42b34191832e320c646810d190214e41e1806304ce09a40ac903b18ee1aa40558c75043a057402c82c500263a043ec8e8910920a041be856709d2132c2df8191049d09a60cb8c8301060434640853902ba018c02c80ab18ea0b1447a83c304d2453c0af86dc84d301640558c75058a23d40cb8c83010603ac61d815d191a04346408539099a09a4645864d06f2321a0afc15d00b202ac63a82c501d630ec47a805500260f0c6e888e3000e0cdc1a08e4d02be31c2134c197190632340868c810a72057402c80ab18ea0b140758c3b11ea01541e186511dfe42540acc15918f9099e646810d1902057402c80ab18ea0b140758c3b08ee129c1f38c8b116e19443704197821a32049c780ab0786043464080631cf601641768c8d032e0bac63e853902ba31d416280eb187623d4009864d04ce11dc2538f711ca6059c2668739294640cc7014267821a377c6404197821a320429c815d00c603ac61d8059015631d41e1903b1dfe31dc64584a7200619341698e8118fe399c01b878526821254643415d821a32040318059015631d416280eb187623d41e1852102ba394c8238c7d207631dc0cb8c8504ce09a46468db90a5e31fc6418037200601a425387851916399c3288e80832f065c6448059015631d416288f501d630ec0ae8e5318fa043464080630a52375c646426987860434640806304ce32342978c830a4201640558c75058a23d40758c3b02ba394c63e903b18ee19347408ddf1cce1e1435d4267832e322402c80ab18ea0b1447a80eb187605747298c7d021a32040318dd6832f01640558c75058a23d40758c3b02ba394c63e810d1902018c1e185270a6a14b46428c8d19060ba473d415d80260f0c0ae410d80260f0c08680b7032e05760b0815d02cd04360558c75021a32141338059058a03ac61d88f5054d052e19b8013078605a40a594d484cf196c32980ad1919065e0868c8500b202ac63a82c501d630ec47a8c71032e19341338c8d015a122c134853119123e0ca60834127aa1f747338de70f0a437c002934084cf03ac61d8059015631d416288f5067d065e6388059015631d416280eb187623d402a8197191a196c299845b12623744471888f000e05346274197821a321402c80ab18ea0b140758c3b11ea02b4329848b11be320c7ce8c771d02399c3c282cc821b115c02c80ab18ea0b140758c3b11ea0f0ca5783c1090a149464687730c9a043463b82e301a2017c638819704ce020c1a6426780aa223c7438ebb0f421e14749800700e20534124419783c2099c63e410d815631d40758c3b00b252bc64684570782043463e82e9032e099c7b08c7084cf078ca6b4197815631d410e80810a4a03ac61d848500b20b1447a805500260f0c4478e870f421e147498071049205a40a68196821b02ac63a821d010214940758c3b090a016416288f500aa004c1e1810d111e3a1c3c28e9300e2) (ReplayFast.packedGroup 6 0xcc9e84ba982de4d625bac59526ad2d4e2f18fd286ab072c1aa437983860de25a6c6cb1ea907be0f78e50968f039ca164b3f8bd2164a540c3db262d29d618e926c94d300745ba481d85863a9a3a5c74b1039295e1d191c6931b0d9c52b41a98c1a06a2204c3ff081216424c0c6c10d8e151c8c7496581c63e924a7c0e322ad25160268e3e926304f40a0804f200d24160ed93c081130a7c04448f98a6e3e8a1f6c3ed0eb923d62ea8ddc91d30b8c35e8fbc91cf1c348bc417b82f65234244848108f6317a0bdc17b11ce12542468c6491cf35e424d8c5c82f705ec6bd48e38bd2185a46fc70b0e260d2a46ac137024e45b2466c5eb0da2157c21c8514909b186c34285a5109922fe1ff8e6a916f0da41dd884291171b548794889877238da426c6871c1d211e25f8f190979210e1878e36905b1a1c87a482b82c203f40848c3c905309441ae42a78d420a9a413c42d0b19208e12a82590de51fde39b923906320f648ca47e984b20d5a3f2d00724863f4a3f0c6d51f9d1f7e29e80128fbb16b458c47db8e3a403a343d07910cd197630d86870cb91f6620e856b022a42f20bdc17b1b151f3e9e285670c2d1f2e08c85888f931f245308a9306d629323e4c7c915420dc456547c986c60d9c595460b81a2182c37587c90eae540a3e4c5db0bae3e043868711248e46a43b7901f0d911eee3dd80d10c1a4f223ddc60b1ead1ee63728f950d921b3c05947b78e6e4af23a5c7b70b521d2a3dbc7b70b5a16c459a47b7931616944c647a58bde16323cec14d06991dde185832a8ee71a7c88d475f85ca097a3a2c7810cbd087610e8d988e03063c1dd8e4b0f9e0e1a37cc4c514921aaa36fc18f070d1b762fd876a8db71b3487946bf879a17ec92346bb87464fca354c30f11851a3e01d84232726022a33fc8931c8e19c6a1e863c8cdb02bc38893848cd3016433c4663a5722cec20c8b5c8cbf186c39487008cb70c2c47c40ad8c4a02bc70f822100920abc056463b8e6a181c37787668bff1a1488f45fb87ea4c343b445f7835a06cc0f985d68bbf102c23645cf803e00a409f45c385ca3d22296c0c123f513d609a812522d913ce4a784f3022a04644b244f3933e044c53a44cd8232413a265c0e9218d11be39a876a88bf3c343b5445b9b7e36cc25b444181f21eaa1f3c04d0092075a1e2c5e90266163c1e1c5730aea4b2a1e0c0ff035d0de607f81e7035d0d56071834f808e027a1a6c11306ca05fc94e90968697102c2384007800e0d2c345868917590d2e92e8bb486871c0c896433f805a0a4c14c82e322c50c061ca85d285d74f943ae42df8dee1d1a166c3c723b604141ad42cb8ae64bea153c441048237ba14bc41d0c7509ae222915884d31be41cc42678056008409e424f849e045408b89d6849f28140898a76849b018417391dc8497150482c4249943e044c54942278eb20fd2105c55f1b99064618c92ea80634c140188191197a05e4621419182e605bc61f417ba91a124463341778c561894352415f80fa0b0c14f8e4e82bb1b542b34159898a13cc84541578596453a0a9c119222a1622086c71f264503ae21b93c6818b1b3c36040bb81f63ab205cc5a5238102d636782890d8d02be26b8f58815b027406080e71c2a0a52055c0e70139026e0f391af188203fc91940678daa026a02cc7130e160d62018c17702ea05f40bd401385d240ba007c05d213d00361d58e42800f2d346d48b5a800b1b347ca40038006003c0778c79058e31f41618c77059232341628c75017202d40758c3b000a3204003878502ae117c6434007801e3a840758c3b01de31e40028c81090a02b463880d3286e01c2002c003058e31f41618c77059232341628c75001e030c5ec86731b420d2c1a89296800702b400780d301d630ec0018ea10a4e14a40028c89191a31d472994c0800b001464080eb1876149c2948c89191a19cc2e14005801e1494750400380b2000c06287851076019c0038c75000a0d2c1a8800d1902003c75080ad18e202f40098bd902ba31fc9aa8c86801b003c75080ad18e2078c64481db18e603ac61d8bd90b863e6c1684005801e3a84062878d114a001c63a80c101d630ec8b0826518f61934645849d0e821a42001c067000e31d400180ab18f202b4638800f01a603ac61d80551c9a00c400280371ce631fc19b824c800702b4638800f01a603040758c3b00260f0c5ec8081010601fc0578003001a31dc6418c7300d2089c1ca8785203a410c0da87b30d9e173c0a993491e55001e05680eb1876411c0338007018a1e1473387b3015a31c40078013041631ec9ad8f410685001e0558c7900ce02b4638800f01d630ec05d800703c6322475080c50f0a1e3c733885f021a3204a579494821b003c0568c711d42078c64481db18e6030c05e80eb1876004c0868159078a31fa0acc05107fe00bc10d824b0c9a3c62086c00f1d4203aca528c3a818b003c75080d301d630eca528070800f02ac63c80ad18e2003c06980c301d630ec02a888f1d0e393406287851d26001c038824b08ee11643268473190102ee0568c71001e034c0758c3b010201fc0578c7718e645047304067801e02ec00780d301d630ec02a80ad18e231f40f081911d0e3a4c44787850186057c63f815918ea0d0433f88e30cd20434326806704d63c64640415982b202b46388c7d03c2)))) (q (q (ReplayFast.packedGroup 6 0x3b14480490fa8462cf2485c12111ed241e372933e9203180c3b348f780364b2a479c01b045e4b2c3188ed291df0f6c476c6ed0ed120b6923870d0bc2404c2eb469b82663fe21c2c73508de1d9c1dc86d9070a1bf435641598dca434a064c6d11b99031e21887a480c70d540e5813d1d9e0502030c01b026a495202fc0fd02c101769358160804b1b3c36140238b62045414b401b8036244c88689068037009400d86a31279006e00d836d004623b2012c0230036244c01288ed221a0db44834025804a372c0308912804b01746e58927004623bc11b89190b560534031802508b23ce4499402591ee244c063805f004a24e414a8027121e09ec676406380c6017c68040bd8836186c416405d866e008c6e592451201006e6e5801b00be249401188ed0b5a017458c890680bb44344894053829a0c2491a402786261eea00dc927004e4174489805300ba083c489910d00350176499805d041e244a02ec91300ba0186886890a80bb031c05e8f7f11e6180c495856f0bea1ca4309891300c6017425e84b70d06104c21e892f0c36396c716830710aa243a029c9132196242c10a88ef029a3d5200dc8f31216248c01188ef0b4e006a011c2151225006e02f8023003605a40a68115027e32fa013d05d00c6017479c8939004e12f434a892f00a6185c4718af680a7017403184bd0d0612dc20990cf112238bc49389130bea180c495856f2116247c21b8923042a42942d388ee804f417401380530d35009e0138f390192157c270891f0a9a24e439a891300c6018402e867b0cfa444425d86d90e2218644cd8413124e17a40ac820f248e175c479890f1d2624aa7b8c5e31fe92bde2f58af69ec71c3461e491b8b7e137a34dc69b0d3a246a0acc5f50c06056449546ff8dfe0ca27adc0a900d5244e48987711b9624f27aac06300be33c467a859519ed3d4609c83b327ba1c5419a4f478b3234a2699c41d109933a619d833919d119b63368d329e7f10f45cd4f3980c6018479bc62b0dca465a799c5711b390e5e38b839727711afe1d186be9e571cd40bb86e521a63ccc3404f218eae31a278fc56f28f13c662a1876696732ce4636933b1b1924de0998937190f1c5461e4c698d821b1c17193b896732ce46438c689e2f053412383489e2b10e49cf4f118be2164a786c11528dd3c1e01580231e3e4082780cf930fae17ac7514eff8e0e1c240874ee9810e000a23ec47d28e93b8e6c28d8f08f2364a501c7cb023235e228ccafd0ee22d6a008ca03002214622e8c5d10a824b12770d4e302a91b86764949f0a520b243704edf97622e545d1908b16d13b764c38b0b164e2c6c57f89f1022a13147ed4ed9a122225c46b82de9daf366c2c84b058ade2c12213c57f007a109a769c7171da315e42bb802e87772b2c59583bb15e93b363b88afe9d971b541054ec98a521552763c1ed0c2d3b163b587df0c2d3b0e40884370abe43c42b98f3b096d3b0605a85431f892a262d985a9135d258e5d0845917710dbe4b18b21137a0dbc5444eaf8d9e18cc14386c29d530e9c1448eae84d309a41d04e75816639541ac48fb8b4a23ea67ec54326792ab603f8e74930b165c482439383e20e4ca3d49759d521d1a4b7c71d1e291eee1e683a3073119b619e8cfc8c17011422944db9ae62b14696416d82da341a265c7bb031a132c26d82e10cda178406780790c061f3a26dc0e903d60174068805d09b6182a3ddc4cb01d207ac02e818d04320f449c1870d0f7525b612789510232259a3bdc77b12da25d42d2896e92db169c2d88ab88ef725b455685ad1561132e074805d031a179c265866d1d823b0c26e80130c0645c42ec81a10e221b0c3ac86cf0ef649dc0c48f1f2721258e4c2944f12c53b0e2f385db0bba1c443b286c89d83136c2ed85dd1bae1c4436444cb8996136c2f086010bb53afe01c80d7053e03e40dc8f369d771da4986876a9d5b180c30b4eab81020b0c7434ea7a62a089a750d0cb079e17ea14bc41d239e0a5a74fc51b22be145274cc1190ad610749574c9984ce3262749c56f031e1be2748c54321f139f639b86030ed539de1da8a1e9ce70f7c9944e6d8bbe1a02735d00d0b263f84733c575027936862ba8da09ccb035c41f4e61a10238e272cc1f30361394e9738df49ca327c45308113130d39363b581eb08bd38fe01580210289207e0c7856d103e0e1a70fc0510c8e3b1270ac22d047200ba13ec1b904f9383670694849bff4f1410c4a79a22a38e24b4c969283204540898a7892d326944a9811912d1092612489c69ba346f454949cd861642d24a0c9411ba227641ba89cc9ba325041b9836f13e536a657289e7023229426d0c099027936663b58d9783e2117a6c5cd9704be0b9c9a24d79a1020caa653cb1f0ee22ed24c2c37106e62612646d1bb142517de2fb85dc9917042c0d94c89824604c401747b98c561ee23f2c5e30fc91f7e07887de859b0c7416642d38a6e0b4a643c48328ed32162698fa699070e9c9f04c8181b601c263fc5e126f931f6294936094d300a45344ba78da22e9a145c637051509f60ee827c98f714ac8934c7989d62d0a46fc70511bd0d0e2f58342899701742654c778a4a3a7a079c0f3226131d62f792cc98e71784a2a4c71830a37fa633c62b27d1313e31793ba973718945cd4225844a4e6a621d413283530ee06a93a697b3) (q (ReplayFast.packedGroup 6 0x2b64013c027105b180c4164027879a45dc01386bb046e0bec04d4ed78bda2a9a00dc01b1dad3bee00d91909db7006c8304ed380364c42768c01b1da53b3e00d8ed08d7f006c35f4ec580363b124a2c01b12890f0e00d83c29d77006c75d4e1580363852644c01b1911260600d89809d4f006c94d48d5803623523efc01b0fbd0f1600d83c48497006c1254ea1803645b227ac01b09e939ee00d8e7a9d33006c8164e2780364da2009c01b002537be00d92829baf006c6f74d9f80363b6a6cdc01b26d9361e00d926685f3006c17c4d7f80364c2a6bac01b2629350600d93649a03006c9b94cff80364c32153c01b054d33b600d92d28793006c1e44cbf8036427a659c01b2499328600d8ca098e7006c86e45598036156261bc01b24b52fd600d926496b3006c8634b518036416a5a5c01b20752d1600d8cb2966f006c7d54b2f80363f3258cc01b1bad090e00d824281a3006c0684af78036367a017c01b005d2b7600d8d9a95b3372c28c495d823204544ae4ad7a5ba0d6a086c6d502192b5648f8fc495a7180c7f24aa780364ad236dc7e10db60a2a54cc60327062a642ed4a9f90d251ba518c861061e1df2383cddf0d0107be6e581ee85af3e042ed41ef83de180c28c8a31169e2b6c0f7801b21962a9418785e5042e1c1c4cd8b551d5a186c2ad93c926160b5c386876d145e4e0c7f286d9031a41ec5ab4a31922607ba4fdcff7153d244e2f0860312261f3c4f4c70d18fd266e00d87350c764f2249ac5e112251c1e00d87030e0e180c6398217279124be30d90ff2029243e08c8e3910ce21ac44b880b06560cb437e91f285370a6c9e682e10ed11dde31593028e930ee449c46dd8d9a4fe231cc18f28da17ee7f4838683df372c59d851903de17ec34180070e6a18e45a58add16a215b449a8dd113362a9c36e83af13f6243c3a4818f0eee0ee44008b2f0ed51b7600d80070e6a1b745a88007126a24bc6e8493580361cd41d58229046e2a9c36e8a31061e0ee410789fb031e207c2fa876702b21b645ac861d20f518e6003868315b62d3c5a4856d13d237444cd8aa506ce448490089350c7246c24cdc01b0e6a0f3c865917f1336516c3f493290dca380c7c281f719423ea24f4c01b0ada1cd41d58229154a1b741dc820f13f2063c40f83870bea206c0ac84550c3a2d5a4cdc01b1d4117ee2fd8b5a927b006c36e492f8772083c3a4c9fb121e063c3bb8749070d17ee00d81ef0a322d3c56d892f169229ac2b6893d154a1cdc1e790cb0bea17ec1d789f9031e04642e391890eed24f6393836712ea24d62d28b40925f2b6c38f83ab169215b41148aa5061e369436686d516ae28bc30e827b08aa206c1c5818f0f73083c4fc478384b2319a2e9c3ab045111561878727116907be6e581ef166108a600d87371d4107be59d81ef04521cd45a7841d16922d5c5ad83810e7e3f021c0c4c5083a1e0c927845486671b642fa90d284532d3c20e8b5b07022d520f7cdcb045207bc372862b0e6a1d9c3b481f90ba64b5c818802b0e2e4dbc3a886c083df2cc459d82290d4a001c0f7818d08962d3c20e8cff083a2d245aa9123113221a44488e2f0ada3ec48aa85c70b0e130c2cb81e306662ea2114cdcb045108ae0148fb4845308a438a87110e1a1c1c11586e50f8224bc3dc868108163caa497c70d0ba21d9a3e0d3ef18ce1b8e6df87b884572cc41158b3a87071c3496285d11ead08ae11480070d4a0e0c2b4844b169e107468a851916b62d5411587230c3635d472d83cf061e2a9232cc77115f90e0e56b86e315a508a66e582290eae0e0c31586e5228a36fc32c4383966208a459d86a5000e112c5a7841d1a2a2d2456d818f0bda27e2114cdcb045236fc1c1862b0dca19668cb825900361cd4869863b0ed24c542e1438396762d6c5aa8b4f0cc60e064268b408453372c114437f80361d6498883031d4d08a61148b31215e112c5a480070d4a2d3c59d86a70ada10746a0892f1a2a35fc26186e307020e0c6ba87650d92362430c8631059e396c9598d7d0cb20dfc9d446e3883a2b7456c884d15a908a611489390dc61c6439787c120da1bb435a82930eba04341da8b31126a27e2371cb3104522d2437189398e6a44f2371c44b000e1a945a78b3b0ada10746ba822b1a290dfe90886e284572b6c5ad8b5506fe1c8ca1f4229845608a438c872f275e1b3c0869145166224d65a78b3b15b62d545358b410e52186c1858e9892671ca430d8820845308ac1708b31126a0a4c114893912662d2249cd2250ea24512499c2e1052618cc114844b000e1a9449c86c10ea24ee43b1893292731d94a828bf5185a170461b493596621b3c8a28b4908962cec3528007169e107468a818f15b508ae170822b0ea21b3c9dc87350e5e37043b18b311692001c2258933925e2cec20e8b4e925f361c6bf85c11a2908ae170844b125e0a4c11582290eca1b94a828719126524be143892f0e321d74a4789f8925f112c49787050d821d943728933800e1a946168bf5186e30942e08b45126a2cda497c2871be21d74a478e770ee227a2495c2891c4e02d2493c6cd09ae1d9436240af8bca135c05793b70bb51d3659e874d16a1249600d8ed126d600ba35cc5e10c061c4438585d70d722402491c4c123cd247e00d8efa9233178c2b88603278a31fc8068b531f46185a489c01b0c06) (ReplayFast.packedGroup 6 0x45328accaf70971455e08192eca29f188c22490e0a29b322461e504981fa03fc824514182b60d741318fd9031544c69c78516a017475c15f4f978886402c9144b778e6e0f847cb499d933a50245bb4b79a1764be425f499fa82a2de42d6899ea25f10b465f5127a2e21504890c5710bc617de2fb80ff0bb9447e851835ca22b2b7438b50f58e3a15c438b50e18e3a2b746f750df887e12fc0208592a18f104c70743d787be03421eac3d507ae03422bcc5770af213849b185daa1470c440b080fd0669424e09d90f4a0f717bc83c858f0b1a10c464450798bde15cc56e8c89088a164a817c62f205d23562f8871111aa163a817c7110c5a32242c74fdb8632461c56b950890574f8c2c742cda18e1a1437b882b173241e410a82cd0ba6444a166c685137e0c941b98f8d142e044c83d8b8721960b347ed85f515e640bc5d2507b8d0a285c1b985ad13a60b345795079a18e1a144158e758ee22c8a728c63b191739cc871482b991620ac47ec2590e720f3c86582290fd20164304875500b920ae64588fd20f6096439c86831ca21dc43a08e730f06298459390ed062208dc4158acf0f6e0d7448b8e75161603f413d8115198520ae188835906ba07d44154e51991637463b88986991723f4863873b042a096439c90dd0d0643846e8871f062208f4750907891fb41ec863868311fa424c6458ae9042a26bc1b981131bea201c457909315d21e0c8bf8fb9173a1b648468a369917431c34581ef1ca223f483d81b7191616b41b9811321461c7486f8ccaa22303fc0d950dfa592096439c83cf244e2e4c4a250a386e616b419281411995322e39f8e51218e23f4849907b04b21d044bd8325036e1ce437b89d31346437c4da818f1a224b74645835c93a70c2c2b5932513a6054a728c21511fb4474863868b0e761464863868b20f6428c47e8325036e096439c8683222217a486f87711ca22c6c2b78e730f063b1487685f51f8a2b3a888c68b2146096439c86830ee2261c5859117222a2b3a851d0e10cb141ee12c87392222447c851820f191a275c964907aa23f083c50650a3a23e444485185ad041e2542851d11f2222424c341820f12a2279c1b9878322fe3ee450d8dab2146272288fc215222144763b88b14a223444488151159ce61e0c87651118c7639cc59750e19ce64382886d0cb0a9245fa884c77114c13c0e781898706e62982781c3751e05440e3b889f0a1df29dc1b88b0aa18f431c5098b9521de26ec3b88b1f0ba6432c1668a870bea180c5778373022640bc5d150ff8c123ce27e2cfc51be943d6094802ea1df085486b50ed86320f648e183610c124b740b083a100524422871c2012005438639c868304b24b2403c90dd28e638546e3499d8b5a16944ce46698e7219a286fc5e10e3a40247fc893101fe3f64315840e8cd30b6c16e8668a1bb0c7498050d78ee22c7a863c7711f1a2c7a84fc319075248e41ec92dd06c1425637886ef01a1424e1e391d89fa71cdc1ec8fd30fed3f7e2bb8fdea0f70c4400688f701fa0d7283cd2f108164bea6bcc56b023235e42c15073874e4cca834c7570b19419618983a3047a382c62080ff027d418656e80c687930f246c3498d901a263282fd14d1e5d41762b692bb1be91ba62f5810c8dcf1b9c37480d08e0f1c1c7ca4c99993249f282dc30f20b309ec7aa5049aa120d82823d18d06c1410e9cc801a94030f341d18737219645fc9fe8a00a07b021c1b6903b829a3242818c27b225129260c7856f14913e1618485fe9f071c7499c4f55898a15bc0c791b70b952b66188823d045e2b7400d92b127ad29265249086870f04e41e18c3c83df372c56c821515b23e0c0f78b5b131e27e437b8b410b5a3e145358373022640c455290c9070e202c46d8747000e11bc2fa86031eaa40ce2b78b48a063263c4fc81131682432c16685f50c062b6c5a4902f9bea15bc7e2c18f24fd3e164c78b5b03de2d042f48f8313f22b641d582291fe22a947c2836d029a0e1c49e87350406001c0b28cf8870f2d041dc83cd15b6210c4078819070e06340c78fc516913e166e08f84a05b4f3c3b4502784223b4a80ec6cd12dd400e10980d09fef2b742c74ec59d8a1d9a7fac5711ff23fa67c393829fb717a47fc860327be24c27e9c8f323f13f3e39a8ea10e2d3f3602e83569f8b15c49c14fc1821e09ac01742f785ee0bfc0684f738eda07ac7b94fb583d205927d7c0c3019a08627d6cefb0ed10be60cd82f89f574ca40684fa787e23aea7d1c91f0d91014e396836500a53e6e30486f30ed93e6696b81b51f2f18243b54f91a5de075a7c6c3af04513e2e63781711a0d3e2606080c3165d3e16352863b06fd3e0e1078ad89f0315c49304f558e5a014a3b7cdab1caa1dba753c6e51b5539b600386a51ad919f633e923f28ae177a165c7110595198e38887151cd907be0f78ad91d4e198a4a3c95d128d198e3318b3a859b20b439b91db21960b34795c609035d367e1818d9e8cc72b6433182150e95198e3318ad903de3d5410a81ef15b2198c1078f2b105a0f341d1814113f225745f58da50d9a295c7c08cdb000e11bc9948f7f842e3dfa7c0c6a51b8211bc7bdc7690c120aac0d7832124913d562f583a3068644b492387090c0e18248f18f39842e0342331c1ef15b22d3c22583cd074624f439a8dc1000e198c6c24f2b83de))) (q (ReplayFast.packedGroup 6 0x3b746468b4115b641645a449e786fe255602c8aa4923344847fc467d83de0dfe39f837f04760dfc34590d700b22afc4aa8237150e19f41078a128cfb1e745ca437f8e7e19f41bf865900b21a0c4f38cab1232082457487710e822c9c57f8987162a18ec7c0814d09c62c6c2628cf302ca058c0838a90991b17a478b43938c060e4a574c77115412466341865913ce32ac1bf85e90ee2245c5938aff13e218ec48c917b010e138c58d90bb098a32e24f3c37f0d16435a33ec73f06fe1964345871d00b21cec34190d70c4608fc3e48771122e2c9c56787350c7609ec33e8e191a79255610a89ba86ff083c32c871d1dba196438e85e912aa0ebc1bf4955991a08fc32c8d59191a0854311871d00b21a0c39e87411a8a25545478a2114da29444b389d7061e09ec39a863b0cfa29f4123814d1eaa0d24541880f0c062064455838492ab351438e830912aa286c4e489fd12a2279c13d87350c7619f45068247029a0d24407881910fa22ac1c285f50c06422c50849558e3a2ba44aa81130e6a18ec33e8a37048e05346fc4ae99c260c2438e80871e56044c0df818d0c021cd431d867d048e37e40a68ae9031e2e42795c5e9138625ec13d87350c7626bc7aa89b51e2f180c54c90f507270e4c3b54e1386121c744ca90990e6a18ec400867d16c2203478b4d45958e2894526897315522a544f0830b04f6044c1948ab7100e20047aa88af102e384c55d4c8d9a8a32326acc20f0cb2356438e8edd87461cd41e68a57105a3dec9234d598d0619646558d45041e32326a2c6590bd21c741d5837f8e6a18ec1bf4cab8c464652646c68b00b22ec455f8a3b15de32341668a8704f608544dd9099100e20044578817280a0e140c7860317453266526837312e531962fa838498bb44e46a28c5d091e319262ad25f18aa122c6ac4c459ab6122c62b46018bd215c48b885dd0c02326232ccedd04763b7411f865912d6083c32c8a3314ee0164557836717163b745029201100e1fc439a8c4516ba021c152827704f62b9452b87bb105a491c1908f2a988b1cd45198a77155e48044008817100e1fc41848b8b0c461c6c34186d121da17ac86a916715ca31147ec827b0716518c6614c4d8e36117e3688da4833b3e640ce860308bd196632c823f1db919666268659189a3b7402c8683238e32ac626910899573b7431186830ee232ac8278209130d471e884873b0f9216bc3118771154227c41848119210632ae2098417273e2bfa626c73f041e313402c8cab14d5453e3018217133532ae55289f906ce04649bd880910d251bc5a0437f86fe1d72626c20f0e6a3b7438d80590e82453c4eb8a210482313453680a5082e021c35f8cab272e11328cec96d1a7705040014c4d846218ec5108a8f0e6a188c38d86830da24e7c8768da50746294414c827b08da46bc1318c4d091634ea8a7cedd0e82453c266904f22db08544a8514f8c761cd4311868308260dfc3254fe7944a27847f38aa8a20345545414fe7810e04640014edd83de1a2c86b81ef0d162e0c5ca868b0e6a1afc577868b00b22afc39a863b1dba3f9c54383ab204f35d449e4fe7a6f226ec54f8a13075e409a54fd32502322a7c4044edd957e0b341b683ab204e26ea709c60307090c76060825724dd0b367f38a8680b31a0c166871b0e6e016418e86250d962d3497b844918e61c5c1188adc863b0b3402c9191063937de07e94c2863b37dc8ec8df7063a1cdc341902d0ed2030412a82dd24dd37de02c82cd0462090456e86830c46453c7094c6995e61a2456d431d859a0164341824104622b7418e862722d90c76120823115ba1cdc38d916718e60c72377cadd18790c76644815b0e2e0d6c087864307c20f647b891010361016639b82cd0e361a0c02c8625169a08ec118823f0dde0c7438b8c690212479c1ad4c698c4a1c6c39b8edd0ddd208e0ad90dd04c6062a377c6cb0c4a1c6c6344059859a08fc02c41918d1228ba02cc6ef059a37dc5bb805923ba06421b0c603120217847678fb30bad06465bb8df70dde1cdc3b58769205a180c1718255032248746fb8b77059a1bbc02c91c683234b740c8836080b31cdc38d910d079e45fc8ce882300b1479e1e791dd87b2471e781877116162c544c38a61222e2b3a02cc05900b9467639b919d06ad37de37782cd0d062ddc8ee8079042a471c1ef83d915ee3f84905842f1bee3cec7b951dd8dde476437787370d0640b48e38255030e0d5a8ecc3cf239f1cec3b8927b0a31471e39b902d0ed209548e0c2dd04e945063b88acea1db10cc9cf4edd863a4502377c2cd047e0b34341873704b2188c38d91c10dde4c1c9fa46ef859a188c39b871b2382096492086f121da23f43778683221e08ec39d85df08da46bc3a5831d004246cc325939f126a1d5c3ac8f9924ee1f3c2fa8edca3830b3492086f10dde2ddc80151bda68a3bd48ddc6eb09bd46de7ec813e9dbb1dc476e51b1a1c6181c76251af8c46443c1ff923ea3531cdc1b0919d84aa40b28a7c435229d4656221939ea32310f48c4518f94d61a24545517ba2f616328c6cadd0b194626806917b8ae645e62ba9166a2db10d4709504f86e6045c2d8904e9c3b17b470e42a78eb20a9a8b5c4b9271e4a5ca458517018602728b4ca6d151e13145414c69a2ce389c74c8403063231a28b3c24122cb08c4017515f95ba) (q (ReplayFast.packedGroup 6 0x1802032c0c90dee1a0c0528191144a17a486f91911cd640cc8538437085a0d9c18483330e7e238c2fa927d1f0222848648801101238bc3bf86071dbe211c3428065030226fa199c1910d06482c79d88e282a7180c5a940c9832202943418a250bd2437c8c88e6b086e10b406488e31d8e49f47c086f70c76054c19948a18222044c61e89bb138626544da85690c3a0aee2628f6a82a7085c6ba8faa819302940c891910d0628942f490df1cd610dc37b821520b20cca052c0a502a6016450289e112a24de450640a582a602944d18059155e1cfc85d40a582a60294512896d114224441b3830926f62024434946f0e7e420c2098a1b189a0aec0644a1b80b22e643428b60922328940c8868320661c6c21c86d1273e08ec06482410e261c2c3eb916a9143054c4b680a511420d9c184873f2106244411d896d06ce28dc9bd49118e7637f420e8e749143054c4b6814100b225cc64c879d8b62332a0a9c191144a1a0c7f081530f3a1a343b889108f3b1dc410a8b0a8d1b0c241b384131a89054e02c8771042a2a82052c73f032211dc326879d0c6e1a344508793215a016411d8241014a1c6c51286830ee21d040a98141143628144f0896d233a0c248418d3919b1286e0a0823b215a09040528a1b13462d74519824f1dd1286e0a090ad0476090405290a11fcd054e7f087cb0826054c488c21513e1054e0a98b5d209e28ca0a9ccb902a60c2454a8edd15411e7602c879d140a278450d8a130c3a2834487c5a50ad64b0a3cec73f158e24442098f2b082601645b087710e82243c1848cb90f3a2dea795c5eb144a0644341920b08ae085439f86f7144a1dc430b8b15161617d47154911944a064402c86831fc22d8479588fb91f624445bd4f2b8d0606445128fe100b21dc43a0890f0f3a2dec5ce8b1520fa453c52f479d93a61e744d149d3a6f215ac83e89c2921f1bdc5578ab71542274c4878a95105a2aea653c96b26f2261a5b0ce75157d2b1e5b08413194e1cfc02c8ac70e820c247958cb921771e745bd4ca7842a329a82cc73512692d8602c8a2503221a0c3a0873f1fc22b1c1848e751e56093c3ce8b7b173a44d45b04ac7957e2b1c5578aa9023244d2795c9a3209a32e273acb8313764de45ca4d59879a11ba512ca2503222fd46ac9191288d35660c88a25232235640c88a2517ea39d42f4855f0e3a1cec8198f2b1bfa1b5c18490d5214e41645d88685176d429e50b8685142541668538685172a28ec5d1905915dd429e51f8b99174a2eb45248af2944b06442af8d5922ea1d0439f90a7144a2884536904f13ad429e6ac917516ba28cc8278a04944b356439f87410ee228948508a0d13e24de48b650a1a6f6046451bc8090faa21a4a378a3728e22d82512cd5922ea016451289e11552413e0438caca067016455f8685158540c608c946e9f2f29f42d689669f0315c4a2f8ff91ef703fc4984d59832215746ac85651afe4e1a7aac53b261135660c886831ab23cac36994689e5706445fa8e750abe016433e833297eb17a434187351d8a182457b86f126520b945fa867b0e224eac8064f178e1a3b12199c0590ee22bfc58f8a61164e2a8458d8b150d0a1874184856f098a3dac9518333164539d630187e49ab306442af823b194f1cfc6ac80590e76329c3b88aff161629844f88aa1083a0c2465c4ab38e4a1c9c5594df39e6637ca709c309152937e602c8aae9ab30164655c73b0f9132361628eb098d310dc28f4bf58cf619e49d592c696f310fc0268592953b2b74413813d005e10b400d48278b1e209c64441a5874e00ac00e8d8717ea0a0c0d280d094bb458413a49a98d0a26a233ec7230cf9292e525836706d62972525ca9d06e2292a5aac13907663d4419a843f085a32ca030c23d045e018255ac30f214d01861d9806119660cd24fcc0df0dc1279e2b590a092ab008404e46fb8df618fa1e4c3a307911f2e8ba8b7886ff10743e5419186fe064439d823f000d1a2618790308cfb1c943938ab4832319f4344873b03de0644369871d0bd237c428c41918d121cec646867d13ce0dfc34489f9231e25541b3873b16aa06445ab8b310c42021c28c8b41042a263c84c81bf10020634901860120652d56344837f16a9279e34481ef13ce19f2344c37f231e1a241bf8caa8d130dfc344868b175a19f438e8c690da617a46f88e7498d31a241bf8a1700b22b0c51f867d1ab22db404391cf18d2295c10a818d037e26fa634c68906fe19f450b805915862edc6ac8b6d1732473c51f8087061231a410a827b137e3d540df8ba5031a18026acc6890d162eb44f3c6830da23e5a33ec67d13ce08ec0f74d458e7e32e608c90828cfb0dfc8c789e70cfa0dfc59d8cab12aa0d9c39d81ef13f24dec28c880116ae0e8c4168a57189a38bc52f8b49031a368c59849e78e7e0dfc8c7867d06fe279c655c20f239d279e02c868915860c241b38b870d162eb450b8119239e420c1d18417189a2db233ec37f231e19f44f3873b191b083c28c49e78cfa2cec1bf8c6912aa0d9c4fc8a9f168119f633e837f231d19f6344837f0cfa1dc41078b228cfb1a241bf867d06ce285c6348b87153e2e6233ec68900b22b0a1bfc37f047619f232cc0e3057d0dfe1bf873b0a32083c1bf81ef047e279c341865906fe07bc65586230e3a29ac5ab8a2f166227e418487350c76) (ReplayFast.packedGroup 6 0x43239ec5e9087a3fcc80681230ae6459a086cb1f14b6243c39e8c950eca01943a18b0b162a0e242b5896f251e42940f78aff082601e42f5810d0abe12dc30b8213271e3cec4aa851694b72c7c487872700ca2c2c95f894a93db4e3c25b48d5961e2352487c73d078a1d9239ec73b0f92340c64a890f14b627b45838d0502322024434873c921f340c530861d1616243c58a4d0594b627b49bd8b069a071cec3e485e90e4e01946818c3d0b2615a42098d05163e187472d4d0586122982681c1111a0a2c7c30e90cf0826340a682c89b1016425c5304d03822217a42c6856914c20c2478790969a03110c7b84c9584121d924b7c5a92435252e3a3835f8b4a2c520ccc0eb2012204421b81990abe25bc2b988e306be377428b4949929216944a549cf961627ec57f4127826e049c6eb4067992a33b4033496d92da093c4d1495da65611fc62d47658ee21d924a3c95d128e273a677c52d166d1d965508b150eca261a66cc5f511c532e62fa91ca8333157c8068fa9081a238a083c16302ca041c0cc4669810e09dc15242d985b219a236dc5f30db5329e06f8ec8811303540444b2788ee2c9a1c9c70f072532162c5915698eb0d9484c492b874e24aa632c5e5190929a60158a68976f189c8764b618ae631d23d0c05b0f412d7611093d282bf035c0af45338a663812007c045001d2a060658a80910f077c443444182f21102593c49d287527062f2916e933f267c4e04a8d81c64f9a525ca4b15192b8e34e93068f5705e43d549798ee219fc58f44799aae357c23c8d688c7b4e040b183171fdd16ce2d9863c92ef25dc2d285b112f125de4bb85ad15c52c463868662960b16cc2d489ac871308dc1c44b03a24213840668147224d0e4e38a839327052b6673f8ac7809e114a553c735154d0e2611f838893071c5c73f858b26412246463900c8c7b16a44c143898f860e2403283c50ee22c7c5938b0b162a16942b590d1214a4a3c0f7841315fe1a747914389958e0e24188873904b20f3c1ac4389958e0c4439c825906b20d740fa871f00ca0e2485193f5076618643b88b1f130e2c2c58a89f10c7a46947864389958e0c4439c825906b20d740fa83b926e24fdc38890a325ba05843ad83a501fa1dc448b8b1f164e2b3c4f88ad904f6224440b83892706063c58d437586ea0dac1b68986958f1f0c563446986da11a2563c0650ee22c7c5508b27130e2c541b685ad1db12a9e7509114946f05ac683437595420dd44b94a338e7630f43a543158e2a31d418a4a2580c210c47a84a1b8ae2180c6cc9382862b0c54849826b1965274e6a18d6d1e0a34da4cacebf1a95242e1ed80d091ab2c1458148c7887e10b484986ee8f3b2bcc3428aee8ecb3ed43ee473d962251bc583419191aa17a43418bf50e6a06449938aa68c031cd4a064455861e500a0c8c5ed17ea1bc455340c99a0200a447b4065832203241048064819306441e28771032208fc10a8a0d041203220c8c1910e7a11540c8877100b2279c10789870fba2c5222ac4551bf206443008a7716f61dc41078ca68c0311543b28b830d0a2e1c0c883b30ede25aa22ac76500b223ec22a860112e626ec4d789d312cd18060c886010e7b01643b8820f1541180622a81910ee2083c39e8a6088ab06441d9871f11f617b437b87650ee218043ce88c7041e2c7c5068b27162a187436d856b029a2b3c08686a908aa245c437881b115a09ec632859e8f3b1dc43ce8986918f1dc430083b30dee242c4ca8b1f15fe2c9c58a861d083a1cd431d856b118e0c1c1878acf23c62cba4cac3b30edd242e3b8820f1419230636b8ff08ecb08fc0c887710eca083c58547658ee201641078a611542261c39ed37916291b8615b901a8323064411f8064832301943b88601032227c41d5890a8c03016455087c32065064639e873f0ee21804032819108ee01642f48995130e2c7c5938a0d17ea18ec82c86850c3a279c58a8ec70c2e2c6c0a6852d043217d45a8856f118234140698cef1c5a06343708acf22ee1d94684499587561dbc4ca4a0d963e1a1459147dd86da1f724f3c163270215d461e4995914225461b68059122205342d68fb519e924465ca868517312286a2589ba8c03019430083ab121622845c1876f281d242e3b790a69143180403283ab11421dbc81948a18c0201941d5879d022a1cf4450891117622eb4013862115de0c3c4858b94922304540328685176e18740138af3061e2e64485c9e72111228603287c387561dba3dfc02b09c11e764dd8685137e1dbe39a863b204d180602c87410ee21cfc4c389f116162a8458a8469822a42240a6833390d61f0c0bf4181955e16c44b940c980ca08fc0c8806500b2085439e87710e821cfc4f88b1f162a2a845938b0b0e6a41642b5861d163608dc48b80c9159e09ec7168d3d0bea1dba064c0790e3e1a0c1898c41014a04841178e9908d212ea052c90b188101960648065014a0644a239191028201645268a7712ce25b41b6879c819301940c040a580ca28940c880590d06293406485e921be39ac21b818112ce029453e9169240a16b40a68d03273a185a0c0c2152211032603289d700b229345128a770192259c4b6836d0b62060453e87bf10c63c320c0ca7d029a05fa064c6f703221a0c9058fe108ae104c53e85a51c561dc42fa8a610426266a052cff91ef6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190480a841d16d910465ae860707031bac3b6416d9da646dc3038f571c4104fe8268b70818b009c0bb83ab042e1dbc3518325005a00ac01089a1027e08fc11b83350e2a0c1c3878713072624f46848ed3018a0f441e98e1b1eaa1d7c30384670ece1b6475e8411082610ac4c7827102da01944e9416d87ca05b43bd899f0e5623ec1c087d90c42287490c85a71cb62e5a4c7c4131a1212f40188683131e23ec1c0c9b7134a26f41c089c4931f263c5b889b7134a26f41c0c381132d2e7e6bf83f505f635fc06886f303da1db25b8c9af137e268c42689ba818b18c40168ed316e21bac26c80c496e31afc49e8ed31c361bac26c893693a7290c4e989c694831c4c4ca8cb281370c4c1cc839b051e026a50eca0717022b9c5af8e9316f91f665208a1d17662e7c5c687d916e12d7610b83f505f6080c0684a37971e271c50f8bab26262bd24e9cb73171e287c5da87d91741207e5c78acb143e2eac40f8af482eb3464689817519c526e60688af708d612f24d0c177118f17a446383c30b1905b64e98d6d02da336a25ac4b504e212da4cac4d51eb124de31886c8918339bc28b48b9883a2e3a2acc42b0ab212e23e1c23503dd194629d8566863b336c51b8c6e846b0c7411a849f0926126462f4451a52a3d7c6e48d9884fb352c68c8d431aee336c13e8cba823f03dc08f92d086a3335c6698cd0863b08d418e8495091a31b218ecc630936360a168c02b08a105de1078176846b318411a848f092231ba11acc6b092e364a0becd85252a3924637417782fa24dca288177075605f4168822f06a209d402882350ca20ffc18e93ef18b919d66b98d6c863b00ac1d5871f06220c7474c4351804e08fc0be823502ee0b4417d8303075608bc028865107fe10c401581ef20aa22e49d28e7a85a305dc1d5822f0f860b442e98c5c863b0d441fa42d182ee1f0c13a822f047a08d411b817d126e0eac18e83c30ca20b446ef93ee85a318ac38f841105a219d464a831327721b223e1c22f047a05dc11a8b4d02fa0eac18187c31bbe194426c84d50ace2ce23e1c22f047a08dc11a817d07560f0c328863108221f0c460802725c11f0e318841120d21c7c7ca86c713720c4c970417782fa08d43e18dcb02ee0eac028871f046e08bc32883c30802265462083350b1e1c3c790499587561f0c028817d1b9608fc117865100561a9438f8331154d23066ef8ebe902b377c82b87f28f4b353c625423582fa0eac3e18051046a08dc0be85e90f4a23023e1c17d0786403211ac235086a19466598d448c7b17bc28e450d8bd237c20bec9a1042a143411f823d045e08dc328863d03dd05c60b88d2902e633920b8c17d02e2339a328c44b08a210043669163005618c436382e30ca118f628682150c7a1f0c11e8237132a20540bd49959bbe11c4239905711be00ac06786c10d9204fc5ae8226902b08fc3e182152796372c3a586a525291946149813f188118f610a863d07ca0c9411f8e8b04c209bc328874b1ac2001c73689951a0e34dc70b833d10293586137826118ce1432328c26f0e9d193e32786510ca63582327cd230c9e34ba73dc5670a7a39ec7d14ebfa0ae1b220ffc1ff01a1353e69184851a4d26e64dc90569a63377c33087f29a0b0b8c1494cfb923e1b0a59ccb3903dd31866c28d81093a318267ac04f08a132563399056937348f4337840a867326e419c8d4f19e90ce619e833919f526e680b8d309367415c20849a1842a51424cac63d1f1635b24c9d31f0315263e4d089b913664a4c4c9450d842a514464a873b042a1d2c03283e5064a34141c4863d1ada3e2c4c792a900a208fc11782370896114483281ef18ca00ac14c88b9027e06cc6a189d30a1a336c68c8261132a32ea4c7c73b0e96263c6c28c6f252a12449e58d929ceb00ac010813e9c9312447948d929a0b325411f8d0493a7274c6b64e058e3e0c4c7684d058e760e2435249d39a0e34dc19e89d2992b08fc10a94511b9608544e38d050c7a1d2c70283ab1f161dbc003463d875618f41888c949c2f31bc7a68cba9c0b372c1d5823f0ede1a926fcc3110e72447a6e7d0c32121317613a875f07e92ce662e8b389b333d7c89f4d73a256316a62acc551ae51e962f783c30f4a163c218812911ed35ce62d8d69090a357a6a2d0930669341610a8d051b961d2a684d37f273a1daa682cdcb07561dbc11f8e6c88ff11fc6aa4d038daa456a64ac335009a373a379c2dd0de52c4e6b08d2f0ca635ca23fcc5708fe356a587c61b052d08ce39b893481cf110c2f786d125ca46e4024801b0466027406180e709ce385a4a5c0790abe252a0d6cb770e6e1784583860312020b5c2a184e1153200ac0d64b0787b239f254dc737120129c6509818f1745299e3918725162504360868ae894b70b9c3b4494b9fc212dc36a869d271e1452487c621266923361b88a9a821b04348d5484f8e360f2a3b2d0c5113504363b8810c8e7b1cf42d785a914e11cf653385a514c913de5bd85a9167510e636890ad087223342af820b271e1f5c25b43bd81ba01aa0a8c3bd02a20d1a086c10d047e325439380650e7613dc3e48a61161627c44a58e4926f513de2f48765021a325439380650e761cf44878955162a245c28c89130f9229844f88aff163616a404384c50e8e2344723884f212e4a8427b4955a45208c483c490f8476) (ReplayFast.packedGroup 6 0x4ec38f802f1cfe15da1bac375102604cc721875b1329247631d846c89ef13dc2d285af1681244e0c1835c91e72bdc25a48238242208a462c73707be508226ec4dd00c1204e013835f067d198e48f83890e2e00b46ea4389923e00bc87486c10d8e1bb4149433f86ea0c4438f833f0cc61ce41c4862b07861c5a331c33f06ea0c4433183a51c760d822fbc3c300364f5c710898e8bc7178c2b890f5102647342fb4813a1ea3dc47108e9889af4dc42b884d713823fe2331c3750e6e0cfc9b8805906221cec013871f045e08f4331877122822c545bb841115fa2c6c59189f108b206c4352834b0d0f063c68b4663847a0dd419f93710d710dde39b891f0e2e4fdc1288adc867f0dd4188837705720ecc19f873904b247f41ac81f521450cfe1ba831106ee0ecc15c833f06c31cdc91c83d915ad0cfe1b0837506ee40840888059004e198c19f877121ae46ac4b58b1b2122469471c46638ee2435c4b58b1b25262bfa1b0c3750e6e0c441bb822f204204d409282b90cc61edc12a83608cc71c7c47944218e3e135c117893d0e221c2c9c28fe51f1e231497a437786ee0dd4188871f0e6e108412c91fd07120d640fa862b00b910861ba837708420e943fb923903562c02210c377004e10843b8914112d62c6c4c3931313e11086013837706ea01643b890d7123a02bc4b5898713e22c8c57f8115161d0dde1ba823d06ee310409083a506221c7c7e9437786ea08f4188871f0e6e0ddc12c83890dca319c315869d0d021c1c2058759019102ae055851486ef244c1ba8b770362198c0b48059066e009c192877121ae450458d8b0b13e22c8c1bb818f0c36204c3c584210d0e4552210c1690836108457e806f00f2312235cc6b91239198e1ba83110e3e249c39c83890c561c5c12c87390f061b9434e863b0cc5249e1ba802712262ddc0d8877122822c6c8d189f092270dd4489891d9cfa2ddc3018a9b0bc20f7c7d982d692270dd411e86b8918b4ebc49346b98e6e0c4438f86b90bbb08bc7684375804e244c2ee922306be009c48983130bba326c1ba8027021a1c7c48983130bba01845b3922318da317a2eec913045e310401388c5123a38ec2ee81ef0ee216ca48ec8c5004e0d7a462c913062608bc013823d18821cec38f88c51c7604a42ee8aa706ea39b2462c913045e009c086823d18c2310463683130e3e247473a88c506ea317a48ec027122631b408683130e3e02945b3877121ae2c545858b231a662bfa489c027021a1c7c48983b30bda2e7c3ae820919a226dc48e89ce936f0ecc09c8b551ea20cd49d189b6939f0dd44e74cd18bda180c0d08061005a008449249ed93da1452569c0270c0617840578935278a051c2968faf0e1a3b6c9c14913804e244c56983c506e92b4e01390d7004e04342e1891315a61cec33e877115d245046db89f116462c5446a8b0b0c36213420e8e2d08362bfc2fa90f103dd2b4e013810d015e051c1ba4913804e04342e18ad312260f1464a4913804e04342e18ad306bf1dc41af8b0a828f24d448982010e1a4e0c8128147217d2d763868fe88b871cd4372862b21a64a142e186090cf21a041f1869d1bbe0b848574ad3804e2d744e7810d015e1dc456990d6939f04344e790d69977063c2e545c38dca1cd40ac85c30ed132ce9d78768992b1dc44c385ad162931be78b900c96bb3fd486b810d16ba1cd4372862b02b24a1430483e30b860b843409039215d31b6013810d0e3e31ae1d28b9e96bb1dc4569cacf0cfa2a8458d8b23141a2c54187856f0c3644ca002c6cd0e6a1b940028b5d28a61dda4e7c6f70ee2273c3418a0d0f82180c0ac40af8c061ae456980af0fa5318e39a8b5c98c3180c2f087611249317e3b88c5f163d231639a862b1189317e37b8a0d139d2e7e3668da496cf18c439a86e50816465c13286768b1338e42c4841d16cd2b967048b7107810e7e1cf8ae507812dc6065829515c92dae027804708d12d763159037016619e2572c39903e20e7a524c0cf04bd18e657a8a1f1596271c5c7863917550eae1d589c6948317cc77c4a1d8b1e1c3496749b7876604fc0258f909343092c30b49958786163a4c7c71f1d31255e022807a8bbb04ec2084305a5c60c122bbc13b23190c5e2008faf09cd06d62058de3252d04fe18b8f91027e49dc05080bf036913760d185e70aee13742ee48d98e3e3be219fc0610c620cfc4ca447d82f609c423e922111b2360c2408d7c88fb3b8c23e8d81090635ea46cc48d08f636323ecc7d911b22e124a9d411171d24f63668f591a0a1b0246cc41708362daa3ecc41908362d7a3b0c5e12391174e90a8b0c88d3157c3668dcc88232b7444843ab959605b60a68ba0818b032c06286a514b904fe1898cb3067e2902062c0cb017e0c12013c5d3041e08540bb83ab0ede085c2088b9f0aba181c90483ab0ede085c0bb8411047e08dc013871f047a031447b822f134232cc19a816d0e42040c07f938302221a8c234813f138a254c4d889b712fa26f44cb8a4912ad11a6234856191f61cca208c71f0756085c3b78027047e08f406288f7045e2684659833502da1c2c11b817708220f441e987610ec6386c57b91930d8511a651b8561214e40cca088469122115863ec8b8716f62abc5c18ae516fe186c80a830f0ac11f6652f858310ce21a444b88d905be1dec1b68abe8ef7)) (q (ReplayFast.packedGroup 6 0x2e3c4e38bb524320cca099caa302662c920cec0bd1b5a026a0b3c33f017a0cbc01382eb076608fc19a819d046a059c104834b1596271c1b48b2a869748644e3833395ea2ee41dd8acb1742210c1878744865f026c05e85f307662362175c09b144a02f211ac9331619059e5908af1175e2e14560816717664864395830f228d02f604d871f017a0ec46d3413f95a22a5c1b4897c817b02f409f8311118a1cdc04d81bd8bd646c209fc0bd01360cfc11f813f0bca3194117823d0c061a6c057839311ee3b3c71085d727ae13043908af517722e845c78a43176a2b2c5dd856b0c361a220a3ca1f15ea0eec56586df175504fe19f8147047e009c04d85eb027e157c1c48616827f07bc5c78bb5083604fa0a3c3c5017904fe50f8ba115ea0eec5c78acb17562d6c708818f0bf502f605e87370622026c19f871f045e08fc11e813f018a108463286351da104fe11f822f017a1cdc188809b0e3e04fc26b85e2827f0cfc11f80bd06221cdc04d871f027e07c40f780070d4a0d2c50f8af51756258c34340c58e6628da05ec027067e026c05e809b027e3fd4062413f827e03aa062c22f013608fc01380c51026051a0d5cd5f1aae257423c414787860c540a340c5817e4144062414796c205940d88fc0827f10dc0cc8e6f08d102f62f580bd0c7104ce52d872b0c3628c205ec9350c061c346ff81e70bb1026e6e58237047e026c1d9871f1206026c05e831319360ecc1b08c41067e08fc0889223004e13745958733138e0ccc1b48aca825f264442340bd846e1c7c04d83b3079602f4090c23f0dad02f604d85ed07661c7c05e833f19a20f2c36786cb024204d4092812f02560c4439b88c50f6e2ddc56c825104c609940da874f22b22242097c09b0e3e0ecc1e586cb017a026c104833f025e1a8c55a412f9b962242090c3b3066a08f409f40bd870e026e04d80bd062608dc11f822f074a1c7c0908e0b16e206ac36b82ea824302f404d823d045e318204dcdcb024204bc3ab80bd045e0c4c11b8c41074a2b941cf823f067e274c0528631013613641098b5882431c7c05e822f062608dc62083a515ca04bc090839f051e08fc19f875d0d6e1ad44e980a521c6119c2ae86070a9504be090822f118d048609080bd188208fc19f8235112104862f4833f017a08fc090844b188207bc0de889082431c7c05e8313047a08bc56e823718820e945728129123e1c5c71d8027124d03263ec874c817b372c11b80bd065e04cc097871f02420c4439b88c516ee051c11f807923622bdc56c84b70eb6102c06441478e6e0c44099812f0e3e3dbc11f845a82430484197833f028e2702090c2371b960cbc05e812f02421ae40908147065d048619780bd02660484097871f08220c4439b88c50cc61d5c8d8445b837a07ba208c32f017a04cc090823f067e44449f68027176a08bc208845b0aef22e45b9445b9756287c5b98a4315ea021c0c78c9688232b1c713841106ee24da208d0531c361bb43b683898bea207a1bbc6ed0dd6438a11ac1ef089606f63528189139e08d205ec32f017a1cdc18888c51c861d6c8d840bd865e051c05e416795822ecc57888e5147902f605e8237067e17da05ec71f046e02f439b8e43065e1d64117823d0622208c1c440bd95a60cbc1bb8dcb047e08dc19f80bd00f242fc10982011326059c3ac875b005200ac775845b08221c2c0de8ec50d8a181c37690e28823260436086ed11e502f60f787d908961a9400391eb19aa32dc05e81b91a2a08040d840bd9432283c50380bd14290dde1e2832e86631b1c36086ed20a50cbe1978331004e15e2197cdcb047e08dc2088237066208fc6e585e9067e1c7c36b8577201e0cbc2fb873706ee12ea2fbcdcb138115de2f4823f066215dc1888737045e08f42fb4577867e0cc44e0437784a215da198c37707260cc256bd1bd08023bd2198c37706222bf456b833106ed2b5e64383779b960cfc11b8377047e274a448c6a511210dde7fa8377047e372c11b8411867e274a1bbc4110e3e04a409d83771b961044013833f0e0304443804a9ba3761b1a208c237067e08fc2088a9b1c82274a54dc411046e08bc11f823d066a1d6439b871f0f7e0e22208c4110e9e2b5c7b181f11a122a6a208c41115fb372c56bc027067e18e2208c23d047e08bc2084a9b866a1d6411e822f046e1c7c1e1810f071110462088dcb0d49162651a8b5f010e281a199c9c707562ed45c783330b1126de30181c3136e3932499cab117022df45c48b8515ce2a6c96a830f12652ad65b98acb17722e8457a8bb5171e1ccc395861b0ad62ad254dcab1171a28d44728ae694b72c5c8448b0c833b180c0d087150e1e06724e7d3cb08a11d7e12f875f14b5224600381ef08961d2c3ec8d848f7f2b742f48891208515e630185e11f5e15e454c85d70f7e4d8a493c92706f23eda4e0cbbb16e62b2c5d08a43143e2eac82d8af4936f1c349c149959b5639543b4419d833a4e0a476c2931c3623b20dece1b037a1da2380ca1f15ea1c04595463987761ccc31c498f8d6a32ca380cacb0e022eaa40fc3bb103d07c60d881f129c10cfe11b833e89b3136437586c0930f1dc4506433f847e0cfa49ece7f1ab9249e3e780cd1bfd0e0626f93b50701204e09d9061212512ee39b87b71c424fd21bac4bb08a207ba19fc375067e009c64a45778252) (q (ReplayFast.packedGroup 6 0x4e0464846e1898209dc36346df8e6e17a47628b230d4a408c94546dd8e6e46c406083d6852f25ac591841d0c3621344f5829687af2ddc39b81670ece1f3430383d68d8b10742c346c18e6e1b943c182590d3a07d235cc1130b5a1c947294121920e04821b5c36b06ce23321b5ca5906d6291a35bc3db0ed91a6e02c8abe87672ddc8868217045203443aa83b28d330ecc0684689a02a26fa1d9c3cf0e6e432c344917f0dda09541d98fcc8d1309643f48b9329851a1e03284f50d061a2c0f787cb13ce1994342873b1bfa429c48888a1206640f451f466592724fbc633914f079a1b8a076c07901d90eae31d813f0755198e2f487350c7604fc87f8ec48c7f17ec33f46398d3a01e44dc4635875a1dba011ca8714ee275c536802312cd18c64dd85ad172918be3178973135e26d484b83090ade04449608e5a8c5f16b463a8ab68c5b08542fdc5fb274232622fdc36d193103b60768566883318dc20c40c78ae6031a2fbc5e91cd5178e38e8aa68bbb009c78945d3864241222e7c3cf2331167e50091da8af71cdc84f4063808e018a007c42d001d15e68a290af0ea2263a2acc28919063f1a2a5c18f14a114ee05a8ec109bd13d638e84f485f30a244958ed520e6150c17c44f58d9e143220cc41903dd1376a2b90e889b31cec3b88b150b52146226bc77112d6383c58a44bb875248da23cc3b508cf1b4c427445b84123c0a228c3a920d5104638d86cb25d10f1e4878b22857710441e385e923561dc48a08ec5162a2bfc5308b2316360c2c2fa856f0c420aea134c73706320f643e691a9205a056c1718268835b104422891ab22061dc48a081ad14c22bfc5918b1b061618840c7896b14be22d49444451874e06b43fb44218ad64cd2208c7250e46299c1b88a7a881721c41b8873c87cf046437f41278e22049c9ee43e1842a23ea1e3c9191ff2401c2008b02826f17c400e81371f210f167ec914287870f1c1fa43b38e161c4c1e783b1918a40b21d5c2031e710e7e107810c8727440453b438b823243348c58746830308540c0438982324aec9bd43698c761b9439a9145120243e21b0c14112da000a1a5c21512d904a60f8827b02510cfe10a833595122b245a04333970e2dec22c8b3a865f3efc1c5830f14990c5e82391068047008c2d886f513f50c562f085d886232d7c0438a3485734d143f98293019e43e20e4c62b0dba0ae40e4429991da0a62175cb3701790ae60ac85d1215d0a161f083d6847f0f7c3b5423d922e290a11bc1ef08a23db43e142358a7a14ec3b6422f91a20b7a0fac62b0e0d072631586e518ce19948cb41b59bc23de20cec3e724ed059e37686eb01a1054e02486e0828f41b414d413f87a24ca209dc38b1f6209dc2608ef48273053466f413582420432099c6951a6104a60c78d0c824b008479d40e79a02039a08ac5e925c9032e51c808716c503165ae8934814b1784756409b8d062d340324061819603341e98f9a804f018404d8735004e0c4c1d2871f046e029464d823d188200b43168b671c0a2b92030c09b0e6a009c189871f00c2031427a81350bba1c7c013809b0e6a0c4c03080c509ea1c5c0928139127a15ec11b871f004e0c4c04d873521d200b454883a50796478c11f8b671c121b5c0e48ca10a2d03160629059013503160138313074a018406285cf01361c7c39a8e751baa1c5c315823715c9031638f809b004e0c4c030813b025208bc55340619882009e04d91810136018472880270136018439c831104b247f438f93f525ba1c449c1402780c2026c39c831104b247f41ac80270c7623141098f60804f009c04d80610e720c4412c833f257a3c1c062402780c20c4404d825923fa1ce41ac81f526e23e3c013869b22e2017c9d94027878a0cfc2f4806126e2009c04d8739062209641ac91fd03ea08fc11b871f27ea4af46fc805f0e221864317862b003a1d642c887bf08260c5c39c825906b247f40fa88c5017a021457a8bb50c7e226c3fa8bbb253e290a030c09b20b204cc104809b022a08fc0998a25067e1ba40028735132a009c6848af5176a01840158f99027e28b44c48aa3162e2c7459488d50d3209ec396814d0c3a1a243548cdd10de17042cf413f86660eac5218ceb177504ce08a809b0dd20cfc013823f026641640028af5176a2b2c5d08bbb171e051c187856b0e5a18744104133878a026c08a8735004e286c0f88d09067e009c380809b0e3e2d841e18315244a3f0208ac23702290486372940102b24a141428f48822b009c04d871f0b86045409983b302420f2a08ac63b0e6a0452099c33f004e026c2e189c082573ad445b41158c06178454c8d9708dd026e6e5809a817b32846e9409b81361c7c08a8daf017a0454095833f0266026c1458bb4822b02f408a871f074a369c04d4115826602f418983a5013617ac08a80a5066a00b457286031fbd045609f833f026602f41d283131c16063450f89c717422e3c08a81bb1c6a42c209fc133017a0c4c1d2809b045e04fc8498ae509a6054a09fcc41017904ce38f809b18d602f2095c0bd074a313404d40bd846e0cbc04d80bd0e3e04ac1888737118a0ae4810823f097604d4092822f04ca098c0da8b7700c23a646508559167104ae19f80bd05d6009c0b38111025606745da8235027e174c4db9219066604cc4c4433395960da44e34235936e) (ReplayFast.packedGroup 6 0x1c743ed81c90dad0a5e14b81ad04120edc2f48b7908b6087c18c81bc852f06b42f4863707ce40342c98573191208841048637035a0f9c80385e90b260edc1bc945c847f1a7403c947305b2371a0d6c0271f723c0c7288209035906f639b91b107be0d620d6c637037a07bc5bb8737035a08fc20585eb0536016461a8ec50fc2181c81190031b1e0304199829707ae25bc21d429794fa0dc458a423f818e17ac39b8b771d8a181c80188c5047231ca0dec1bd035b08b411c81ad047e01642058771052e3b3211fc5e915ba1bbc8af858d024633b420285e90e3a1cdc4c1831905761b3c73182ad0d8d06b6116823908b60a6c39b8b77035a1d5c3ad8753025e2bdc307823e825f01e40978847208a482a22dc5e908b510ee5478371159a27bc5848afb0616106c5014137812e04da04cc09908763b2a14dcfb905351a060198eb08537009c7818e510535199606782e908da1a02331c25923e2489c18d914c85370a6c39d86370d491356218916309aa26ca215c6df22390a6e013829b1f723c0a14dc2091f720a6c0dec0271e0610ac12a8737037910ae39b85eb21ba252c2158e14860b0f648c3429b860a1a741378fb9004e3c0c013822d053606b636e81ac853717843ad87570e6e1fdc10983d70536402a31fc0290636094495e462fa25e366a316c8111cce03aa22dcadd104d0c167dc802708b60c1230cc5e9004e10dc40880eb1d96252c6d0430584ca08e4116802716ee1cdc2f4871d153a2b7453a90dd187a017c99b41d583aa0c1428684d883ab0874286810d0d9a186421b80eb041607543ed46198b9623ec18245cb84120872182c21d060a30646d743058a1a1cec60c821d021a0c142e586cd21e6170a2e5c6371cd9160e12282211e350c162af84770a1a0434366821d0b0619343158d6703fa083437383051ade27e46a345838abe11dc286810d0d9a13a410e85831ada359c2e581cd03a2332c1058cad0962128c01c8c572862356a2e5c21d0a1a3064520810c8b0718dc4c341a18bce0684492450d841e0872267c24b1e31107e2a285470ed90be617c8ea8882b104c59f43e1895a16321a5c0272211087609a821d004e0d2c1b3910886972ba410ec0270439091e3668167289908763168135804e091c31b81350ee20874884413586960f841848023048e043436686a7026a440c3b8841f203a17fc59190db27f60e34942413586960f841848727048e043401184150ee202bc58d841f223a40742b783b7026a2c8c30d865f1cb6202c209909702224f1a20fc77116160d7c1c54415848e440a1f0c24722110d2e5748247804e091c032868b004618dc1a581ef075a0a7436683e509d217ac27a82150abe1d740a0896d17d20bf45f080df05ea4d742ab434b8046091c31b868b03de01943428683015e0dfc10a855f0696444c5d28af3142e2e644df856f153e044c5c38cd91f890d2e3728c62848f009c123432f8abe10dc471900d167e103446042478046091c38e832f0daa1432197c2470e3a0cbc3538023069606641f08edd105a295c03083c11e660854519863f045d0f86197834b083242d21a5c023065e091c3538199063e3b62123c34b07c220b412343e18696008c2f5832f0c3a1a9c1f082df0302234430188ab042e266c03082d70982133c3558d7f21510d1e2d28a7c865f008c1a38637065e10540cc81ef0cfe23445ce85a905bd105601185ef0e3a1b3486a8419064e17fc4038415112e2bcc50b8b990d720854344432f868e2a3c380832e882b056409f863b21fd0cbe38e80230bde1b3486a80af24d20b7c468881910fa275c5288a4d14fa2a0c2b7818f0d52172c19786190dc10dfe1d185eb1df21c0c384885523c63dfc9234347868e0d2e33f88d10dee0f843a3434780462a3c057824787c2060616f8a77150623442b688630696160a011c637004e008a0a7c02b035d008e0118ecd029e019434180230e7619946fd414f80463b340a780230302091c5548309216a2dba0c0c14f0046060412389fd0dca1cd449c890107720f345b28e9715bd06060a780230302091e1b38aa883032aa418485ff16d9053e53680238ee2008c3a08023029e060410ec0650d062a84506920118ce24e44008247077226320c0c0230dfe053c34280650d0619945619201101221a439f837f28220854343414f94c2008c03286830cca444a011c0231956008c37f8181021a2ba437b8309240217fc40188071646225c3f881211272190451583b9162a107c20a91e1068a0d1c0a7821c83032984011c62d0dfe060401144198616384a0c0c1810832198c5cc867f11a20b7c2d68215137d106637b85e90c3617fc80a830b0612226c44b8a951016235c41682df042a18ba1f3cf2526e906061f3873308322abc0c0838a88330c2490090b5100e225c320841d08322e2c39ec69d0cc91cce5c38ac30eca1dea1f3c5ff202a0c2444c889b155e21a4405841d07cd1c8e415824480471c8c011866315151c8e3919015112e235c3a38701842a3e5a011c21500451bfe37f89f100ca1a0c33290a68dff275c38086fe8e0f0f349c346ffa206275c37f89e106120c9c2f48807112e1904209900d0b2615d4026821502791bfe37f870186ce0dcc4ed821512851bfe37f9201100e225c320841d14091bfe4ee841d0c82226443480b913bd1bd62f486dc8dc7)))) (q (q (ReplayFast.packedGroup 6 0x2d0200dc01b07161b1c5ad801b16761ae45a7868300b21a34032401b8d722d3c3638b5b0886026c35c8b4f015a0ee40db85ef0da21c6c36f86c716b61bdc28c801b21aa039c56d81111ca6255419a401b8bde1b4438d86df0d8e2d6c37b851921aa2b6c49c897500360cd2056c6b9169e1b4438d86df036e1b1c37786f30bde110c0568b490a32435436e46f38dde1ae45a786c716b62cec1c5868300b21a365a6868d15490e2e36f86c707162d6a377c6df0d8e2d6c03286ef07172cec27b838a8ddf1b1c5ab86b9169e1b4438d86df036e17bc07381110a3237c486a8a2f15b609ec370d1a71be91b7e3638b5b024a0d9c55246dd9d2e2b6a363c72f200207ba360c02714d51ae631b81ee8ccb0b9433246b78c762ddc73980d08d5717a438e8437033203ac77c8469039a0af41db46a98bd2180c2b890071ff23fd49e286170ec22d4c63f8fe3080224c410080d1238a059c35b4341991e0cec1a08c9e8d3330dc1d0469780b6020c2958e868d1323b49fd46878a1a0432331cc590b82311a32ec12514951966110802704890be61d383cd05f2156231ecfd1126917ce6ef93cb255214522a3c55f18d1131e27f8e31098d14c606b8eaa89ff148c27588dc89fb1ecc41d859b0a62275489b422b845637820cec2bd0339135e27e84fe83eb1b940fa42d1803a0b4223fcb71035e382220bc6130c2a3b1215ac2b508fd06f60de847088171c7403a8ff704a2163c15dc70d05750fae0148371803a09121b7cd230a6234aa092c02702490c6e5b185a3166509a638d84d6825f0eb41f8865920150496097823b0249056e5bb8b0704d104960ad81251c820854165c3711769056e097823b02b50956781825484b31b4c38d8df082b7056c0928e4106dd056e7dc812f8596056c18d86a1021204ba0adc2cb04120c6c31c82cb04b2056c120823107d225ac20591eb0e76442448b91030a323b3408c8417010e000c7068cb487d317a48af8add086a16320adc31b0c720b2c2f985e302b50c6e31c8259024a435a165c25907663c0a14dcf33052f0f0461e4259859619743b986390e360a5c39c82590d2e4904311910f048208c42a38a75005e2edc5bb9095042639cc597829a852f0a5c32e877315250a5e33182cb0cba1dcc31c829716b608243b98ba1171e15ac5218a1f20ce056c5b9841721790a5e350812e82b71cdc38d8c4d076e0c641ec8b07052e0c6c1ad862502b624f41328b4c8537257c14d8941028225a431e42cb8cba46441f4873904b21a5c8d782cb20190fa631c8e410bd219748c887370cc608242f18ec523d6408c5958a431742287c5ad8bb916e6021c22c83e907d632c465282131ee9198e720863904a919760928e41176918f604391eb000518e610a83b287631b2c70e41098e361ce49648ae304b2188c084431b8e6e0ec2084c31b06b2459c0848f3c86e32a1c1b88b1e8c1f01248cd44d58d2e4bf200dc625088617bc118824115ba006c26a8c888be71a5c3118bb725f50ec618c83d90761178e0639179245115e646f92a90c95135e2f98ef088fb0e9c91c44098dca1dda0dec267081104960de83b30249116e0c78a848877063c3f1430580ba38840b042d98d9a030c268855b1d3d0aee388871527e904967208124855b18ec3608751055904960928027037a0952156c2590e6e1e0c3608f370dca1a743678ddf162215e214dca2d2426288a12acfd5152506f60de831916ee10ec8e141bd837a049414d8e41055a009c15d812f0d060c14549412f8e6e01e4100812f15ee15742b283df04aa0f5c3e686f304e90ab603c8201055a1a7416c82130c710f9e2d1928c8537394472081bd024a18dc39b81ef171e106c5d08bb90b460a6a182cbb915ea0c2c5d0856b125d0aee7208b8e853711643948e0f1c56219c2fa889d05761d9a14bc737060906f614b829b047206f214dc5e90e6e3b143038b7705360954801429b8bd21cdc76286070c6e0a5c14d818916ee0bdc72083e70d4a09d21f3c2970536048c09881111c82049439b802716ee17a4762860705ee39cc068807728e61a0c1168add0bc6403418384130c82226c405832b15250a6e61e8575187a15cc70a4297852e0a6c14b81311c8217a401386370e6e3b14303845b037a07bc352902309ae0f9c128824487cf009c13a83e701da11f20dec5e90379135e3529023004e0f9c136837488b717a439b8ec50c0e322a14bc5e9187a1c3438a829688772314303900288570c641ec8fc2880b0f540d240ab8bde02ac31e42ad8d3a51ca092c2ad07660492199d10d16ee085c34c431b84b247f2156c215024908fe1e78e7c846f013412241c9874608a2092c027024a3c0a0d6c73707b23f6a092c0270e8608fc0e481ad00b218dc72882ad03de01e40928413046d0ab618d8743047e0164156431b847e43ba15dc6d90cb90ab620d8236852f23148d841258abe17ac25b8209271e185c28b8125233508fe0e481ad052e01e411f8ec2852f18dc0f787430ee2072402c873b052e10aa14dd07b04a20c6c39b8912852f41ec128831b018e17bc39c8663205e47f433282130c763b9a0e4c1c900b21d0c4b58ecd083a08de94884d68393009c31b873b035a0a5c0e485e916f206f622d831b043e06f20e4c2090bd20f9c80685930ae6322410f822111ce31c480685730e2a072435282368393) (q (ReplayFast.packedGroup 6 0x72c0b2840b0ac1073e0e881d30eba2a34289860a82ef011c0e58f5302ee3802007c1cf001e09fe0b88c4a801f09b400741cf801e324c660826d00bd057e16e85431dcd017e02f8c4a801f347413f8d21193e036403e816900ba2fe401385510bba45740228d2924de1294691805b0a4a0bd4672816f19823214007813d028200a407f85e9087a342c39181db053a057c7278d1b058e0ac468f81eb22b5003e13f8d211a5205bc66084a51a461664292805b00ba05a48ae8d2d004e327c5fc81b70386342c0ed815f1a36088400791b3039e182c27488c90d1d073e0e781cd1e4d0bd613f8d210bba01740b4915d24de34a417a843d0d46158217ac1e904fe34842ee805d02d2457493784a51a46149468e80450aa2327c06c86b304320f94a5f885d0ffa4e5417a8d1b053a1962359cc9f02d209fc69085dd00ba45749378c93198200e40f484a51a4614942a881b70d1e13a40b08029001e3baa347c0d90bef3a7404545dd989634a40b88179192633022a8c16900ba11dc937915d0a63312c1cbc49b1a5109fe13f83138922123c62582e384e234b213fcc9f04fe0b8c62584f100760a4c7dd42e384fe312c68e8c9f0fd213c43ca884b10b6220c63e829d053e34bc68d822111d20b8c14a8d250d4e2d0a13fc043193e05a402e807b04fe12ac6948fd71a4509fe0b4805d00f609b413f42938a52149c6978cff1a5509fe0138c9f09e2104c06c854d02d2347413f8d0b0526154442c87931a7206dc2fb900512da3302149c54d0a52149429185271a5e348c6928d2b080e1b1ca5585eb0d66147a13fc4f101b205a42ab84f10076036442d8859106a1e4c69c808d036e06e414e829f1982346c0a086590afa18dc21440e589e21a3a070c027028102fe013814280bb0174070405f82f234a202ec0e50e261c3c05f8bf901d2312c02e805f1a42030c0608b511a3a02fc59b8c9f01d2312c072870f0e2a1ee40788d2717f209fc27484ed1a4a10043638d0b0526232c0dc8cc102022512149c0e501820a7414f8d1b0446014461b829284ff1ee461d87870f2600cc072870f0e2a034c0608bf91d4a022c14e829f072e06dc68d8d0b044601442ee8293037230dc21a83131c7e330202fc0c3018202fc59b8c9f01d2312c072870f0e2a1ee40788d2701a62fe4278827f1a16017c6518ea503720a746608101009a25142ee83f70c6e449202ec16900ba05c213fc0bf0182030c59b8c9f01e2349c2788b511a3a03a462580e50f720e5c7528d2904fe05c21cbc0e50e261c3c38a80c117f20a7414f83971a3509fe0b4817925b2330418c8f8681cb1f6413f80c301c203045a88d1d01d2312c69487b901e2349c02f8c3b1d4a1e3c14e829f10be346c72b8fbd1a5e1af407283918a46349213fc0c301c203045a88d1d01d2312c3dc80f11a4e13a427684f11a4a34849c486a704fe34bc29482c900be30ec1c8878480bf03a46258d2902d205c40bc805f198109fe27480e101e2349c2768d250ba22fe486c915280bf02fc02f40e58f7203c469380d31e6a2f62070cd2b01c2348c0718c9f01d203943df8d2481cb03a4625803301ca03c469385270f723eec0778d1d01d2312c03e805b01e2349c29387b901a6030c05f84e909e21e9c6908d1b08020b0c27086a704fe1f9c74487eb0f121e7c8758c3b03be33940b48d0b020a058213fc29f0586016c13f821b1c4e1fa429881df03c6342c0828ce48f4f13a42788cfd08023482072cd2f01ca1fd20a5c5bf21f1039603e805b01e2349c29387b901a60b24653885b10ae1e244478aad01d2078c6858c4b19ca30ec0b492dc81c303c46938d2b0a4e1e9c3f18d25080e1edc64f80e101ca312c68e82c905861f2c6978d1b10b633f43c4850502951ede69587b701e2349c29387f50f721f2c42d87e98f122f623f1c0f11a4e149c3f1885b0f121fa23fac0ef1a391fa63dc80e3193e2f643db414b829634823f1c7b901e2349c069854f09da327c07294bf1a391e9e3d387d981c6327a3e5c7b901e252fc69347a781e2349c69585270f72034c03e87cb19ca015c0f1888f0f4e215c446854f09d213b46928dbf0b7e17e42cb8d288f9703c46938d2b0a4e1ee406980c3018203a46f28c4b1a3a00cc036878f10be52fa3e1c17919811efe625803301e2349c293940b0f7303c46938d2909361ede0748c4a8f07196468d477b993a342a3bbcea5053a0a7c4748d1a8ee70e5468d476f97da1d723b2d01521363a6a296c947131627d40898a64821f3ebc2968edb1dce043a3b0c5a31c891d363a58cca8e8b0eb46264743856a14623a0c1250f911cce5a58fac8dff419c54941a5834a03440d782831da91bce4958c8320250ec638d83b08ddf25340ea89688dbf3e4c10490fc8dbb04944ac436b93c604645584363824a0dac53f8ab906c62c5a363c5d526dd1b0600f93c28d1b02047a5466d824a0b345da438ba7fe33a4336433f914a1a4214dcacb0a1a2afa073c02f18e620a2056c3af04d1006e36385190f721b0400d86df0d8e2d6c28c80ad1016236c19f82de815b1b1c36f8b5b036e146405691e9064e3a6c552830715b62ddc11f829b10a9006e3638b5b0036016455291e9100e214c0f7868300ca2d3420986cb0c4a02b438e8b310bd214646f890d5145e248c19840ad96761b1c5ad86df02320cb440488692062) (ReplayFast.packedGroup 6 0x15e02b804f1a4234a402a80bf1a56165c0f18379200e29540c48c4b01c2349c29383e281c301547c3804f06f2401c52a8189189616fc02f8d23001e01745fc85391db60b040268145074a3c2c6de8c9f00fa30ec06a878520c64ab46928535080e135c9a18d2e817f013c02a81f3193a0aac1e08d25201a16fc52a804f1a42184c0c48d27098e312a02fc04f1a4234a402a800f08f6017c2be85e90b1a040c6498ce50b324eb4439883b0f6613f49a689051a561dec692405f80aa017405f805f193e38f40708ce501fa03ee374948681c302fc02a8d29009e348423d84570b322d042af80e1096d02fe02e8055069e327c02fc05f1a4e115c07d8ce5017e184c1b740fb80be349c694804f1a4211ec02a800f22e6312c61d878510762dd435e40bf80aa34a40278d2108f6003c2cc8f451082379c4828d0b01fe18ba02fcd29009e348423d80550a4a16d406c83e30a9e312c42d80bf1d0a4d54672404f9a52015400781851a46017c6938b47193e013c69280fb189605c42ca86bc81f7017c3898d26809f017c69381851a4634a402e80fb1896122402e805f1a4e03ec625840109f601545a38c9f030a348c0278d29001e30ec3c2878b0f6621dc13f857d08a6090c07e80ff19ca342c2cc89048487090c0a2427f9a52003c9d6835681f712bc47c405f830a348c6948055001e0174240805f04fe216c3c480fb1a4a0ecc64f8c3b0817038462543b38a0a0d3a13fc1851a46017c13f8d29090214942a6804f0766312c06e854f09d24c84229864709790ece0c2805f06ab0154070c18901c109fe02a80271c7d03ee69484811d0a0ecc9a6405f8afa348c694848100be312c06e840b1a52120407d8355193d017e2be8d231a521204292800f04fe2d042db84b10e9e10f44398d2d1076118c326818900bd06160c28615189506160c293ab1a4d06160c28c9f00660ffc694800f052613a42768d250a7e36fc8df947f00ba149c2948d2b1a5e181437384748527003c694849b18761e3c42f80d50a9e14a42918d2f1a4a1ddc1498d1c830b34a402a800f168e349c30a8c4b01ba126c0c280fa8c2b12946f640fb80aa2d1c693805d069e34a406e849b01f517766938d2d0a722382298cbf90579102e2ee885a87c7015400785b5284a3adc46e43bf892a34a202ac0550c290e462448d2881f713a428280bb8722153a044cd1b0112347202ac0fb017634840db81c303fa083c685805506ad0e5e2988d2680ab003c0ed80550c2634ac69489850f6a1f1c9de85bf0b8236d469240559896035402a807d1a4e102c6968397077e14942918d231a4a128c6ef43979a4e312c0078785072e30ea1dfc1db001e1ecc3e2888f1cd2410416083bf066e0df41f18d1e8817076c01980d5001e12743598c3b09d213b43c2878f1a4a1f1442f93bd0b7e43e4290855481f702ec69081b7001e017469486ef0e46349c10481c31bda45746858477094a34b46918525192633942cc81db01f600446f58ee105823e7c327840b165d1c8e05d8d210e2712bc6f646ef81b2349c10487a2817702ec06a80d7189606761368d1c817734a41ab80bb0b32165c6918d2b038600ec2098085036e2fe468581db01f60674274808b0f221f140ca85bf039a184c5cf8e030a2d0676107800f033a08246e589970ee225fa0cec4f10c26349a05dc03b036e003c0ce88410f2e1bbc0458d2309d213bc6928dbf0b7e070c68581db01750676007819c8ddf4d545ba8d270d7b184c695419d8386379c0ce46b3987603547ae462f804e450a30ccc4b001e01ba30ac1cb193d11762a480d082ab20ec3d9845d002a05520c2ceb910b502fe07e8041030a02fa2eecc4b001e3ae22dac05d09d213c41a78c9e8aa3165c23685451a55074600794250f1e217c27f81d084ff166413f818519c90d561aa83b38b320d5e6498ce486ab003c61d94350f150bd628b8ea30fad09fe2ca85991a5637dc672424f93761a144e341d19bbe34920b8c48902e106764828d0a82ef12242cc8171a88630ea02fc9ab135226c2007c00f0bb900661d98164801f003c69381690f46185400c805f0b260104013816a80bf006401381690282093c66040199a5205a402e81fd003233040b78ce500be01ec00e816080bf34a40078d2702d21e8c6908019198215fc3098d2b08ee12cc2548d2d1a4616545ba884110ee1cfc2da4019836e003c69386131a56185469481690f4634849958041038612a42af80271a16348c0ef8b75003220f49c891b30f8e03d49ef8db305ea065200cc1c31a1634841fc805b1a52017c64f803b00fa003c693862f0436184c6498d2b19ca2dd407d801882d7050409e81030b19017e02f81cb03a2074c0e2800f1a4e2fe4779819c80bf003c693805f189634a40b8817919820d542af817680bf003c693816921fa157c7c9400f801e017c0b5827f189617ac7c9427f82d6017c007805d0bd634a41a787c282d705a402e805f04fe05ac10c427f80be003c0b481eb03d20d5c13f90fd1f261f5c35186190476009c3778141198109fe0f4827e82d7017c007816900ba2fe410182b118961544737919b198200740b5816119c915465fc82bd001d0ac67c98d030fad017e00781cb19820ac402f440b8a863492158c00f039633041588ce502de34a217ac5c11a490ac6694800f02d243f435181e903a6))) (q (ReplayFast.packedGroup 6 0x17d47c985070c2d01a662580dd0029015e02e8011193e14048eb8011038a327a008cd29008233040078069189603540428d23091230ec0088d0b03721104044800b01c23482008c0690982015c6958613098201a402b8d2b189634a40428d2309120354693800b036e4d2c0084085898201a402b8d2b03da017412585411896010420380851a161754a558613001606dc6ce81af03624d2c00e810b051e062c1e4810e810b101c0208cc10372065c0a24069816e101c6d880b703ee14fc0428d2900823304693800b036e06e4685806919ca377c05f8d2b21ca11a4a5540bf81b2149c2cb8100816f34a40208d23016e348407d8d27090202fa05bcd231a5202dc07a8ce50082330423d80e50d7a02fa07ac05d06f502de6918d29008233040078477017e03ec2598d211a5a15fc05b8ce5030e184c695859516ea20f44208e5d10ee354c2dc8d0b00b24b6205bcd2307f20104660857f00b600e403e800f01ee166407a910508c202dc968811f0ef21ed43de830d106621e421385ff0b7103d62bf9435108103965d48de916e902fe6918d2900823304693800b01b206dc0dc8d0b00d2004667285990a4a0104660800f00ba2fe405f8d2b0baa092c64e86111cb20b04015801126de37740f08ef9071e347a05fc52503c602fa034c1e7269604149f2861680af312c06a80159a5234940208cc1189600d400780151a4e149ca3f40159a52312c00a855f09f6348424a801a802b14dc2fa8d29008233046258035001e017403487850f1620ec3d9888510ee2ea467280151a4212542bf8b750b7a348c8df8dbf080e53f49c78d2d0c5601648128057062a1b9c1009286802b34a46258db50b7e17d40208cc1006a003c02e82d311f234b42508d2306de165429985f91a5e079477e8d1e801706240058275001634740c48c4b002a01440078647072e232c14e829f0f05002e0c48c4b1a4e002c24e826f1a59002e0c4811b053a312c00a80510082330407280f91a1603dc672800b01ea349c06c8039001e01743598c3b09d213b43c48d25080233b436382211a56346c293815f1ed234bc68f81e50d1906260208cc101ca03dc67280f91a16349c1388d2d0312006c24c8d28831301e496e411b9896003c81f40e59a4e01046608039001e34a40c48c4b01ca348c292947e81cb01046608039001e349c00a8d2901ca06140c48c4b18761e1c72e811b064a04742be87850f8a232c14e86b309d2100429f91bf1b7e377c2518ee50c8609d436585bf0082330402e92e301a207648b390f7034e342a0c4c01501ca06240fbc4a51bbd0746200913b1b7d062669380151a5203940c28041198200e40078d23031213a40e8811d0f521ec43e2887903ee34ac2ca85b683ef10040208cc10d8e4ed493e8d0b0b7e43dc0ee84cb1a3d07460c484e91a4e348c2928015008a34a40728185080201742be844d0c1612c431b8d2d03a216542cc85a51a5633942a0927d03ee1b2c31280d125c63474a5f869310b5074607280150802062427480450afa11342588d2d1a4e348c2928d2901ca061406c800f0aaa216c43a873f0b7506266938d230a4a34a4072818501b2010466080390bed061624081971a45039669380d90082330401c8d2509da022c2a9879a802b349c69083131a4e34840078041198234a469c87950f5a03642bf8f1d002a03920a2c041198200e40078c3b0d6613a46df86c70b7e0224685413d9d220ae2081c4811a51040603e80411982003c02e80f703c620fc1608eda8113010466081b901f21e143c387c50f2606540208cc1037201740ef81dd1a56347c2a08b59168a022207dc401008a12bc8a440e18b7e36d205fc0f711d5017e5ba92811e39015e18a847529fa1c3433c401980320ffc02b84a5123a4aa202bc01900ab0ffc02a846d0a42349c6258041198200d4007947f1a5101566938c4b01ba01046608035001e017423b84a300d61e143c787b310be01542aa85210a5203448e08d2e80ab34a40208cc103da34ac5d481e919c9013ea128eb709fd006600c8ce5008233046908d290afe003c02781ed040234ac2cb8998809f0104660801919ca03dc6908d271a5215fc007805d009e312c0c5942501ba26643c787ab0b2e217c0db8d2b09fe08642a28d2501a204fc9c7404f80aa0824027801919ca34846938d29091a0104660857f1bbe2cd4692859709d634ac596861105e9013e02780559a4234a40208cc10afe003c4d140199a42349c0f4805500ae37640c3801880af3484693800f189650940e8878f097e217c27f8d250d3a4e3a02ac1e91a5212340208cc10afe003c0db820902c205944c580f51c823c744d287af00b21e2c69694250956312a027c4ab1fc101061ab804f1a4234a4007804101fe342c02a8057189600dc02f8d270c321e143d989850d79017e02b8c4b0082017c691804f1a422fe41f185291efa34ba02bc041009e040c806835480ab040c080802b00be348c0278d211a522fe423b848d09261772020c05f1a46013c6908d2900aa015c24684950926349c6258d2d0082009c0a285e90b1a15cca7e4057809e348402a805d17f2015c69586130c22349c2da80bf18960a4c64f82bd1c7902fe0208189004e04f202bc0571a1634a402a800f0b2e26143de8de710f21e2c2db857d08160154007805d1876327c71e80fb069d) (q (ReplayFast.packedGroup 6 0x1d3c2498039193e13bc21188310f662ea435e40399f26009c9e38b3d00ca01645a6813513ed0036104800b0952017403d80211b61002e0208cc1001e00e4005800d007e015c0c387a31a4234a4788857f1331015e6918c4b072201046608035001600446928d23001e511201fc00b1a46004469280411982003c693803f269a21143c78057189600d41de4057802234940058d23007e4d34742885b1a4e14aca5f819c807f00e423b80f50f4900360068d27001600e40f48d230022349402e8bf9007e061c02b8c9f01b213b46e2847701e9015e7c982b10a223c0201fc00d1a4e00446928d230a56312c3d2803e801b002c01c8d23002234940208cc1001e34a40068fb5030e312c0b88489193e4d345a388411a4221dc81a400d8c26017401c81e9001a432c10c400d9a52002c01c8d2300223494007805d030e312c0b88489193e2d042af91d68017348c69485951a56002c01c81e9002234942958bf90c26349c240803f1896061c0b282bb001900fe0088d2500823304007803501ba013c0358d210f1e217c2a784e909da259464f400d808230f469481e900223304007805d0432059496e91db1c820034685945f12d225244ad818f12ed002e01c8d231a521654695800b003a0824a61400b9a5200e40f4804117f2002c104816505763904814874a801700fc6918d290b2a34ac0db803903d201045fc82090bda184c0b28161001612dc15d802b193e163c5468e830a26114a01fc1b7007207a4691804100ba2fe40c3816502c20aec00e802b00f630f469485951a56184c25a800b039e327a01ccd2319ca3d1c01f80150082330467280f70022349469183fd0a56016c0418069269a02143da88490f2631ec26485bf0d4e028469585c11a16015c0db81c5193e00e404580d7011e1dd468e829d043609e49288d1a80af079c0f18041198203dc0088d250a56020c00781b11a52039424084871a42349c6968273168e015c68e8e65193d028669180111a4a339400a8069269a184c0818d26810b00446928d2319ca005403483fd0a56119401f8041198203dc007805d226e509c6958d1f1632193c17140698082330407b80111a4a0ff4295800f00ba2fe441e88411092379c2649137120a509c3538d2b1a16347c58c90b706020e543b18146807f339469180111a4a0104660800f189600d401f806901424d32034cc4b0722348a01fcce51e8e348a00ac0411982339407b80111a4a348c295800f09d201a469380851a4213bc64f803f2172005435e40a1908221146f3878f1eb64b4201fc041198203dc0088d250a56003c01f8f93129e06dc6858d2903b611ec2cc8f1d02aa1ea2042cce500d2349c2748d2300ba021464f80a1189612bc3288d2b03c602846258d290b3212bc0208cc100223494295805b001e017496887bd1cf221149a684871a5a09cc68e85670f3214f469740a18022349400781771a51021667280691a4e13a40088d251a4614ac0208cc1001e2fe45a381c51a16076c0428d1d0142312c01a80db1a5212242cc806b02aa1e12050c4af0dbd02165a3804b11663a0a034c4e90022349402e84ed09d6327c690804b12ca41c44a781b71a1601a406f82b71a3901a60ed8041198203dc69180111a4a01a43da8e790f8e1a5c0ca82c10b8234ac0f68b370a9234bc16482cf1a3a0aa468d406983b601046608d23001e3d1c968405f8a72017c04f88bb0795017e287815d1ffd015e02e82c101a214f469782d5059e1dcc68f404981f2342a00cc6b90849005e2df84e6802b44dc2cd87bd108a3d12008c0410022327c00a803f00ae005c6908505094a074200bc019036e015c203853f002e342c0248d2b03be010466080f90022327c694800f007a15fc78e87a90f621f1441c8879032a064c2df837d09be380c27485011a4e123421485bd03aa0ab49c7401980ae004464f8015007e010402e809f0a0214149e3801880af004464f8015007e01246958d290082330402e8d230b2a015c04f84e90a0214146938d2118ee50cc9a34057809234ac6948d230b2a0dbc00a80411982005c68580f90022327c00781b700be348428280fb1a4e06145a08887096216fc6968e910c9e19ec10489aa802b01246958011193e1304625801500d2036c6938d1d0a02054a024c0570022327c02485070a6101260088c9f00ae142402e8bf900923a0c04e40578a82010466080171a1603e40088c9f1a52003c02e80571a42021405180a125f206dc0108c4b1e3a110426f87a9015216fc79840858022327c02480571a4217442a080411982005c68580f90022327c694800f00ba2fe404f81b71e3a1ea43e281d3010a138c534840f0b7e065405481db03ba1eac6728d1f18963cf44124085876a2fe473140578022327c02e8bf920e2140c9c48fa5076a398a00bc011193e34a402e80571a4e021469585410baa07cc06890fb058234842468017036e32740d8801d0056042c04f809d11ea3f0c274829d16320b6c6978d1d0a524d7a00bc0571a4e34a40088c9f010a34ac2a085d521f634842468041198215fc01e81f300ba034400780b719ca03dc78e87a90f623a5441d883926aa348c6df94ab09d2108c00b80bf038a396205fc6a705820df414782811a3502de0428d2b0022327c0e2934a8113059c56a40858022327c0e28011193e130402b8d2700d2) (ReplayFast.packedGroup 6 0xac270801d1f0e093480890cb042a00fc703855f0e9601ec083c339006225ca01bc033006e32da066c0cd0c0620b42f0820f23a60b5a082ca231472289c1848365029a0ca4404877f02fd040e092850d00b9040621e809a81f717ac3f040f98142017207bc43d0bd2519c026816a81eb28244e889e5139a282a072c311010e50a2070c52d09e611644b040db86120f9a06cc319062d03561b58a4e817f193c26d40bb8eba1c241cc40b78c12367a057cd9f02ce4b6a054d381250e041a050c1250a1a25c2034c05b00d21d3c4e3409192d234ea047c1251595016e013805a80d3009c09285fb0e9e04940348aca810b181c6bf406986ca0db43a7805f804e2a4a02ec02704a90156884805d00aa1b2c02f8a830e36008c53b806910ca38744eb821512ce16c4a364069811e294402e80550c722934187805f1506008c53b8069031e0ec44eb406990fe206c09d40558e760214547808f14a2017c541805d004629dc8848091149a01a44eb818f00aa206c43f845524ea28843a28a6c80ab023c5288091149a0c3c37b8065151e008c53b805f150615b402e88d3116a0b7c31085af1516015400d4091a21201940478a51004629dc02f8a830ada017486585f514fa169416f88d110fa171c2e2818f22d202b44eb408f811e08ec02e408f80ba023c54786cb0e364ba439d8091010b049404287c88123008c53b834713ae28840478a8f00be017401180910136104c1c988670fe244241bf8a6d0cd22b5a048d10900be008c0c0408fa2121a9c032805f00ba1c6c1d1845f22d2008c53b805f150615b49318a7d10fe169446982df010b085402d405fa21220b402e85e1221209645108085151e294413d806913ae29448848085151e017c536802314ee288404382a50fde1fb437b8603047e205c4548385149a29f4545830f0ad641da042c05d0d961c6c2f080851be24422042d10900ba017c38d86cb144229b40118e1d13ae47ac043821506c101ae209809a80bf442402e805f0da21c6c70e80ae80bf179402e86d10e36017c86a910880bf017402f810d015a294402f8a4d061e1c9c0868a51151e179402e871b004629dc8968a2104f6180c10b899b151601843108a7d05ae15ac260912880bf08fc884405d950e015c53e802314ee169402e88d110c64424a378215041e25b202ec7250e8e016428691088047008c38091088047017401186a91505015e39d81250a1a1f22011d10900ba01a44eb8a7d0ade17a438e8023150e017c43f88d300ae0b7c02d823104820fa202bc05d0d06019404d8057087a463a02fca6d0b7e017c54791691b46498c2a5405f8d961d7486a805e8047008c092805905be3b644688a8f11264fac80a8a8a80d3083c884405d80d201743668f83221101a62f18a8700ba1a1c7c6910880bb178c54385ef0e3a275c10e812500ba2a0c0348a8f0ee21cdc530912d0b3e28844ca812914a101a60428069018e01aa034c437063e01a2042c5e3150e0874222808f010a2a2c05080910d6d02863668dcd0ac61ada047cb6b01d502162f18a870c360874092805d150629f42b786f700b2023a035c5e3150e0874092805d150629f42b786f700b201ac545861b010a023e535831f08b21d1c46888cf118621b42ce85f521964422042c6cd0bde157c07589ed00f205aa035c5e3150e087436685ef0c564384627825b00d6157c075851502d601be26890e280d71ce40fa40698bc62a1c10e86cd086e10c422280690c56438439c825b03e901a62098059024a1bdc3a388d111262a1c8918a8a80bf3cb452884c1197501763b88a6124562a1c11f813480b704942fd4055a15a1a5431d905900ae0d1c02a40578d960da45a6405580ca138c8b48d90809f1c443218590809700b401082448093511c5494041916e41d4472403fa5b24e7494385d880732cbc00cc60312020ba43b5400d801a00465628b12801f35346a8400b807e13a401c8d21001600642508d27002234942768c9f12ca0ffc025800f001a312c23b8041198200d406e806b0f0e39740db894f1a1603e408e857d151a114a01fc00f001a312c00c84770082330401a800b007234842508d2701ba01ac3c7885f002202ea01cc01908ee0104660800d189600d400780390f0e01ba01cc041198234a42bf800f001a312c0088d2507f6006401a847700ba20cc72e842309d213bc64f91d7036e07140248f1c8033006401c8d21001a0efc6254019808233040068c4b006a18640088d25007e00e469083fb008233040068c4b006a1e1c4198018807f013c693800b007e11b401080391a420044692805d17f213a4277805f193d013e0088d25007234841fd800d1896003c06e849109d61ae4892403f807234840068c4b00160044692800f0a72013c69340398072002c006805480734eac005400d801a349c69482711a5a1264694800b007212941ff805d008a01ec0c38ce50aa22d0201ccd29001a349c00580111a4a0104660800f1a4200f41fd848d09d615fc2118831106e20bc43b8c790d4e00e42558d2d00ca16f201cc0411982348401e80111a4a0fec0068d2709d634a42bf848d084620dc3d7800f0072262c59681870a2e339407b8f1d036e3c0201cc041167d003600593ab001612a429c800d1e863392006c271001a01046608d291a4215fc0088d2507f600f400584a91a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dfa0e3c0f50b4a3cfc5bf41c58ee22c6a0cec3cd033a1bca0ddd30f079a1c6c36590d50c22085c0b3876c827b08c435086cb0c4a2e6c1988f15027906e610a8068836b08544e341ab874e15620d4c23107d105b60b6829a834f51844004189883206220d0c2cb08361b720a7c1b1035e00740a7419d879a0ebc17c82891f8e41cc049839d03e6059a0cace9b2032421a053ca6f13b2021c511407d832a1dc403e4081863212ec1d082ab08dd01fe311871b0e6e033c378825d0c02465c34a85de80fb065448a807d125a143401388ff024a01fc04091510392243203ec02711fe24540ce800f12521c6c03f808122a224341d188ff014e1f6c1e5892100fa23c20cec195004e049439d890906ce042a041c027021501f603f808300fa3f220cbcfeb05120c841ce83dd011106566e5893e823b1c442ba85710ae6062c29d811d005d023e0dd887b1c45017e047836506da372c02f408f9b9606541b9808e832b372c085414f9b0e053c1ce419388b6294a0c5c02d0d9e18cc143818483130c9c085418595361b0a0c0c6cf1eed05fe5f1875c82ef07b422e4171894e44c20b5cddf1e52145a0afd22f065505762388473005a29220a4cded01d209ac03d4135968a3aea08fc2df11a2391c196810a81eb03d410a8023804e047c07a84d900461cec08681350412003c0a481110ee204340928b1b2636440a0a4cb3f0826043409280650e76519c09a865b21ad04d6728815b021d047e07a821506bd040e2f4873b023e017403486450c8e51ac09a8b3e81eb0cd408180f50c61040e47d8027029203da07ac0f5020616b44e1410381ea009c582801b11f617a40a489ad151e1cec081806514162de40898129065a104c8a540f5866a1a1c5bb88fb0bd205240a880f511fa32520a8c02700a905261078c9481eb1a1c39b863711f61c74013873b0206003c0328b79216a04a4183830b082610b48ff81b51b3a052423e897b0b5a044c07a41498e6e009c31f8244823f04941cf40e7828a044401380490226045c0a880e70292287c5d0814d1596254c61e870d0e2a047c20b8ed681cf001c4a981450d062ee403480270092039c19b83090e563ed45da8ba1187a2cfc2b48031094a197c67887810ca60d22073c95318862b2c0038a1f01ce055610683d681cf30f459f81fd0e1a15cc2ba843f060a039a0a8d03312a205120a3c6850d3605344884145849e26fa09dcbb9024a143432e4137951e01948484135809a04a60b58592823f03041ef83d7235104761da8136823717ac16c410fa2822bd207cc73b01f1042e02a8a9281e311dc0d540ef87021392071c72d02a1032e09282cc818b04642b6818f1f8a41fc7f6403d8c3a0c2c13d8e9b22a247544038801007a1fc44578817054a2be435686b11e5e035c0dc84ef05aa14bc0ee8e70814b423485592de807f0bf41d683c2801f4164007403992ea450200cca27144628d41c489ca802b032c507400f8c0617840078015041a070c9c185db0e1a00642678038802b003c062800f004e178430193df035224d438685d72706185c9e28d4107b61db40b387e52285003e119800e80271dc454940118bfa1612007c00f007e180c2f0801120221dac3b6870d0db2175c9c184c1271e150c81281e70026059c126810d1772029492180e30d06001c1ba855f01da37f402e824f002a194c6638cf102de356a071c10d01c60e2c35284b3031600c44e28dcf1379038e0868aca80270044301876b0e1a4e0c812876d0bc2175c7ce938f2022009c0078013007e034c109820d01e203a4071805d00ea11dc47180cd000633246618cc5187e32f46668cc700fa149c16181e30b361e82066c969043a253203ac1ef0d4a3152008c6030bc24f14008403b843a435a008c6030bc203340f583b9007e180c2f089010e1a4e0c80f80ef019e0b941ed811b0432042c30b89010e1a4e0c0e38703223206dc30191ef004e00fc02e9025031a17842eb938f0e16003c0098e0709ae3bbc00886d70d4e043c03a87a309660684006821b133e355469e8d47195a00ec40e410f80ba00c44b38e8f228225f2008c05d001600940868bb9002212cc087411b92021c349c190250bc2180c2eb938f0e161c0c8f78027001e00fc10493630056062c30b811b004a04342708bb90abe1a943e4800c82370edc26b80ec81df2404386811c8027004c5a280ef13d22402077c6030bc203363ef8616802703bc30185e10ed61db438682dd0bae150c009400f8c06178431e803f0c06003c480876d0e1a07ac9c1901f268a0334109811b023b31fc068411b8412009c06783db26c600ac2708c4d04760eda066c603001e47bc01f876d12021c349c1901f268a04345dc81eb271e0174066811b01d23b6c10c82e5038e003462684e100421a8403d411b807e180c007876d12021c349c191ef203e4d140869025021f00c44e3410b838a33ba066c0cf1f5e068c7b9400f8c0617842a1800f278a004e3018edb00261f4c9c1400f8476150c00c870d2706180c99686ed271e0b9c1748f9d0bc20334270861700561c349c1803f021a2ee430185e11dde042c8be8fc726c6082402e810d0c8a0eec007410b80560a9a066c027007e180c2f084d3189a071c1db91c922cd00fe30185e10c2e0334301820f0bc220b410182d71aea1db410b80d10dda1dac386938326c6) (ReplayFast.packedGroup 6 0x80c10b863902023ed404c83cd015e1aea04cc00f00b6009c0d88a1f013229fc527819302710266089931b152e2bc45758c750c36069a018c215042e003434f805b138e0264007820f0406059c32393450c723ed431286cb004e08ec06686bb0662414c06784df04ce00c204cd15d027d0036006823b042a026413694510d76003c09e40998e9e0854034805b001a18e41188d8b177209d4181809b0fe64e3c05f400d80b61d3c5dc80991f720bf4367938707a20f4c52e80e91afe059c757825f014206e400640a1a71e028204cc05b0e9e1a9c01383e50372026405686bb1a9202cc13a92f9008632bc122865901ae086c69f90b305dd02ce10f80b3016242cc52140ad813206e4013804b04c2054c65783f105f60c0c02d874f1772077c3a7805b1abe02fc3758cff02ce37946b881fb19f2166c00a40998372016c3a78bb901320fc413082030606059c6cf841f0c9d026e1018166813308540dc874f004e012402d86bb01ce0cb4400880d028a290c6fe8af5061602640438a1f075e3e341fa8acb11122e8204cc0270e9e016c03d8223043e09d42e78fb502da4be4648407b816208dc001405b813208ec04c807b189a0fbc04c80ef0136188c070807b0bd6189c007805b015a1b443b5902d1bba03043098e9e81df026438d81e0813701ec04c80ad0da2038404d805b0bc617ac013807d01ea265400781f100ca1c6c1208ec50c0e18240f382eb1b3e03041e8809d0a3a191c13e40e180b61afc04c8231013201ec02d86d1015a0a649a286ed0c1e062203dc05b01321c6c0078027013618e403d86cb0c4a0cc41c184dd1bc20a648de407b813601ec07a809900ca18e410a810303d501ee04d8639001e009c1d5867d041e01ea04dc05b0d7d01ee07a8055083201ec0a381cf06ce074c557407b80aa03d4032873b023e25d46d4405b81321cdc39a87210e1e003c013820f0406085c10a816500b61d5c3ac86cb0c8a192403280f500d21d1c468807b013603dc0a08f09008608c40f681b2813701a439a870d20a211c404d859101e2006a04dc027028205f42968cda80f7391c016802b08fe058a02dc2150e6e080c0b28217041e026408387350e421c2c387870d001e009c12081bb00f603bc0158267035e0454519885501c2026c018896712f6016c4ba40e1804e1cec32392a90b9a01a41988065023e0c740708d8e81df026408382410462085439b820302ca083c007873b004e07a43ed83a307de06cc08881290c8e03bc0348f2d00ca03d408f41298bd20904013812883d306ec04c8107048208c410a873704060594107870b001e009c22681410c9606cc13786ba837702641208231042a1cdc1018165041e1c2c387871b001e009c93880f7085e05040d983a3079a1eec0dd8dbb233e0a520d9c1b125fe00ba083c0990e6e1c2c386800f004e02b462683a3040608541f781b102ca041c2218433088e050497f91648313085c10185eb1942268405e410782ca1b4439d80270c96183c1058271201a09943a58141020d058e39d8188828f01541b389e0827f09c45a640cd84de2d32065d24b0ed502862a295028133083c31c8215019607a4007813f004e026437586ed0142051c286873b00aa0a6c5098aef14e226ec51d922d16d10286007813f03d2143401380a10196026437686eb08ee040427a8147133a03320a3c5eb0abe3b1c79c4099804e028428680cb03d2003c09f84770202051c1d684f50d9e3abc0a0899d019a458c1a180991b4a07c46848eff005d033639d8027019a07ac34187c11706511c53c879c828f009c050850d019607a409f800f03e60fac0d981630e7a2acc013805515de29c44dd8bad0c6225d40a38ce083e7143401380a1019604fc39d811b1aea1da43868811019a05044ce8cca819718e40f4850d00ca032a0f4c707001e07a40f6ca570d761afc17d870f261e481c3dd41e98e0e003c01386bf0e1e4c3c3dd885505220dc40d740cb804e03d406581ea829f14f4777413f829e18e4286813f03de2e5439d85a91cd9053e31c850d004e032a09fc13f029e1d540f0414f845204fe31a813f001e07b437281e907460f346ac8e290c12053a0f4c00f0a1a07b437280650c6a1cd40f481f11d4e284c5d18aef1762343c51d41ed8a1a1cd4007802721a61da42fa83b9079a015420c8a1317462bbc78f8b9483d7009c39d82df11a2391c0c441e987561cec35241e7804e13742734189831201520f2c7290841078e206876683c3085419941df883e11d2084c8d1010325e4884407f82121ce40ef81e1053a1c6c31183190e2e0f6403f8081001e18a40f182948213188c08481df0e361ce418c87170ae613520f1c73907b244f20f0c23b03be072448b41df82a2008c4688e47024a3a6c1d5914083bb3a6c8a040238c72016409282df06be008c37a8c94829f06bc8d0814e80fb1c6c1e2403d80fa00f20edc07d221500961da86cf0bda0f2c8be8f890e0a1d9c01281d98c0e1cca0e9c1191cc20caa0e8d09d23d904060808bab0d46006a0e3c033191904060e280271506006c0e781c7074607442868abb17462e441078a1123d22024405886911b640c45bf81010fb60b7c36580f483a307240e3c639004e2a0c0e7850d038e2e8a0e7c12506ce2aea0e3cb9115da009c5418e9b1016236c4048869038e0b7c080809b218e)) (q (ReplayFast.packedGroup 6 0x2601b8009019a01fc03d8125180609940928c1b00aa2c9c10f80b1053a02b405e82af18222f74163868081631c6438d8bb50ea61c743a8871f26ea02c4609851f0aed02f613b871f0e321c6c024812507720f6482f8af4815b09940928c1b0e3201545dc8c430e3e1c6c02487190e362ed430d81250eaa48dc57a8e9b100207945d0407b843e002405e4037801201fc3aa87190e3e099410f8bc9024a31743a0400980f60374132807f019a510401b829d01ae01ec61880e5187219cc615944901b6193438f8c1b00be01c43c2878710761e4c9d488bd185a0fdc004942f015a2f7a072c71f05920bc43fd8789164e01c402f8c1a806f094c06b807b019a1d4c38d87550e321c743a8871f01de03c43338673186230e41648529164e4dd40588237183600dc6128bdf0a3e1dbc3368eb109e21a3c02b80e481e30334129807b0e361c7c132937501b503be03d80dd84ca2f5206dd4490972006a06bc07b019a01fc6078c0b178e199c60384850d3a006a03dc07f00f62f1c0668c0b093a006c38c871f04ae300c06b80930e8211ac10881fe81af0334341807f00f62f1c605849d003612e4603852501ba193438f8c0300be0d4c03883f700120ff43c38c090f2650bc5ed80ad8e361c7438f825326ea522414e84e9011901ee03d82c90c9a035c06680ad08ee036c60b80ef183a227c453867310761e3c60a8dc3001222f203dc64d01ae0334056847701b6094c38f807f28821c6c60b80ef1146229c3fd878f05e2370c5ec829d006a01ea077c4770c9a1c74015869081b71c6c38c871f00be19b46408057067e1e32056c71b0e3a006c056848b093a309c06d8c2081af033438d871d17a2035c00d80ad09062f2c5e680db80a23aca06bcbd30d0603343a987190e3a12f423585611d8e084c12b80d0819b1d4c38186131d89032638d871d09423aca05ec7030ebd02e66138489185d02be38c871d01261d2c60c40ad892e123c5e84099891a2f4a03fc0970ea61c0c03f91b0812f024c38c871d0ac23062049c71f00be1c6c38c80f9138d022638c871f1446487c516407f8e060b6c7b240558e3a00aa01cc3a900aa3aa417f8239007101561d48093012e00e60cb819f03360222015c02b041200ac01380390046055407a88d1015a016c4b588631c72374408b9108807300ac01c80b3004b07f41068167004900e603f80b3001e016c0088027015e1bdc02a80990e361b2c115813d09ee1a2401c40998132016c03f80b921ad02be03f8099015e02e602d873b004e01543a0911d03aa1dc45748aff2402420405c40af805601fc0598411003101fe015802311a221f403f91c3075248e42fa818d015a171c711856d16f502b6007805b038901fe02d802700fe4422050c02311a2391c09281dc80ff016c39d810f014201fc00786f700b6008c467802b02aa1dc48d588d5078d028602d80270046234402c8125010102561c6893880df009c3a0402b804e016c39d874102a2016c015802311a2391c196806f023225aa037c05b220500ae04c802700b6003c39d802a80d718ec73986d516ee003c35b8ca1012a3e8405e4011804e1cbc008810a8073473c5748367007100663b8805b163d004600c801100b6009c39b873521ae1dc457480571f0a2c8a00cc01100b602bc050800f004e1cbc39b87210e061b2c03792e9015a450400c8a5f0e8216040358974815b004402d835e80df004402d80a1001e009c39787370057440c3b8835f15d204643a0908516350066435880b23d22ba2008c72f001e02bc06486cb242e02840138703047600445cd813d08264ba405686ff0b0e21ac40587410659004605780c90e5e1cd40088815003209c4323800d004e1d043a1401981920044397823b001e02bc36592170142009c39b870b0e062d347fe841306624ba40568e0d23d6287c08c80030e820064266808706350046064870b00560324057872f001e485c0508735004e205403789c70e96017c08b8011065a104c404813f10d238e415a810080df02bc1bb872f1742032405787f309821c2c81b872f0e6a2ee4050800f00de0b8410a876d0bea0332037c0af019201bc3f940cd819a1d8428c40cd90de21f47b38baa8193036c39787351772028439b80ef03de3704003845901ae03242258e111afa219c82b815d112e362469a91230caa033206bc0db0e5e1cd45dc80ef03de001c6e080af014217ac36685f301ad03be077800f0e5e485c39a8bb90e6e2ed430d8abc81df003c23b810101b61cbc90b87351772028439b8721036a009c02f91850b4e218456580e190da20341849461029a0d2432b85a081b71cbc5d040d78b464a2a066cac101b62e5a057c737015e02ce02d810c815f028400780270e5e1cdc39a8bb9242e2eec0858acb17421884901880110c246144e3821523da2caa056c37f00390286397809f971e026602d896a80571b44939401d842a0f341d1800f041e085c00e92470ed22a040bb401d841e372c02d800f001a0f340e48217138e4c3c013870d0e1e21541e081af003a00ac04f84e5013225a404880a1034a08ec11a845306a229bc5558b63256e2d7a050c05b004e162405380150b4e4adc0828aab010e278a04cc00f052d00361d58dcb004e003402f805b036900c61468cfa801b003402d8031042a372c5dc86a508ee016c4e3800f041e) (q (ReplayFast.packedGroup 6 0x87402c802311a2224c8c1864080cb009c0328687004623444498e4701d902a6012821c80af075401188d100b219fc0a8401980b6015c3b88018810345c40194057804e015a00cc34b00322b3c1858e9b0bfe202c59188db004600d43434019805602041d480ef0c6e009c05780eb015200646e880f122121cec02e867f192a08ba078c637032240cc3ee891081031cec077805d0c6e087402c802311a2009c04040ef804e082410e802311a201640928637010103b6338813681d748dc1ec857b1c32039635a87cc81bf168c00d4067864a082403340dd801e4c6c01940db98ea021c40381bf0fe206341518277079a3b5206bc6d7015d035636a85eb00a903362c58cf4819305ec25b801a817b18240ec40bb874e2a0205cc00f0065000600084dc816700047e740b180022e7a057c001079502b60008e1c813300041f9409780023692049c0010fc10236000888a811700041f64089800219aa03fc0011bdd01ee0008e8280ef00049744073800240aa038c00121e5018e00090d480ab00046f8404780021c5a022c04500aa03ac2f78547008e018c013862c80c7018c10783870d55019e07c806680db00043ae406780be271a031c001086e03ac0cc8b9f08d20e9c737405580120662028c02700bd011636a86cd065d010e00c82310032011402183e928a2011600c802700aa018c0288241008901461338114808b006403680b30c4a1b2c02280511ff20612028c5e904423fda022c00100aa018c00c80270166189402886c1277e2b7480686cb0036191c02280670af101b62f1801880cf11b4337853f0fe5018e00c81a90482006202ac01900aa10d42248cbf0462006202ad1890031014600c802b0462090439d83e900b6017200cc771004e006c02d801924b20874345873b041201742d981090e8d012e0008dae808b19d46228487093e3142019cdcb006500de00086da806b0ab42e1403397561dc458d805b175500c600080fa805b107437d86c4801341ec3198029003e1b341008213048e059c01880d0800300040048079012d002600480af0e321c7c005c2150e81002600480cd182d002600d80090902123460a941d1825002600580010e361c143818719001200b461a800704c619e2016c2710001002600080790011002e38e802b0066024c10480350e321c7c019871d0126085436e800100ee01cc00d81250e36002c1688eb3290a061c1b185a317d630a45f880d50b360cec6198b19183d002e01a87190e3e00cc38e8093042a1b7400d800b003600046f6802c806b00cc0498079000100ce000871b0e3a00cc60b8035003600dc24784831826507c60a4037806a006c0198c170e361c6460d86a50cc230542408c18806b000401a8271183500d603f803300021d4c38187090eaa1c643a88ec71832185c0748efb163205dc1fa8c1101760b9c1ac83bb00ca01e43739416806700040198c190abe14f438c871d01da1582019c00104e2000400d8c1b0066304c02280c9182a121c60c40339836006c2498c18805b308c5f285a31489002e38d87190e3a1c7c0d0400981263062000c7190e3e042c03f80cd00025104016801b0066002438d82750d061a7401a874100160b1401b816900e21e343fe82f305e20a743b88bb5177202c430d821b03a2531a01bc7530eaa1c743a8803700a205fa01bc71b0e3a1c7c026814302820fac0e5829d038e2f7201ac07f2882006c3a987550ea21c7c1f2803700160b1417987fb0f122f64036807117ba00d40b4806302fd00de38c871f02161c6c38e8125012619b414d850d040e04ec184906702bd0006004871b0e061c2438c871f178600045df804b03062f245e0835d006d01460159406806f1d0419e829a800300045e587190e3a2f4c2bf809e800300cc0288037177a01540048bc3058a03345e880df005a1c6c38e82f10ffe217c033822d000213a42768eeb1c4e2f3a000c75500fe1d4401b802d019a2f4401980df177a014402a800917860b1417887f90f261ffc42f8067057e4d7c0468c7d0a4600045eb8bcf0c9a3e72033c71f0e361c7477284e90aad015638d829d053e19645e24037809601540668bd1285e2f3c2918051006600245e182c5005a01fc3aa87190ea21c7c5e48037055e4d7c3a084e9040e04bc1fa4037824a00dc044405580a21c6438f829d009602b45e4404b81262f22016c4770e361c74016804b179603345e8920d07fe2f342408bd280970334016809917a100b6066802d009650e4617404b819a00b423b941d017100b6004871d0922121424e802d17fe2fec70f8bfc805b121424d849108ee00cc066871b0e322c9c352864d18461d4c38d871d0ea21c7c22582d1241a014470f802d0802012c60a851b00ce0abc02f8e3f18022f9c7408e5f1d1900ce03f8c0300660824049403380aa033403f8c0b178e00245fb9441006601ec3c287b30e3a1c7c05e804d2286401407e8bf31e822fba02ac07f17c2022c02a82090e3a1c7c38c86fe817b01fc601408b80fe024c601403380f61e1c3c9807f00662f840bc8c0c806705a403f871b0e3a1c7c8d98141036e02f45ed80331a72022c60284e9158d02f60b4871d0e3e072c0a0407b80fe1c7c03d807100be300a03dc07f09363032004c0cd0012305c092807a8113024c38d87190e3e0b2c2e58088815b1d0401bc2072335) (ReplayFast.packedGroup 6 0x9c0a8805f003e06dc001805b009202a4395909700ca20042b780e1285601a2001cdcb0006021c0804003836e007c6e582fd0c7201c400a802702a2017c001938120760282038c02702a2017c05380f50212000c0a686e280d301cc00c402f9b960c0c17e8151004e02b40348071014603ec059802f013217a40488143010e4adc31c8104805f01c46e58151015a0bf418180a305f6009c02f801f005e029c31c85e9000603d404586c1270232a412f8340816702b46e58027021200566e58639023a0bf46e582ed02a2005408180db021901fe04380ec802b02e40c78015037d01ce8c8817c80e317ac04c4069804e0bf46e580ad0172054402f801f00b62724038804d00d101c66e5802705fa016c0a8805f015a007c4e480b90606028c02485e900c601a698d80ea8093372c013805b02a2017c00f86390152425c4048869139203c404890b1002900be17e8dcb004e02b4053809080531d2401140218a8205e200fc20f042a372c013813680171a0c00587310051002e014800b003e008421f8445275600bc2f48683229a40bc386814f0ced002e005843d086a08c48af802f8d0603a2005c00b09f600a492188bf0d064fba005c00b17ea00a2005c0290d06009c02493991e4a22fc7508add23a2002c0388029003202d4011861d0d0647440508101004e042c08f80b90e6a4794951400b804e042c02488bf1e4a2b74080844f003217a42a6841301de01cc005889510a213e407d8209005d002e0138683001601a2039c6830052012445f93991d4247447928add004e01c619180b2805f1a0c034810b0052104c03980a1061247540174049804e042c00c80290d06104c218850b017e01fc03480dd009218ac01191d523fe0c2c09b807101b1012687080a10612012206ec68300d2158c2ad825324a6037406c804d01e649ba06ec02700320c2c8ea8583004501fe013810b086217a4341841322be40bc1298a1d0222162c03f80a10612412c8a28022817f10c42f480290d0602fc8af902f04a61cd491f40bf8d0601a42858027003200a4018810b082603641858049a28a4754011402fa7de008a014c41302c210f40148dcb028a0064013810b005e3fec083402f842a009c00c810b028a1a0c03480e7065a426c7a7402982de18e43418161087a12bc21f842d02de446c0138049008a37f409285650aba17a46dc802901f602fc56e8827005e3fdc07380ff01ba10141ea921d01de09dc0438ef681bb03ec06e80d8817f1a0c88d8145024a094405f8275045a03ca014cc73197e094410480290aca15745bb8737050a29ca0b7cdcb014105866e58683000e03a422481a881d301a43d1801b01d2315c0c293ab1ab503a603487a3003605fc0c193ab18a1006e03480e90f46316c6b6801b2756357a074c0691ad203a462d81811ad903a60748956825b01140c380570ae6058409684ad096648c4788815100a205bc0e18c930c2605d433181731ad61704688417599be170467b416f9ac6314c0b98c9319e5058629b891a825b07f409681870aea05840b4c20902a105860b4805102c2333c67c816f1ad904b60c3857300ae011409681c31926054403481750aba184c48d8d710b8235920c3c5f120523f2c0a8805107c2324c67c900d1ada12bc0b98c5a8003000448d401b8912006a0c2c48b0035060e243801a8303126c00d417f893e006a0bec5ab003505ee22c801a82f316fc27140338c1a00ca0bbc1a3006505c62f3803282db1784019402b885600aa0a4c0450291033620180cc82c71cd4204415f874e1f6a0aec23b0031029674d8807100222bc40b830b0149054e1858309017504ae396812a8113022402792ab008d01e67f080790d3a032479d81710042466a01bc637041200dc0338151222e043a04bc6d5012d003e00780330ada009c0858741028e03ec82e8389021e0f64050401980322ed2053c019014d054600c89c6802b006400a4091803202420a3c0190dfd051600c8bb882870064188413f8032419a09ec0190aed04ee00c83ba8273006473b413780320922097c01925a904a600c8dda824f006449d411f80322e8208ec0191571043600c8aea8213006453f410780322caa082c0191555040e00c8b62820300645b940fd803227fa07dc019143d03e600c8a6281ef006452940f58032293a078c019146903be00c8a4281db006457040eb803228a206cc01915e902ee00c8a96815f006457340a98032289a050c0191595022600c89f280cb006451c405b8032288a02cc01913b1013e00c8a0e808f00644f1404398ea044c712403b80320a2c91d8bb480570f643e68b77001e0c6439b9107017603646ce80892059008e5dd80198032008c01d8319005608c412083d90e6e2b741ad80470c4a189c6eb93670ba61d6c027403b80b600ac0218f3f0219006600c805b00560164021810d1e7e00ea02cc05b004e028202bc5710065006601580190086016c01380230462090456e805700b20194050c0a12211019618c804680b300ac00c87370085015e015823b004e0894093402380b6008a00cc05b0032435c8c8802a809b17ac0314023a1ae006600c8023024a02a434340238032015c01580af01da016401188d111261904209806501d62b740268b3e81db00ac057805700321a1c08e821c81d7401c0c540af80ca006401581810056)))) (q (q (ReplayFast.packedGroup 6 0x42c00587411bea200405c856f0e524cd41be8015001a203408386a102f608240a8801d116e028200ec3d70186002c013810b0e8237d4400886d0bda05440be906f0bea1f3a00dc6cb0266058a000c11f002a03bc05c856f0016009c085830b02020064033832d032a201c4058023115e197c0a280010069005605c856f0016009c085830b020200543a08013004a11e40118019098a187400d8df5100e20044578e2f0efa4a9c8458721249d006e00a8013004a008c23c80190c3a041c05c856f0016009c085830b022208241068151022e04ac04f80a10d6e05140738729082a396a009c0270e8202e42b781010016042c185837d01f6063c98d8111026e051c61e85e904021c3476285f51c4638cc44083b9027622bc3e682130071000600f80b906fa009c39a86e50c7624e431593eb07721b8413b80010d910036365862501722d34198814b019e181c3758f72801702e406c801301f600fc005811f001a1144050802901b2004c07d803f00161144050801d0202008c26281fd0036047c0138741041246440a88165029a33cc02191bf004233c4869804e8053027c95b81688027004c092800b01de04040438027021600a40e087d1100a0cb2014c027021606dc0158136801b003401d4013801a009c00980a1004e00343a0800d0202002c0078151005200ae0db80d90222046404f85e9187a080438687151e663b1401580c107b602f41d0402b8bd230f438691b08053425c40487d50382021c11e400f86120144089811f23ee00a40a6809f003246440be834c801b007406c400b801a002c00a810e801700740058023001e011c015802702160e9c08f80b90fb615bc36980190c3a016605081070e5a439a023c00f004e042c1d3800b00460444023810101721f6c26286d30032187408f856f014204dc184872d225209dc61e82010e2a37ca023c00b0055003e05c800b00460404262809f0ada016402d88b100be1b64007887f10ca011a02fc4c5254e057202dc00b00b2040404f856d10d2011a02cc027028d003e0088767025e49e2006c29d004e1b3c006810b074e067402c800f00d90166367815e801b043c10a800c809f05ec0a24015842a0052026c10b23be0282024c729236900d61be80b9006a421c011403f8822006a007c011004e00fc00c85ed01f6027c3a080ef027a05b4062810f001e06aa01fc23b0076009c31285ed0bd2004403e91eb020203ec09f8ee901dd00ee0138013802603e201cc6d9212a059c0a2908f0045006e01380770066006c00c800b075202e406b800300720284080810b0e82041c9008309100e200440587f11c5e203408f80e30ade1cb47ee865f0c3e05140ac8735127218ec2fa81f911de0ee406885c5068a034c26181db02ae0a8201cc4bb07b20392019c00b0d9a00ea00dc0ef0017023400583a9247205dc0c6873707b200fc00c80390c3a01348e1400b8066002c1ed804e80170824024803f0bda31bc2f6920f001604b400d8dc11d8901262f680111d8900ce019808d003900ce0468049050600cc3b6804f8c0e2cba019c04904ee00fc00c80390c3a009c08586d90d5a22b4019818d02ee013c37c856f023d013e08292a5020500ce01f80190072187402482770db21ab4456880505061a9c013810b07520e6c183870f0ed640b42fa804f02e200cc0369095056608140eb805d2359013e30e81012532047a024c03f003200e430e83a9073a0e640c681770e1e0124860876b009b1da42fa86d90b920402024c3a907321c3c1ce819b01960bda01cc0390045010e2a18178807f0ea42334003842a000c6e590cb0142009c6e58003041e00fc08580b902a2017c00f909710121f540218e4b01b1010e92b818d008500360018015041e003408d82171afe026c3b6403f9b9603ea00ac03f1b96005201fc0271b96054402f803f09d2013401f84e91b9601240018151003e016400e804e80b320243ea8e4b23ea0202027c5e9004e042c02f801f1f72096405d810d0052006201fcdcb075a007c01f88090faa02e404b801d1c9603b201fc0271b96042c0a8805f003e37d484b803f009d01266e580030092054201fc031007e0412027c0d501d90136013805b02150126013810b075a017c00f80b9012e3ee400e801100c61dac40088090772205c434843b01da02bc2b680478d8a0572014c0b90ade0c2484b872d10022034a15877d1c6e051430e80288007000c0138dcb02a2017c10780490bd6011c9c38227042e184c0268e9f098217d4013801f017218e4027806300b2042407b818f011d018e0a98328809f20044048e2f0faa36540868e4b009d011e001820f1b960544013805f003e0ee405c86bb079e042c0a980470651018617a80c88093085c02440479002203440b80471c6e043421d804e808f011c21d80ba80b7007402d40499b96009c0a8805f0006021410785f5004e007c9c38eed044e018c085804900b620044048e2f0faa018407e80b9001a013c845802280c3018472580b880c301fc075405b803e37d484b86390175012607d80d926320702017c15100be05043a6400380060c0c31d8d7f016e11ba001c2fb004e372c0a8805f005e000c36886cd00c2367c65083f11f4e107c38680110292011403a400386060bf4001820f0145000e6e58003002b083c07d40038c7202e46e5814505fa) (q (ReplayFast.packedGroup 4 0x2e041800b042a020c009829d013e000400886d50019004e00980fb013e01bc041813f003e008c000800b017215b498d811f0036036400e8058803f01bc04f8013064a04fc0108019065a201c404889710d200b4080800b017202c408f92f31c720edc06f8413003d0086009813f00de0cb44048869002604fc04f8001017210e471c80df023d007e00085eb0abe00c403c8616803b4fc40ad401b8dfa18743108019028a42b406f8d78802b00cc03b401380760824005400d804e17ac02a809701721d0409c80c50251002e08f81510022002c009800d022e027a009c0010bd63b12006c0270ac200341068001009602e4097815100a200442fa8607017a014c09a8ccb039a072c1348237134e18fc054400d804e25b4017400b801a00042af820f0016006401b809e801b0544013896d013e01442fe918480171b4403d8ba68003047c00080030025000608f801501de02e4013810b0202002c000801f0412041c3a08151001a008c0aa80a1116e203c72391ec801b045c04f801f020e044408f856f0616049c262827b007a01040248019014205148c8811509a90006001811f002a03bc05c800b004e042c18581010e8237d44038801115e38bc40b80010046131413d908b25be32e435740018002047c00a800b06fa003400d8145004e) (ReplayFast.packedGroup 3 0x5f46c7400d823e00240d68019004618740018151004e000400a80b90ade042c044811300b10026000800b0bde024c000800b0012006400687350016000402280070e6e1c3401385ef0046163c2c681110826433c44d880b0099003600580010012002c0068001002a17bc00993c7088a084c76280bd0021004e005800d0e2a000400a80450262033400b82011e660e6c00983db2005004e2b980450bde030c04e816b00263d5403040178ae6015c3ac80ab002e004e2a181e2802315cc2f7821304023b14799860712161a62006c001002a002c2f7858f018e20ac09180b9042608047628c37276202f4303890b0741))) (q (ReplayFast.packedGroup 2 0x19949424005804e000c0048019000a0034011805d0e6a043c08580a501dd0036013810b000a000c02e8151000202e404b81390226003c035931b017500160008003055a0484002400980020034366800927f6025405840098012009c0008015001601142f781450d4a001c0de811f02a2002c000804502f6) (q (ReplayFast.packedGroup 1 0x400585e3000600240878083001600040228005000e0514013801900061d043b24005800a000400580450bde084c063863b04021cd484a902f01a2) (ReplayFast.packedGroup 0 0x1b96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35882 : (runProg 6 (evenMask 217) (s35882,get4 s35882 0) p35882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h56 h64 h69 h80 h82 h84 h92 h107 h108 h112 h120 h127
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u112 (R u80 Z791 80) 112),Z5015,(R u112 (R u80 Z791 80) 112),(R u112 (R u80 Z791 80) 112)⟩,⟨(R u65 Z1692 65),Z6466,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u112 Z2429 112)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3738,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z5393,Z1049,Z1049⟩,⟨Z1823,Z6894,Z1823,Z1823⟩,Z2665⟩,⟨⟨(R u65 Z421 65),Z4306,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z5606,Z1222,Z1222⟩,⟨Z1954,(R Z7274 u108 108),Z1954,Z1954⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z572 u16 16),Z4828,(R Z572 u16 16),(R Z572 u16 16)⟩,⟨Z1461,Z5766,Z1461,Z1461⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7808 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z5205 u56 56) u120 120),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1732,Z6610,Z1732,Z1732⟩,(R u57 Z2518 57)⟩,⟨⟨(R Z296 u69 69),Z3794,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R Z5440 u56 56) u120 120),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z1845,Z6965,Z1845,Z1845⟩,(R u84 Z2708 84)⟩,⟨⟨Z469,(R (R Z4579 u56 56) u120 120),Z469,Z469⟩,⟨(R u121 Z1280 121),Z5641,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1977,(R Z7589 u92 92),Z1977,Z1977⟩,Z3018⟩,⟨⟨Z632,Z4864,Z632,Z632⟩,⟨(R Z1499 u125 125),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2213,Z3385⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 (R u82 Z906 82) 84),Z5308,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1754,(R Z6744 u108 108),Z1754,Z1754⟩,(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,⟨⟨(R u71 Z321 71),Z3833,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,Z5497,Z1129,Z1129⟩,⟨Z1871,(R Z7097 u92 92),Z1871,Z1871⟩,(R Z2766 u125 125)⟩,⟨⟨Z489,Z4735,Z489,Z489⟩,⟨Z1358,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1358,Z1358⟩,⟨(R u71 Z2018 71),Z7665,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u64 Z3089 64)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4896,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1574,Z5962,Z1574,Z1574⟩,Z2310,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z5349 u56 56) u120 120),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1789,(R Z6859 u108 108),Z1789,Z1789⟩,Z2645⟩,⟨⟨(R u71 Z361 71),Z3875,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z5540,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1920 u69 69),(R Z7184 u108 108),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨(R Z541 u107 107),(R Z4790 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1393,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1393,Z1393⟩,⟨Z2069,(R Z7753 u92 92),Z2069,Z2069⟩,(R u127 Z3255 127)⟩,⟨⟨(R u7 Z722 7),(R (R Z4963 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1598 127),Z6126,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u126 (R u112 Z2377 112) 126),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3569,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 (R u80 Z797 80) 112),(R Z5023 u107 107),(R u112 (R u80 Z797 80) 112),(R u112 (R u80 Z797 80) 112)⟩,⟨(R u65 Z1700 65),Z6510,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u127 (R u112 Z2437 112) 127)⟩,⟨⟨Z268,Z3754,Z268,Z268⟩,⟨Z1058,Z5406,Z1058,Z1058⟩,⟨Z1827,Z6898,Z1827,Z1827⟩,Z2674⟩,⟨⟨(R u65 Z428 65),(R (R Z4359 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5613,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1960,(R Z7289 u108 108),Z1960,Z1960⟩,(R u121 Z2953 121)⟩,⟨⟨(R u80 Z583 80),Z4836,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5781,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7817,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3610,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z5233,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1738,(R Z6638 u108 108),Z1738,Z1738⟩,(R u121 Z2542 121)⟩,⟨⟨(R u7 Z304 7),Z3801,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R (R Z5461 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1851,(R Z6992 u92 92),Z1851,Z1851⟩,Z2735⟩,⟨⟨Z476,(R (R Z4639 u56 56) u120 120),Z476,Z476⟩,⟨(R (R Z1311 u30 30) u58 58),Z5648,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u7 Z1987 7),(R (R Z7593 u92 92) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z641,(R Z4870 u107 107),Z641,Z641⟩,⟨(R u126 Z1536 126),Z5833,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2250,Z3412⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3663,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z938 u20 20),Z5321,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1758,(R Z6775 u108 108),Z1758,Z1758⟩,(R u82 Z2605 82)⟩,⟨⟨(R u71 Z329 71),Z3840,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5504,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1894,(R Z7132 u92 92),Z1894,Z1894⟩,(R Z2771 u125 125)⟩,⟨⟨Z493,Z4741,Z493,Z493⟩,⟨Z1365,(R (R Z5684 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u71 Z2023 71),(R Z7695 u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨Z683,(R (R Z4934 u56 56) u120 120),Z683,Z683⟩,⟨Z1581,(R Z5990 u92 92),Z1581,Z1581⟩,(R (R Z2319 u46 46) u61 61),Z3445⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3713,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1003 84),Z5357,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1794,Z6867,Z1794,Z1794⟩,Z2651⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4002,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1175 71),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1924,Z7225,Z1924,Z1924⟩,Z2864⟩,⟨⟨Z546,Z4797,Z546,Z546⟩,⟨Z1400,(R (R Z5740 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2083,(R Z7761 u92 92),Z2083,Z2083⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4979,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u64 Z1613 64),Z6150,(R u64 Z1613 64),(R u64 Z1613 64)⟩,(R u126 (R u112 Z2386 112) 126),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z801 80),(R (R Z5033 u56 56) u120 120),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1706,(R Z6534 u92 92),Z1706,Z1706⟩,(R u112 (R u80 Z2484 80) 112)⟩,⟨⟨Z286,Z3775,Z286,Z286⟩,⟨Z1067,Z5413,Z1067,Z1067⟩,⟨Z1831,(R Z6907 u92 92),Z1831,Z1831⟩,(R (R Z2691 u20 20) u56 56)⟩,⟨⟨Z440,Z4422,Z440,Z440⟩,⟨(R u121 Z1265 121),(R Z5619 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1968,(R (R Z7358 u92 92) u108 108),Z1968,Z1968⟩,(R u121 Z2961 121)⟩,⟨⟨Z615,Z4847,Z615,Z615⟩,⟨Z1484,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1484,Z1484⟩,⟨Z2187,(R Z7838 u108 108),Z2187,Z2187⟩,Z3372⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨(R u84 (R u82 Z894 82) 84),Z5256,(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1743,Z6682,Z1743,Z1743⟩,(R u121 Z2550 121)⟩,⟨⟨(R u7 Z309 7),Z3808,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u82 Z1109 82),Z5471,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1860,Z7002,Z1860,Z1860⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z481,(R (R Z4699 u56 56) u120 120),Z481,Z481⟩,⟨(R u82 Z1322 82),(R (R Z5660 u56 56) u120 120),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u7 Z1995 7),(R Z7601 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z649 u69 69),(R Z4874 u107 107),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u126 Z1544 126),(R (R Z5857 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2258,Z3420⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3674,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 Z945 84),(R (R Z5337 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1762,(R Z6841 u92 92),Z1762,Z1762⟩,Z2620⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3859,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1146 7),Z5519,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1900,Z7146,Z1900,Z1900⟩,(R u126 Z2815 126)⟩,⟨⟨Z512,(R (R Z4748 u56 56) u120 120),Z512,Z512⟩,⟨Z1385,Z5696,Z1385,Z1385⟩,⟨(R Z2053 u56 56),(R Z7739 u92 92),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u80 Z692 80),(R Z4943 u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u127 Z1588 127),Z6010,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2332,Z3454⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3719,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z5373 u107 107),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R Z1815 u107 107),Z6884,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2657⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4111 u56 56) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5575,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1937,(R Z7250 u92 92),Z1937,Z1937⟩,(R u127 Z2869 127)⟩,⟨⟨Z554,Z4807,Z554,Z554⟩,⟨Z1407,Z5748,Z1407,Z1407⟩,⟨(R u121 Z2115 121),(R Z7766 u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z745 71),(R (R Z4988 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1640 80),(R Z6218 u108 108),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u126 Z2393 126),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z805 80),Z5049,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1724,(R (R Z6554 u92 92) u108 108),Z1724,Z1724⟩,Z2507⟩,⟨⟨Z292,Z3782,Z292,Z292⟩,⟨(R Z1074 u69 69),Z5433,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1835,Z6925,Z1835,Z1835⟩,Z2700⟩,⟨⟨Z459,(R (R Z4502 u56 56) u120 120),Z459,Z459⟩,⟨(R u121 Z1274 121),Z5628,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1973,(R Z7393 u108 108),Z1973,Z1973⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z626,(R Z4859 u107 107),Z626,Z626⟩,⟨(R Z1495 u125 125),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2198,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 (R u82 Z902 82) 84),(R Z5283 u107 107),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1750,Z6710,Z1750,Z1750⟩,Z2563⟩,⟨⟨(R u7 Z316 7),Z3823,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,(R Z5479 u107 107),Z1118,Z1118⟩,⟨Z1867,(R Z7023 u108 108),Z1867,Z1867⟩,Z2757⟩,⟨⟨Z485,Z4714,Z485,Z485⟩,⟨Z1346,Z5666,Z1346,Z1346⟩,⟨(R u71 Z2010 71),Z7637,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z657,Z4890,Z657,Z657⟩,⟨Z1553,(R (R Z5866 u56 56) u120 120),Z1553,Z1553⟩,Z2266,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),(R Z5343 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1773,(R Z6845 u92 92),Z1773,Z1773⟩,Z2630⟩,⟨⟨(R u7 Z338 7),Z3863,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z5527,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1909,(R Z7163 u108 108),Z1909,Z1909⟩,Z2825⟩,⟨⟨Z519,Z4784,Z519,Z519⟩,⟨(R Z1389 u92 92),Z5703,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2057,(R Z7749 u92 92),Z2057,Z2057⟩,(R u126 Z3208 126)⟩,⟨⟨Z705,Z4950,Z705,Z705⟩,⟨(R u127 Z1592 127),Z6030,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R Z2344 u125 125),Z3500⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3732,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1030,Z5380,Z1030,Z1030⟩,⟨Z1819,Z6890,Z1819,Z1819⟩,Z2661⟩,⟨⟨(R u1 Z392 1),Z4254,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R Z5589 u107 107),Z1210,Z1210⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7255 u92 92),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2941 57)⟩,⟨⟨Z561,(R Z4817 u107 107),Z561,Z561⟩,⟨(R Z1418 u20 20),(R Z5756 u107 107),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u121 Z2128 121),Z7798,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3323⟩,⟨⟨(R u71 Z751 71),(R (R Z4999 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R Z6410 u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2423 u48 48),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u112 (R u80 Z794 80) 112),Z5016,(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨(R u65 Z1694 65),(R Z6494 u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u127 (R u112 Z2430 112) 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3739,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R (R Z5394 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1824,Z6895,Z1824,Z1824⟩,Z2666⟩,⟨⟨(R u65 Z422 65),Z4318,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),(R Z5608 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1955,(R Z7279 u108 108),Z1955,Z1955⟩,(R u121 Z2949 121)⟩,⟨⟨(R u80 Z573 80),(R Z4829 u107 107),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1464,(R (R Z5776 u56 56) u120 120),Z1464,Z1464⟩,⟨(R (R Z2159 u46 46) u58 58),Z7810,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3606,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5206,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1734,(R Z6614 u108 108),Z1734,Z1734⟩,(R u121 Z2535 121)⟩,⟨⟨(R Z297 u69 69),Z3795,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5441,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1847,Z6976,Z1847,Z1847⟩,(R u84 Z2712 84)⟩,⟨⟨Z470,Z4582,Z470,Z470⟩,⟨Z1282,(R (R Z5644 u56 56) u120 120),Z1282,Z1282⟩,⟨(R u7 Z1981 7),(R Z7590 u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z635,(R (R Z4865 u56 56) u120 120),Z635,Z635⟩,⟨(R u126 Z1530 126),(R (R Z5825 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2244,Z3386⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3649,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z910 82),(R (R Z5310 u56 56) u120 120),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1755,(R Z6754 u92 92),Z1755,Z1755⟩,(R u82 Z2596 82)⟩,⟨⟨(R u71 Z322 71),Z3835,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z5500 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1873,(R Z7108 u92 92),Z1873,Z1873⟩,(R Z2767 u125 125)⟩,⟨⟨Z490,Z4736,Z490,Z490⟩,⟨Z1359,(R Z5678 u107 107),Z1359,Z1359⟩,⟨(R u71 Z2019 71),(R Z7683 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u64 Z3090 64)⟩,⟨⟨(R u80 Z679 80),(R (R Z4898 u56 56) u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1578 u63 63),Z5978,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2313,Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 (R u82 Z999 82) 84),Z5350,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1790,Z6861,Z1790,Z1790⟩,Z2646⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3881,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1171 71),(R Z5542 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1921 u69 69),Z7186,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R Z2851 u63 63)⟩,⟨⟨(R Z543 u107 107),Z4793,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1395,(R Z5723 u107 107),Z1395,Z1395⟩,⟨(R u112 Z2071 112),(R (R Z7755 u92 92) u108 108),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u7 Z723 7),Z4964,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1600,(R Z6130 u92 92),Z1600,Z1600⟩,(R u126 Z2380 126),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z798 80),(R Z5025 u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1701 65),Z6514,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u127 Z2441 127)⟩,⟨⟨Z269,Z3756,Z269,Z269⟩,⟨Z1060,(R (R Z5409 u56 56) u120 120),Z1060,Z1060⟩,⟨Z1828,Z6899,Z1828,Z1828⟩,Z2680⟩,⟨⟨(R u65 Z430 65),Z4362,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R Z5614 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1962,(R Z7322 u92 92),Z1962,Z1962⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4839,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5783 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2171,(R Z7823 u108 108),Z2171,Z2171⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R Z5244 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1739,Z6646,Z1739,Z1739⟩,(R u121 Z2544 121)⟩,⟨⟨(R u7 Z305 7),Z3803,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1106,Z5462,Z1106,Z1106⟩,⟨Z1854,(R Z6993 u92 92),Z1854,Z1854⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z478,Z4642,Z478,Z478⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R Z5650 u56 56) u120 120),(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨(R u7 Z1990 7),(R Z7594 u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z644,(R Z4871 u107 107),Z644,Z644⟩,⟨(R u126 Z1539 126),(R (R Z5835 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2251,Z3413⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z5322,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1759,(R Z6808 u92 92),Z1759,Z1759⟩,Z2607⟩,⟨⟨(R u71 Z330 71),Z3841,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R (R Z5506 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1895,(R (R Z7133 u92 92) u108 108),Z1895,Z1895⟩,(R u126 Z2803 126)⟩,⟨⟨Z499,(R Z4742 u107 107),Z499,Z499⟩,⟨Z1378,Z5685,Z1378,Z1378⟩,⟨Z2024,(R Z7728 u108 108),Z2024,Z2024⟩,(R (R (R Z3120 u92 92) u108 108) u128 128)⟩,⟨⟨(R u80 Z689 80),Z4935,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1582,Z5998,Z1582,Z1582⟩,(R (R Z2320 u46 46) u61 61),Z3446⟩⟩,⟨⟨⟨Z163,Z3715,Z163,Z163⟩,⟨(R u84 Z1006 84),(R (R Z5360 u56 56) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1797,(R Z6874 u108 108),Z1797,Z1797⟩,Z2652⟩,⟨⟨(R u71 Z366 71),(R Z4014 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,(R Z5557 u107 107),Z1177,Z1177⟩,⟨Z1925,(R Z7228 u92 92),Z1925,Z1925⟩,(R u127 Z2865 127)⟩,⟨⟨Z548,Z4800,Z548,Z548⟩,⟨Z1401,Z5741,Z1401,Z1401⟩,⟨(R u57 Z2086 57),(R (R Z7763 u92 92) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4982 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u64 Z1624 64),(R Z6154 u108 108),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u126 (R u112 Z2388 112) 126),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3585,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 (R u80 Z802 80) 112),(R (R Z5044 u56 56) u120 120),(R u112 (R u80 Z802 80) 112),(R u112 (R u80 Z802 80) 112)⟩,⟨Z1712,(R Z6538 u92 92),Z1712,Z1712⟩,(R u112 (R u80 Z2489 80) 112)⟩,⟨⟨Z287,Z3776,Z287,Z287⟩,⟨(R Z1070 u69 69),(R (R Z5415 u56 56) u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1832,Z6911,Z1832,Z1832⟩,(R (R Z2692 u20 20) u56 56)⟩,⟨⟨Z452,(R (R Z4458 u56 56) u120 120),Z452,Z452⟩,⟨(R u121 Z1268 121),(R Z5620 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1969,(R Z7360 u92 92),Z1969,Z1969⟩,(R u121 Z2962 121)⟩,⟨⟨Z620,Z4855,Z620,Z620⟩,⟨Z1485,(R Z5794 u107 107),Z1485,Z1485⟩,⟨(R Z2188 u108 108),(R Z7844 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z897 82),(R (R Z5274 u56 56) u120 120),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1744,(R Z6690 u108 108),Z1744,Z1744⟩,(R u121 Z2551 121)⟩,⟨⟨(R u7 Z310 7),Z3809,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1112,(R Z5475 u107 107),Z1112,Z1112⟩,⟨Z1863,Z7003,Z1863,Z1863⟩,Z2748⟩,⟨⟨Z482,Z4702,Z482,Z482⟩,⟨(R u82 Z1331 82),Z5661,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u7 Z1996 7),Z7603,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z650 u69 69),Z4879,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 Z1545 126),Z5858,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2262,Z3422⟩⟩,⟨⟨⟨Z88,Z3675,Z88,Z88⟩,⟨(R u84 Z947 84),Z5338,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1763,(R Z6842 u92 92),Z1763,Z1763⟩,Z2623⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨(R u7 Z1148 7),Z5522,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1902,Z7147,Z1902,Z1902⟩,(R u126 Z2816 126)⟩,⟨⟨Z514,Z4749,Z514,Z514⟩,⟨Z1386,Z5698,Z1386,Z1386⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z7741 u92 92),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u80 Z693 80),Z4946,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u127 Z1589 127),(R Z6014 u108 108),(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2334,Z3455⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3725,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1015 84),Z5376,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1816 u107 107),Z6885,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2658⟩,⟨⟨(R u71 Z370 71),Z4114,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5578 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7251 u92 92),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2874 u120 120)⟩,⟨⟨Z555,(R (R Z4810 u56 56) u120 120),Z555,Z555⟩,⟨Z1410,(R (R Z5750 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u121 Z2117 121),(R Z7768 u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318⟩,⟨⟨(R u71 Z746 71),Z4989,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u80 Z1646 80),Z6250,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u126 Z2394 126),Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R (R Z5051 u56 56) u120 120),Z811,Z811⟩,⟨Z1726,(R Z6562 u92 92),Z1726,Z1726⟩,(R u57 Z2509 57)⟩,⟨⟨Z293,Z3783,Z293,Z293⟩,⟨(R Z1075 u69 69),(R Z5434 u107 107),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1836,Z6926,Z1836,Z1836⟩,(R u84 Z2701 84)⟩,⟨⟨Z461,Z4506,Z461,Z461⟩,⟨(R u121 Z1276 121),(R (R Z5629 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1974,(R Z7568 u92 92),Z1974,Z1974⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z628,Z4860,Z628,Z628⟩,⟨(R Z1496 u125 125),(R Z5809 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2207,Z3380⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R u82 Z903 82) 84),(R (R Z5300 u56 56) u120 120),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1751,Z6713,Z1751,Z1751⟩,(R (R Z2581 u54 54) u58 58)⟩,⟨⟨(R u7 Z317 7),Z3824,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u82 Z1119 82),(R (R Z5485 u56 56) u120 120),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R Z1868 u108 108),(R Z7032 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2758⟩,⟨⟨Z486,(R (R Z4721 u56 56) u120 120),Z486,Z486⟩,⟨Z1347,(R (R Z5669 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u71 Z2012 71),(R Z7645 u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3071⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4891 u56 56) u120 120),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1554,(R (R Z5869 u56 56) u120 120),Z1554,Z1554⟩,(R Z2267 u48 48),Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z5346,Z958,Z958⟩,⟨Z1779,(R Z6846 u92 92),Z1779,Z1779⟩,Z2632⟩,⟨⟨(R u7 Z340 7),Z3864,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R (R Z5529 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1911,(R Z7168 u108 108),Z1911,Z1911⟩,(R (R Z2847 u56 56) u63 63)⟩,⟨⟨Z522,Z4786,Z522,Z522⟩,⟨(R Z1390 u92 92),(R (R Z5705 u56 56) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u112 Z2058 112),(R (R Z7750 u92 92) u108 108),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z716 7),Z4953,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1594 127),Z6058,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2345 u125 125),Z3501⟩⟩,⟨⟨⟨Z189,Z3733,Z189,Z189⟩,⟨Z1032,(R Z5385 u107 107),Z1032,Z1032⟩,⟨Z1820,(R Z6891 u92 92),Z1820,Z1820⟩,Z2662⟩,⟨⟨(R u1 Z398 1),Z4262,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),Z5594,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1951,(R Z7261 u108 108),Z1951,Z1951⟩,(R u57 Z2945 57)⟩,⟨⟨Z562,(R (R Z4823 u56 56) u120 120),Z562,Z562⟩,⟨(R Z1419 u20 20),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R Z2131 u107 107),(R Z7799 u108 108),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3326⟩,⟨⟨(R u80 Z787 80),Z5000,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u1 Z1666 1),Z6418,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2425 u48 48) u63 63),Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z795 80),(R (R Z5018 u56 56) u120 120),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u65 Z1695 65),Z6502,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u112 Z2431 112)⟩,⟨⟨Z247,Z3750,Z247,Z247⟩,⟨Z1053,Z5395,Z1053,Z1053⟩,⟨Z1825,Z6896,Z1825,Z1825⟩,Z2668⟩,⟨⟨(R u65 Z424 65),Z4350,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u120 120),Z5609,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1957,(R Z7283 u108 108),Z1957,Z1957⟩,(R u121 Z2951 121)⟩,⟨⟨Z574,Z4832,Z574,Z574⟩,⟨(R (R Z1469 u30 30) u61 61),Z5777,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2160 u58 58),(R Z7813 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3608,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z5219 u56 56) u120 120),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1735,Z6622,Z1735,Z1735⟩,(R u121 Z2538 121)⟩,⟨⟨(R Z298 u69 69),Z3799,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z5451 u56 56) u120 120),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z1848,Z6985,Z1848,Z1848⟩,(R Z2713 u120 120)⟩,⟨⟨Z472,(R (R (R Z4610 u56 56) u107 107) u120 120),Z472,Z472⟩,⟨Z1288,Z5645,Z1288,Z1288⟩,⟨(R u7 Z1984 7),(R Z7591 u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z637,Z4866,Z637,Z637⟩,⟨(R u126 Z1533 126),(R (R Z5829 u56 56) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2245,Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z915 82),Z5317,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1756,(R Z6760 u108 108),Z1756,Z1756⟩,(R u82 Z2599 82)⟩,⟨⟨(R u71 Z327 71),Z3837,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z5501,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1879,(R Z7118 u92 92),Z1879,Z1879⟩,(R Z2769 u125 125)⟩,⟨⟨Z491,Z4738,Z491,Z491⟩,⟨Z1363,Z5681,Z1363,Z1363⟩,⟨(R u71 Z2021 71),(R Z7690 u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3091⟩,⟨⟨(R u80 Z680 80),Z4899,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1579 u63 63),Z5982,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2316 u46 46) u61 61),Z3441⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨(R u84 (R u82 Z1000 82) 84),Z5353,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1791,Z6864,Z1791,Z1791⟩,Z2647⟩,⟨⟨(R u71 Z363 71),(R Z3939 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R Z5548 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1922 u69 69),(R Z7217 u92 92),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u127 Z2862 127)⟩,⟨⟨(R Z544 u107 107),Z4794,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1397,(R (R Z5729 u56 56) u120 120),Z1397,Z1397⟩,⟨(R u112 Z2074 112),(R Z7757 u92 92),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u7 Z725 7),(R Z4970 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,(R u126 Z2382 126),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 (R u80 Z799 80) 112),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨(R u65 Z1703 65),(R Z6518 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u127 Z2443 127)⟩,⟨⟨Z270,Z3757,Z270,Z270⟩,⟨Z1062,Z5410,Z1062,Z1062⟩,⟨Z1829,Z6900,Z1829,Z1829⟩,(R (R Z2689 u20 20) u56 56)⟩,⟨⟨(R u65 Z431 65),(R (R Z4411 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),Z5615,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1963,(R Z7333 u92 92),Z1963,Z1963⟩,(R u121 Z2956 121)⟩,⟨⟨Z599,(R Z4840 u107 107),Z599,Z599⟩,⟨Z1475,Z5784,Z1475,Z1475⟩,⟨(R Z2183 u108 108),Z7825,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 (R u82 Z891 82) 84),Z5245,(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1740,Z6666,Z1740,Z1740⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 Z306 7),Z3805,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u82 Z1107 82),(R Z5464 u107 107),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1856,(R (R Z6997 u92 92) u108 108),Z1856,Z1856⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z479,(R (R Z4683 u56 56) u120 120),Z479,Z479⟩,⟨(R (R (R Z1314 u18 18) u30 30) u58 58),Z5653,(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R (R Z1314 u18 18) u30 30) u58 58)⟩,⟨(R u7 Z1992 7),(R Z7595 u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z646 u69 69),(R Z4872 u107 107),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u126 Z1541 126),(R (R Z5854 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2252,Z3415⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3670,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z942 u20 20),(R (R Z5324 u56 56) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1760,(R Z6819 u92 92),Z1760,Z1760⟩,Z2613⟩,⟨⟨(R u71 Z331 71),Z3854,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5517,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1897,(R Z7134 u92 92),Z1897,Z1897⟩,(R u126 Z2806 126)⟩,⟨⟨Z503,Z4745,Z503,Z503⟩,⟨Z1379,Z5693,Z1379,Z1379⟩,⟨Z2030,(R Z7734 u92 92),Z2030,Z2030⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨(R u80 Z690 80),Z4939,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u127 Z1583 127),Z6002,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2323,Z3447⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3716,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z5370 u56 56) u120 120),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R Z1813 u107 107),Z6876,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2655⟩,⟨⟨(R u71 Z367 71),(R (R Z4038 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R (R Z5563 u56 56) u120 120),Z1182,Z1182⟩,⟨Z1928,(R Z7234 u108 108),Z1928,Z1928⟩,(R u127 Z2866 127)⟩,⟨⟨Z549,Z4803,Z549,Z549⟩,⟨Z1404,(R (R Z5744 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u57 Z2089 57),(R (R Z7764 u92 92) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4985,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1634,Z6162,Z1634,Z1634⟩,(R u126 (R u112 Z2390 112) 126),Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3586,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u112 (R u80 Z803 80) 112),Z5045,(R u112 (R u80 Z803 80) 112),(R u112 (R u80 Z803 80) 112)⟩,⟨Z1718,(R Z6542 u92 92),Z1718,Z1718⟩,(R u112 (R u80 Z2495 80) 112)⟩,⟨⟨Z289,Z3778,Z289,Z289⟩,⟨(R Z1072 u69 69),(R (R Z5428 u56 56) u120 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1833,Z6919,Z1833,Z1833⟩,Z2695⟩,⟨⟨Z453,(R (R Z4459 u56 56) u120 120),Z453,Z453⟩,⟨(R u121 Z1270 121),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1971,Z7375,Z1971,Z1971⟩,(R u121 Z2963 121)⟩,⟨⟨Z621,(R (R Z4856 u56 56) u120 120),Z621,Z621⟩,⟨Z1487,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1487,Z1487⟩,Z2194,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z899 82),Z5275,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1746,(R Z6694 u108 108),Z1746,Z1746⟩,Z2556⟩,⟨⟨(R u7 Z314 7),Z3818,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u82 Z1113 82),(R Z5476 u107 107),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1865 u108 108),(R Z7012 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2749⟩,⟨⟨Z483,(R (R Z4710 u56 56) u120 120),Z483,Z483⟩,⟨(R Z1337 u92 92),(R Z5663 u107 107),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u7 Z1997 7),Z7610,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z651 u69 69),(R (R Z4880 u56 56) u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u126 Z1546 126),(R (R Z5860 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2263 u48 48),Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3677,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),Z5341,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1764,(R Z6843 u92 92),Z1764,Z1764⟩,Z2626⟩,⟨⟨(R u7 Z335 7),Z3861,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5523 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1903,Z7150,Z1903,Z1903⟩,(R u126 Z2818 126)⟩,⟨⟨Z515,(R (R Z4781 u56 56) u120 120),Z515,Z515⟩,⟨Z1387,(R (R Z5699 u56 56) u120 120),Z1387,Z1387⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z7744 u92 92) u108 108),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u126 Z3206 126)⟩,⟨⟨Z695,Z4947,Z695,Z695⟩,⟨Z1590,Z6022,Z1590,Z1590⟩,Z2336,Z3456⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3727,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5377,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z1817 u107 107),Z6888,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2659⟩,⟨⟨Z387,(R (R Z4243 u56 56) u120 120),Z387,Z387⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5584 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7253 u92 92) u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2939 57)⟩,⟨⟨Z556,Z4811,Z556,Z556⟩,⟨Z1413,(R Z5753 u107 107),Z1413,Z1413⟩,⟨(R u121 Z2119 121),Z7774,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319⟩,⟨⟨(R u71 Z748 71),Z4992,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1654 u92 92) u128 128),Z6286,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,Z2401,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z5052,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z6566 u92 92),Z1729,Z1729⟩,(R u57 Z2512 57)⟩,⟨⟨(R Z294 u69 69),Z3789,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1076,Z5438,Z1076,Z1076⟩,⟨Z1837,Z6931,Z1837,Z1837⟩,(R u84 Z2702 84)⟩,⟨⟨Z462,(R (R Z4543 u56 56) u120 120),Z462,Z462⟩,⟨(R u121 Z1277 121),Z5630,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1975,(R Z7578 u92 92),Z1975,Z1975⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z629,Z4862,Z629,Z629⟩,⟨(R Z1497 u125 125),(R (R (R Z5811 u56 56) u107 107) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2210,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R u82 Z904 82) 84),Z5301,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1752,Z6731,Z1752,Z1752⟩,(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,⟨⟨(R u71 Z319 71),Z3825,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u82 Z1121 82),Z5486,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z1869 u108 108),(R Z7043 u92 92),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2761⟩,⟨⟨Z487,(R (R Z4722 u56 56) u120 120),Z487,Z487⟩,⟨Z1349,Z5670,Z1349,Z1349⟩,⟨(R u71 Z2013 71),(R (R Z7648 u92 92) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u64 Z3076 64)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4892,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1559,Z5954,Z1559,Z1559⟩,(R Z2268 u48 48),Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3694,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,Z5347,Z961,Z961⟩,⟨Z1787,Z6856,Z1787,Z1787⟩,Z2634⟩,⟨⟨(R u7 Z341 7),Z3866,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),Z5530,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1914,Z7176,Z1914,Z1914⟩,(R Z2848 u56 56)⟩,⟨⟨Z525,Z4787,Z525,Z525⟩,⟨(R Z1391 u92 92),(R (R Z5714 u56 56) u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u112 Z2061 112),(R Z7751 u92 92),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z719 7),Z4956,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1595 127),(R Z6062 u92 92),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2346 u125 125),Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3735,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R (R Z5387 u56 56) u107 107) u120 120),Z1044,Z1044⟩,⟨Z1821,Z6892,Z1821,Z1821⟩,Z2663⟩,⟨⟨(R u65 Z415 65),Z4266,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),(R (R Z5595 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1952,Z7263,Z1952,Z1952⟩,(R u57 Z2946 57)⟩,⟨⟨Z566,Z4824,Z566,Z566⟩,⟨Z1447,(R Z5759 u107 107),Z1447,Z1447⟩,⟨Z2136,Z7801,Z2136,Z2136⟩,Z3327⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R (R Z5009 u56 56) u120 120),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨(R u1 Z1672 1),Z6422,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2426 u48 48) u63 63),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z796 80),Z5019,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u65 Z1698 65),Z6506,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u127 (R u112 Z2435 112) 127)⟩,⟨⟨Z267,Z3752,Z267,Z267⟩,⟨Z1056,(R (R Z5405 u56 56) u120 120),Z1056,Z1056⟩,⟨Z1826,(R Z6897 u108 108),Z1826,Z1826⟩,Z2669⟩,⟨⟨(R u65 Z427 65),(R (R Z4358 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5611,Z1235,Z1235⟩,⟨Z1959,(R Z7288 u108 108),Z1959,Z1959⟩,(R u121 Z2952 121)⟩,⟨⟨(R u80 Z577 80),(R (R Z4835 u56 56) u120 120),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5780 u56 56) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7815,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3609,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5220,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,Z6634,Z1736,Z1736⟩,(R u121 Z2541 121)⟩,⟨⟨(R u7 Z302 7),Z3800,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u82 Z1103 82),Z5452,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1850,Z6986,Z1850,Z1850⟩,Z2719⟩,⟨⟨Z473,(R Z4614 u107 107),Z473,Z473⟩,⟨(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R Z5647 u56 56) u120 120),(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z1310 u18 18) u30 30) u58 58)⟩,⟨(R u7 Z1986 7),(R Z7592 u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z638,(R Z4868 u107 107),Z638,Z638⟩,⟨(R u126 Z1535 126),(R (R Z5832 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2246,Z3390⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R Z5318 u107 107),Z917,Z917⟩,⟨Z1757,(R Z6769 u92 92),Z1757,Z1757⟩,(R u82 Z2602 82)⟩,⟨⟨(R u71 Z328 71),Z3839,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R Z5503 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1893,(R Z7130 u92 92),Z1893,Z1893⟩,(R Z2770 u125 125)⟩,⟨⟨Z492,Z4739,Z492,Z492⟩,⟨Z1364,Z5682,Z1364,Z1364⟩,⟨(R u71 Z2022 71),(R (R Z7693 u92 92) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u80 Z681 80),(R (R Z4901 u56 56) u120 120),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1580,Z5986,Z1580,Z1580⟩,(R (R Z2318 u46 46) u61 61),Z3443⟩⟩,⟨⟨⟨Z156,Z3712,Z156,Z156⟩,⟨(R u84 Z1002 84),(R Z5354 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1792,(R Z6865 u108 108),Z1792,Z1792⟩,Z2649⟩,⟨⟨(R u71 Z364 71),Z3990,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),Z5549,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1923 u69 69),(R Z7223 u108 108),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2863⟩,⟨⟨(R Z545 u107 107),(R (R Z4796 u56 56) u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1398,Z5730,Z1398,Z1398⟩,⟨(R Z2079 u120 120),(R (R Z7759 u92 92) u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4976 u56 56) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1611,Z6142,Z1611,Z1611⟩,(R u126 Z2384 126),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 (R u80 Z800 80) 112),(R Z5027 u107 107),(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨(R u65 Z1704 65),Z6526,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u112 Z2482 112)⟩,⟨⟨Z272,Z3763,Z272,Z272⟩,⟨Z1064,(R (R Z5412 u56 56) u120 120),Z1064,Z1064⟩,⟨Z1830,Z6904,Z1830,Z1830⟩,(R Z2690 u20 20)⟩,⟨⟨Z436,Z4414,Z436,Z436⟩,⟨(R u57 Z1248 57),(R Z5617 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1966,Z7341,Z1966,Z1966⟩,(R u121 Z2957 121)⟩,⟨⟨Z609,(R (R Z4846 u56 56) u120 120),Z609,Z609⟩,⟨Z1476,(R (R Z5786 u56 56) u120 120),Z1476,Z1476⟩,⟨(R Z2185 u108 108),(R Z7828 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3359⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 (R u82 Z892 82) 84),(R (R Z5255 u56 56) u120 120),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1741,(R Z6674 u108 108),Z1741,Z1741⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 Z308 7),Z3806,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u82 Z1108 82),(R (R Z5470 u56 56) u120 120),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1857,(R Z6999 u92 92),Z1857,Z1857⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z480,Z4686,Z480,Z480⟩,⟨Z1320,Z5655,Z1320,Z1320⟩,⟨(R u7 Z1993 7),(R Z7596 u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z647 u69 69),(R (R (R Z4873 u56 56) u107 107) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u126 Z1542 126),Z5855,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2256,Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,Z5325,Z943,Z943⟩,⟨Z1761,(R Z6840 u92 92),Z1761,Z1761⟩,Z2619⟩,⟨⟨(R u71 Z332 71),Z3858,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R Z5518 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1899,(R Z7135 u92 92),Z1899,Z1899⟩,(R u126 Z2807 126)⟩,⟨⟨Z509,Z4746,Z509,Z509⟩,⟨Z1384,(R (R Z5695 u56 56) u120 120),Z1384,Z1384⟩,⟨(R Z2052 u48 48),(R (R Z7737 u92 92) u108 108),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R (R (R Z3123 u92 92) u108 108) u128 128)⟩,⟨⟨(R u80 Z691 80),Z4940,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u127 Z1586 127),Z6006,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2330,Z3451⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3718,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z5371,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1814,(R Z6879 u108 108),Z1814,Z1814⟩,Z2656⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4042,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1203 u20 20),(R (R Z5574 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1931,(R Z7244 u108 108),Z1931,Z1931⟩,(R u127 Z2868 127)⟩,⟨⟨Z550,(R Z4804 u107 107),Z550,Z550⟩,⟨Z1406,(R (R Z5747 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u57 Z2095 57),(R (R Z7765 u92 92) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z742 71),Z4987,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1635 80),Z6190,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u126 Z2391 126),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u112 (R u80 Z804 80) 112),(R (R Z5048 u56 56) u120 120),(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1723,(R Z6550 u92 92),Z1723,Z1723⟩,(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,⟨⟨Z290,Z3780,Z290,Z290⟩,⟨(R Z1073 u69 69),Z5429,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1834,Z6924,Z1834,Z1834⟩,(R u84 Z2696 84)⟩,⟨⟨Z456,Z4462,Z456,Z456⟩,⟨(R u121 Z1271 121),(R Z5623 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1972,Z7381,Z1972,Z1972⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z625,Z4857,Z625,Z625⟩,⟨Z1490,(R Z5805 u107 107),Z1490,Z1490⟩,Z2196,Z3376⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 (R u82 Z901 82) 84),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1749,Z6702,Z1749,Z1749⟩,Z2560⟩,⟨⟨(R u7 Z315 7),Z3821,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u82 Z1114 82),(R (R (R Z5478 u56 56) u107 107) u120 120),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1866 u108 108),Z7014,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2755⟩,⟨⟨Z484,(R (R Z4711 u56 56) u120 120),Z484,Z484⟩,⟨Z1341,Z5664,Z1341,Z1341⟩,⟨(R u71 Z2007 71),(R Z7628 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z652,Z4881,Z652,Z652⟩,⟨Z1547,(R (R Z5863 u56 56) u120 120),Z1547,Z1547⟩,(R Z2264 u48 48),Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),Z5342,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1765,(R (R Z6844 u92 92) u108 108),Z1765,Z1765⟩,Z2629⟩,⟨⟨(R u7 Z337 7),Z3862,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5526,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1905,Z7158,Z1905,Z1905⟩,(R Z2821 u120 120)⟩,⟨⟨Z518,Z4782,Z518,Z518⟩,⟨(R Z1388 u92 92),(R (R Z5702 u56 56) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z7746 u92 92),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u126 Z3207 126)⟩,⟨⟨Z703,(R (R Z4949 u56 56) u120 120),Z703,Z703⟩,⟨Z1591,Z6026,Z1591,Z1591⟩,(R Z2342 u125 125),Z3498⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3729,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1023,(R (R Z5379 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1818,Z6889,Z1818,Z1818⟩,Z2660⟩,⟨⟨(R u1 Z389 1),Z4246,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),Z5588,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7254 u92 92),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2940 57)⟩,⟨⟨Z560,Z4816,Z560,Z560⟩,⟨(R Z1415 u20 20),(R Z5755 u107 107),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u121 Z2126 121),(R Z7792 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3322⟩,⟨⟨(R u71 Z749 71),Z4996,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z6406,Z1659,Z1659⟩,Z2412,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R Z5054 u56 56) u120 120),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1731,(R Z6586 u108 108),Z1731,Z1731⟩,(R u57 Z2516 57)⟩,⟨⟨(R Z295 u69 69),Z3793,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1079,Z5439,Z1079,Z1079⟩,⟨Z1838,(R Z6961 u92 92),Z1838,Z1838⟩,(R u84 Z2707 84)⟩,⟨⟨Z464,Z4546,Z464,Z464⟩,⟨(R u121 Z1279 121),(R (R Z5640 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1976,(R Z7588 u92 92),Z1976,Z1976⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z631,Z4863,Z631,Z631⟩,⟨(R Z1498 u125 125),(R Z5812 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2212,Z3384⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 (R u82 Z905 82) 84),(R (R Z5304 u56 56) u120 120),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1753,(R Z6738 u92 92),Z1753,Z1753⟩,(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨⟨(R u71 Z320 71),Z3830,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1126,(R (R Z5496 u56 56) u120 120),Z1126,Z1126⟩,⟨(R Z1870 u108 108),(R Z7049 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2764⟩,⟨⟨Z488,(R (R Z4723 u56 56) u120 120),Z488,Z488⟩,⟨Z1352,(R Z5676 u107 107),Z1352,Z1352⟩,⟨(R u71 Z2016 71),(R Z7650 u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u64 Z3088 64)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4895 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1564,Z5958,Z1564,Z1564⟩,Z2295,Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z5348,Z969,Z969⟩,⟨Z1788,Z6858,Z1788,Z1788⟩,Z2642⟩,⟨⟨(R u7 Z344 7),Z3868,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R (R Z5539 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1919 u69 69),(R Z7178 u92 92),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨Z540,Z4788,Z540,Z540⟩,⟨(R Z1392 u92 92),Z5715,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u112 Z2067 112),(R Z7752 u92 92),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u7 Z720 7),(R Z4957 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1597 127),Z6094,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R Z2347 u125 125),Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3737,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5388 u107 107),Z1046,Z1046⟩,⟨Z1822,Z6893,Z1822,Z1822⟩,Z2664⟩,⟨⟨(R u65 Z418 65),(R (R Z4303 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),(R (R Z5605 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1953,Z7270,Z1953,Z1953⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z569 u16 16),Z4827,(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1459,(R (R Z5765 u56 56) u120 120),Z1459,Z1459⟩,⟨Z2151,Z7806,Z2151,Z2151⟩,Z3337⟩,⟨⟨(R u80 Z790 80),Z5010,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u65 Z1689 65),Z6442,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2427 u63 63),Z3551⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35882 ok35882)
