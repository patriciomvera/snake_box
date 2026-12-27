import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s38758 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 1071957876316946452) (lf 57349)) (node (lf 15100813465) (lf 83570400264216) (lf 15100813465) (lf 15100813465)) (node (lf 129206375243971) (lf 102262098051124) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712016101) (lf 1130484879725854732) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 3473791) (lf 882806692772347936) (lf 1155085)) (node (lf 15704875170) (lf 8486529178191163850776) (lf 15704875170) (lf 15704875170)) (node (lf 14027448525) (lf 8486421108292781178934) (lf 14027448525) (lf 14027448525)) (node (lf 1666396739890462770) (lf 1130496975293464602) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954848892909928580) (lf 123151745122315) (lf 1044946176573243466) (lf 954848892909928580)) (node (lf 3959775259) (lf 1026906483659030556) (lf 3959775259) (lf 3959775259)) (node (lf 16711950553) (lf 1053944574903140410) (lf 16711950553) (lf 16711950553)) (node (lf 210015244697710) (lf 134704134553680) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 120409073868947) (lf 1116994971229945914) (lf 120409073868947) (lf 120409073868947)) (node (lf 13758931139) (lf 981901273039798316) (lf 13758931139) (lf 13758931139)) (node (lf 7181459523) (lf 139646433362006) (lf 7181459523) (lf 7181459523)) (node (lf 3244315) (lf 891813890416492552) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3375457) (lf 828752501456273430) (lf 1335431)) (node (lf 15235113123) (lf 7527091320773662916632) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104460) (lf 1026937269984591924) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411962027) (lf 1130534357749841932) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81605370723245044590002182) (lf 837753097467133963) (lf 8781559994178788212768) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 837755296490553372) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 8412697182392592056374) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 1130496975696117792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 819738705199775878) (lf 112155286732811) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638576148527) (lf 1116978477548830748) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224362949183415074970) (lf 9150639015030982262860) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105569) (lf 1130514570432561222) (lf 2105569) (lf 2105569))) (node (node (lf 88521223397525) (lf 139647037456470) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 1008926169741606956) (lf 1630279) (lf 1630279)) (node (lf 13134550210374361710628) (lf 1026943867859796064) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162411) (lf 7674512144379207122956) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 1071957876451164182) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 8265060162915189489688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793800333) (lf 1035947767908483124) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929839) (lf 1130512368053829652) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10134659219) (lf 83570400100363) (lf 936849888703545382) (lf 10134659219)) (node (lf 1499191) (lf 85767678754844) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 9150639002936354357302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 1130496975964553252) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573015638421454856) (lf 128649974415371) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564857) (lf 918834384642424876) (lf 1564857) (lf 1564857)) (node (lf 17114603679) (lf 8486529211176512684116) (lf 17114603679) (lf 17114603679)) (node (lf 3211529) (lf 6051207670890045292552) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 1117018060974129252) (lf 2080595991) (lf 2080595991)) (node (lf 14027382921) (lf 1117018059967332396) (lf 14027382921) (lf 14027382921)) (node (lf 61029808365639) (lf 1117019159479058534) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309887) (lf 7010483400919983849484) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122439) (lf 3506547) (lf 7231844337501482516506) (lf 1122439)) (node (lf 1351817) (lf 981868287690981400) (lf 1351817) (lf 1351817)) (node (lf 14027448519) (lf 1053968763756265524) (lf 14027448519) (lf 14027448519)) (node (lf 131407344877774) (lf 1130507970141470742) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46732801187861) (lf 1008892084880637963) (lf 936853188446388286) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 8412553052910864777244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 1116994970223034426) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854496202495295672) (lf 134702523826218) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7969822186296669536392) (lf 1026920779659116598) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15235342531) (lf 1035930175722176556) (lf 15235342531) (lf 15235342531)) (node (lf 15101304993) (lf 1026943867054456918) (lf 15101304993) (lf 15101304993)) (node (lf 3195157) (lf 6125039683181291503624) (lf 3195157) (lf 3195157))) (node (node (lf 53328528777233) (lf 8412417942723020161048) (lf 53328528777233) (lf 53328528777233)) (node (lf 1044949476048404616) (lf 981884780365135924) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076843046387410583718) (lf 1130494775062216712) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244363) (lf 828744804740546580) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 7010456384819777716246) (lf 155655)) (node (lf 2885984291) (lf 837753097467363352) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 112155958018100) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 1130491476795719692) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 116557292929035) (lf 972878685319921696) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 9371972893730832941080) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329751244) (lf 8265096208204882935862) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007251) (lf 1103489671180615706) (lf 2007251) (lf 2007251))) (node (node (lf 30238650343447) (lf 128651921014828) (lf 1071971072872398928) (lf 30238650343447)) (node (lf 105015911211163) (lf 1144000075715493916) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 1144016568390123578) (lf 1794139) (lf 1794139)) (node (lf 17249067247) (lf 134705745166440) (lf 17249067247) (lf 17249067247))) (node (node (lf 981886983818403986) (lf 116554004594699) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125908377182403) (lf 1053958868151468076) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 8634103167064992415834) (lf 15369789635) (lf 15369789635)) (node (lf 3178785) (lf 1044936277747367944) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3490145) (lf 7305658333195195957270) (lf 1597603)) (node (lf 55528894275619) (lf 9371765728147973521432) (lf 55528894275619) (lf 55528894275619)) (node (lf 121510062301387) (lf 1117009263874179124) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224444023324234498218) (lf 1103469879568367636) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 13825720454) (lf 83568655269895) (lf 855785095276511268) (lf 13825720454)) (node (lf 3691405347) (lf 981870486713892892) (lf 3691405347) (lf 3691405347)) (node (lf 48933972369429) (lf 8486511180285328752694) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 1130507970812559392) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768341) (lf 9060401204) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732412989545260630046) (lf 112155286732844) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853149) (lf 1008922871206690900) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 1130531063375659082) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 1026943867054456843) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106338197510) (lf 119854284357676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307766132901) (lf 1117015860944175200) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309867) (lf 6124994649384040972300) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3506539) (lf 7674737329858134196246) (lf 13221568645)) (node (lf 15503515811) (lf 918817894384107544) (lf 15503515811) (lf 15503515811)) (node (lf 8707800064226900869260) (lf 1144034160575987764) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574799) (lf 1130534358286712852) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403111059) (lf 85765396856839) (lf 7969885243834116915238) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 1035913683047710748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834291348) (lf 9372062982216054931510) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781943) (lf 1103509463061299236) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929289) (lf 136347495333895) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515681) (lf 1008906378532012076) (lf 1515681) (lf 1515681)) (node (lf 123159933730974) (lf 1035944470044786772) (lf 123159933730974) (lf 123159933730974)) (node (lf 3326217) (lf 7674521149379438624776) (lf 3326217) (lf 3326217))) (node (node (lf 10805829783) (lf 1117019160485757030) (lf 10805829783) (lf 10805829783)) (node (lf 14564335813) (lf 1117019159478976556) (lf 14564335813) (lf 14564335813)) (node (lf 108203214782563847118798886) (lf 9372063010803357253738) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 7674566187574735667212) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3424633) (lf 7674593216869081333786) (lf 1122313)) (node (lf 1515657) (lf 1053925882802651160) (lf 1515657) (lf 1515657)) (node (lf 1695947) (lf 128650377510964) (lf 1695947) (lf 1695947)) (node (lf 62129856913489) (lf 1130512368188047382) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83418980840616371454885892) (lf 100064618266668) (lf 909834889216999492) (lf 83418980840616371454885892)) (node (lf 1515703) (lf 9371864809538799108124) (lf 1515703) (lf 1515703)) (node (lf 53332287332377) (lf 9371927876426256826426) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056379) (lf 1130512369530224682) (lf 2056379) (lf 2056379))) (node (node (lf 50031738724379) (lf 1116992772206690358) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 1144016568389681196) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 1144037459110920278) (lf 15101206689) (lf 15101206689)) (node (lf 3162391) (lf 7969714090555602108424) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884652056) (lf 9371648634557661675544) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1663051) (lf 1053942375476805684) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 1103486371437723656) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440973) (lf 7969714097152671875092) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 6125039690877872898070) (lf 548883)) (node (lf 11208532131) (lf 981868287690702872) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173263995074) (lf 1035940071326974004) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1630363545429098570) (lf 134702523580428) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 13691363460) (lf 702645106632753163) (lf 7453340377673756033056) (lf 13691363460)) (node (lf 3154468903) (lf 9371981900930087698456) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 9371900852629469298742) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 1130517866014703642) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 136348502523948) (lf 8560262136579375169606) (lf 84022336846697872777953286)) (node (lf 1126002723126591642) (lf 8486529180390187106332) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 190221619118106) (lf 1117004865827684428) (lf 190221619118106) (lf 190221619118106)) (node (lf 17114783935) (lf 1130511271360757822) (lf 17114783935) (lf 17114783935))) (node (node (lf 18143888236557) (lf 1117009264881107028) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369674949) (lf 119852807929900) (lf 15369674949) (lf 15369674949)) (node (lf 15504007331) (lf 1035947768579670106) (lf 15504007331) (lf 15504007331)) (node (lf 3326241) (lf 8781695088973470040072) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 8781397859094644441110) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 8264979098121896673304) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871749) (lf 125351037157428) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726117) (lf 1103473178103300116) (lf 15906726117) (lf 15906726117))) (node (node (lf 2214731785) (lf 1008889888475185176) (lf 1071957877390688292) (lf 2214731785)) (node (lf 12282388627) (lf 1053928081825562652) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522515988) (lf 8486529194683838267446) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147447) (lf 1130512368859136032) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233367) (lf 123154362794036) (lf 48930482233367) (lf 48930482233367)) (node (lf 17114325179) (lf 123151745187884) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 116555749441620) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 1103509466550960216) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489084564) (lf 123152819290123) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503843527) (lf 1035951066443415596) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041039229092) (lf 9150621013826612281444) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408175) (lf 8559964867118130970636) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 8560226081394077073430) (lf 11074183301)) (node (lf 1368229) (lf 8043735262827291246616) (lf 1368229) (lf 1368229)) (node (lf 1695823) (lf 123152819290164) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 1130491477466808342) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161240211) (lf 837755301658050588) (lf 972878685991010346) (lf 14161240211)) (node (lf 105015777091735) (lf 1144000075715215388) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104419557713788998) (lf 918836586081779770) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 206716307161192) (lf 134702523793446) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 119307817394325) (lf 139646432870411) (lf 119307817394325) (lf 119307817394325)) (node (lf 1597507) (lf 1116992771199516716) (lf 1597507) (lf 1597507)) (node (lf 139652608147614) (lf 9150639019429028773972) (lf 139652608147614) (lf 139652608147614)) (node (lf 3326221) (lf 5903651732698609958920) (lf 3326221) (lf 3326221))) (node (node (lf 12819095707) (lf 139647037456496) (lf 12819095707) (lf 12819095707)) (node (lf 14564237449) (lf 1144042956669141036) (lf 14564237449) (lf 14564237449)) (node (lf 131407143526599) (lf 1103464381204840456) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162439) (lf 882806691430170636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188963496369373188) (lf 3539321) (lf 828753601639006240) (lf 1188963496369373188)) (node (lf 1400875) (lf 8412697165899917639704) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 139646433361972) (lf 1958095) (lf 1958095)) (node (lf 1657386792662138960) (lf 1130517865746268182) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 86321931657349) (lf 112155286667271) (lf 1071964475802632260) (lf 86321931657349)) (node (lf 16711622839) (lf 8412670146501176623132) (lf 16711622839) (lf 16711622839)) (node (lf 12691900403601495457816) (lf 8486529196882861523002) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2105589) (lf 1130534359763107882) (lf 2105589) (lf 2105589))) (node (node (lf 85232590957989897477251082) (lf 981886979388424203) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412128261) (lf 1008918473160097836) (lf 46734412128261) (lf 46734412128261)) (node (lf 9445746396616225063072) (lf 1117018059967332438) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3293463) (lf 7969732104954111623176) (lf 3293463) (lf 3293463))) (node (node (lf 88521357631641) (lf 918817891967926296) (lf 88521357631641) (lf 88521357631641)) (node (lf 58829979623499) (lf 918836583665713204) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621357445551800420) (lf 1130512367248523272) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211601) (lf 8781397857995132813332) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 7453205264187376533526) (lf 1204357)) (node (lf 11476983971) (lf 1053925882802372632) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 1144026463994478644) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164155175485482) (lf 1130511268005314572) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385041) (lf 83571943833624) (lf 7674728328156437577760) (lf 385041)) (node (lf 7449468967) (lf 1143997876692451352) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 1035927976699150390) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 1103472079396962336) (lf 2056371) (lf 2056371))) (node (node (lf 100615985504407) (lf 100059182432267) (lf 100615985504407) (lf 100615985504407)) (node (lf 434221) (lf 1035913683719208988) (lf 434221) (lf 434221)) (node (lf 14832853147) (lf 1026932872743518284) (lf 14832853147) (lf 14832853147)) (node (lf 17249067233) (lf 1103509464806129726) (lf 17249067233) (lf 17249067233))) (node (node (lf 18143888187405) (lf 125353386082390) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 128649974693932) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1117012562409291866) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 6124985642184786214924) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3424615) (lf 909828289865531414) (lf 2483134469)) (node (lf 1368103) (lf 837753101091291160) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 136347495612468) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 138001058529300) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1035911486239457304) (lf 855785095410728998) (lf 1543675923)) (node (lf 3557187621) (lf 819740897712701468) (lf 3557187621) (lf 3557187621)) (node (lf 117112149942421) (lf 8634112154473037873206) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 1103500666699710496) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945329673) (lf 126452897726516) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911309471) (lf 7516618796) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101288655) (lf 9150566961834990714964) (lf 15101288655) (lf 15101288655)) (node (lf 3514795) (lf 5903624711100845686792) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 1035953267681312868) (lf 1302559) (lf 1302559)) (node (lf 15637995717) (lf 1144037459110920236) (lf 15637995717) (lf 15637995717)) (node (lf 1892455) (lf 1117018059967430756) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 7231817308207136849932) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3506545) (lf 8781695096670051434518) (lf 73735)) (node (lf 1368201) (lf 8634031073187070640152) (lf 1368201) (lf 1368201)) (node (lf 5302214727) (lf 1053967664244621364) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 1130496975025029142) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801122323) (lf 85770967367708) (lf 8560262121186212380714) (lf 46732801122323)) (node (lf 135802505322647) (lf 8264961085922410414108) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 1008908577555529786) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 1130514568285077542) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 119309428072601) (lf 100061329932299) (lf 119309428072601) (lf 119309428072601)) (node (lf 13356277955) (lf 102260353220652) (lf 13356277955) (lf 13356277955)) (node (lf 193520556769312) (lf 9372062998708729348180) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260687) (lf 828747002958528520) (lf 3260687) (lf 3260687))) (node (node (lf 1564831) (lf 7526974227183351070744) (lf 1564831) (lf 1564831)) (node (lf 15638077577) (lf 837769590141796404) (lf 15638077577) (lf 15638077577)) (node (lf 135805189808295) (lf 1103469878763061256) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293511) (lf 972878683977744396) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106507) (lf 3359103) (lf 8781397864592202580000) (lf 106507)) (node (lf 90068884532267570048622602) (lf 8634085116382599184408) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62128917192721) (lf 8486340043499488362550) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 1130534358420930582) (lf 974899) (lf 974899))) (node (node (lf 702645114753925252) (lf 9060401196) (lf 1044943977549987910) (lf 702645114753925252)) (node (lf 16711622809) (lf 9150539909450900865052) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930389) (lf 9371972912422530613306) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007261) (lf 134703463465030) (lf 2007261) (lf 2007261))) (node (node (lf 102814874558611) (lf 1035930177937129530) (lf 102814874558611) (lf 102814874558611)) (node (lf 11953868503918561476612) (lf 112157702848556) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778806339) (lf 1144040757645852758) (lf 6778806339) (lf 6778806339)) (node (lf 3490073) (lf 828755799051681800) (lf 3490073) (lf 3490073))) (node (node (lf 15100813471) (lf 1008889885857513496) (lf 15100813471) (lf 15100813471)) (node (lf 99740291233317385788735498) (lf 1008908577555300404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257893) (lf 1130517864806744072) (lf 15638257893) (lf 15638257893)) (node (lf 3375445) (lf 909828289731313684) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 5903651740395191353366) (lf 155653)) (node (lf 1008894837821505688) (lf 1116976278525018136) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 129207314784459) (lf 1116994970222805044) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712016101) (lf 1103464381473275916) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217805837) (lf 3506559) (lf 891813892027105312) (lf 42334217805837)) (node (lf 15704998059) (lf 8634103130781108699160) (lf 15704998059) (lf 15704998059)) (node (lf 123709085573325) (lf 9150503894947532996662) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023669) (lf 134702523695130) (lf 2023669) (lf 2023669))) (node (node (lf 954848893111279748) (lf 125351036813323) (lf 1071967774337515594) (lf 954848893111279748)) (node (lf 34638576050203) (lf 1035913683047989276) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272217) (lf 9150639005135377612858) (lf 15101272217) (lf 15101272217)) (node (lf 1720444884563640382) (lf 138002669437008) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 837756402579759250) (lf 1144016568389681163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14295802051) (lf 1008922871206674476) (lf 14295802051) (lf 14295802051)) (node (lf 7181459491) (lf 1144050653250650198) (lf 7181459491) (lf 7181459491)) (node (lf 3277083) (lf 909828288926007304) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3408225) (lf 7969732112650693017622) (lf 1597575)) (node (lf 8338730055520019054755) (lf 8264961083723387158552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495237412451287052) (lf 1035944469373550644) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411765419) (lf 1103464382010146836) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302663) (lf 918817891967762443) (lf 8560226086891635212320) (lf 1302663)) (node (lf 3959857203) (lf 918820090991181852) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 8486484158687564480566) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 134702523744288) (lf 2040053) (lf 2040053))) (node (node (lf 819742003801809030) (lf 116557292929076) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 69823216705591) (lf 1144000075715706908) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305051) (lf 1117004865827897420) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 1130517868967493702) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 1008926172358901850) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687883331) (lf 1026940568519524396) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603336999258325028) (lf 9150612004428334268512) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195179) (lf 8559955859918876213260) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 7453340372176197894166) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 8412634115505134338072) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886822541) (lf 1053962166686400564) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574823) (lf 1130514567077117972) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403094675) (lf 1116976279532273688) (lf 972878685722574886) (lf 10403094675)) (node (lf 30239992635415) (lf 981870486713958428) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406036) (lf 9371999931821271629878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130743) (lf 134702523777060) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954929301) (lf 7516618759) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819308705) (lf 954863182198259756) (lf 12819308705) (lf 12819308705)) (node (lf 17114554575) (lf 1026937270790029396) (lf 17114554575) (lf 17114554575)) (node (lf 3227913) (lf 6124994647185017716744) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 1144039658738401380) (lf 4228112411) (lf 4228112411)) (node (lf 15638143175) (lf 1144039658134208556) (lf 15638143175) (lf 15638143175)) (node (lf 56631493189671) (lf 1144040757645934694) (lf 56631493189671) (lf 56631493189671)) (node (lf 3350935) (lf 7231844329804901122060) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3252619) (lf 7453205266386399789082) (lf 1237127)) (node (lf 1908901) (lf 1008889885857857560) (lf 1908901) (lf 1908901)) (node (lf 1712335) (lf 126451354222644) (lf 1712335) (lf 1712335)) (node (lf 139654017663182) (lf 1103489670912180246) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 46732801122309) (lf 1116978478555529244) (lf 972881985465417790) (lf 46732801122309)) (node (lf 9076626847213796245654) (lf 837755300114546716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 8412697184591615311930) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089211) (lf 138001058709546) (lf 2089211) (lf 2089211))) (node (node (lf 7969822190145161576584) (lf 1035927978913873974) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14161633475) (lf 1053944574500093996) (lf 14161633475) (lf 14161633475)) (node (lf 15101272273) (lf 1053965465221333078) (lf 15101272273) (lf 15101272273)) (node (lf 3227925) (lf 6272613635771236352008) (lf 3227925) (lf 3227925))) (node (node (lf 53328528744465) (lf 8486204919017992585240) (lf 53328528744465) (lf 53328528744465)) (node (lf 1044953874094915720) (lf 1008906378532012084) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9076870068535266164902) (lf 1130496974085505032) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342667) (lf 7969669061156398088212) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3490135) (lf 7453178242589612261398) (lf 286731)) (node (lf 3422855203) (lf 918817891967991832) (lf 3422855203) (lf 3422855203)) (node (lf 981897982156300482) (lf 981896874993221684) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 61030076801099) (lf 1130493675819008012) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112710479093893) (lf 119855827861515) (lf 1044936279357980704) (lf 112710479093893)) (node (lf 3020251149) (lf 8634112137980363456536) (lf 3020251149) (lf 3020251149)) (node (lf 1728595) (lf 8412670160794827784246) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 1130511268944838682) (lf 2007219) (lf 2007219))) (node (node (lf 47832447000599) (lf 128649974349835) (lf 1044953873154637912) (lf 47832447000599)) (node (lf 1126004372998078634) (lf 8486484144393913319452) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 50033349713947) (lf 8265096220299510841420) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249067199) (lf 138004280049768) (lf 17249067199) (lf 17249067199))) (node (node (lf 981886983952621714) (lf 981901273039798283) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14295867589) (lf 116555749425196) (lf 14295867589) (lf 14295867589)) (node (lf 15369789603) (lf 1026940569324912730) (lf 15369789603) (lf 15369789603)) (node (lf 3211553) (lf 1071957875511640072) (lf 3211553) (lf 3211553)))) (node (node (node (lf 873787397950718084) (lf 3514795) (lf 7674593214670058078230) (lf 873787397950718084)) (node (lf 55528894341157) (lf 7527109335172172431384) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323595) (lf 1144030862041055284) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 1130491477332590612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 83571944112152) (lf 936849888569327652) (lf 1140957193)) (node (lf 3691405331) (lf 1008892084880769052) (lf 3691405331) (lf 3691405331)) (node (lf 46734814781461) (lf 1008906379606097974) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 1103489671583268896) (lf 8523817079) (lf 8523817079))) (node (node (lf 13745439023113) (lf 5771788299) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732696719070832476190) (lf 116553870114860) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101305045) (lf 1026937269984608340) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 1130534361910591562) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682637) (lf 1035951068658057312) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504854511622) (lf 1117012562409111596) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 128108474179749) (lf 1144037459111051360) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375405) (lf 828744804203675660) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3244399) (lf 7969885235038023893014) (lf 10000375941)) (node (lf 15503646887) (lf 9150503878454858579992) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132620) (lf 1026943867054456884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 1103466581167652886) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 85770967089180) (lf 8560262118987189125158) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 1053928081825628188) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106488855) (lf 8043699252721969889338) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050661371723958) (lf 1130531060825522212) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 119307817394327) (lf 136348502523956) (lf 119307817394327) (lf 119307817394327)) (node (lf 2105529) (lf 1026920777309929516) (lf 2105529) (lf 2105529)) (node (lf 139653010899102) (lf 9150621005030519259220) (lf 139653010899102) (lf 139653010899102)) (node (lf 3178765) (lf 7969669054559328321544) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 128650377510923) (lf 12819112095) (lf 12819112095)) (node (lf 15638077637) (lf 1144040757645852716) (lf 15638077637) (lf 15638077637)) (node (lf 128108608643271) (lf 1144050653250650224) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227973) (lf 8560009903114404757516) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 891813891624452122) (lf 9739988966106397196292)) (node (lf 1908921) (lf 83570400608280) (lf 1908921) (lf 1908921)) (node (lf 16040714443) (lf 1117021358502264884) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662138960) (lf 1103492969447112726) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 86321931657363) (lf 100059182366731) (lf 936856486981271620) (lf 86321931657363)) (node (lf 12416639129) (lf 954848888681562140) (lf 12416639129) (lf 12416639129)) (node (lf 66526426865689) (lf 8412724206189379584058) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105595) (lf 1130514568553513002) (lf 2105595) (lf 2105595))) (node (node (lf 50031738740763) (lf 954865384644313146) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412128323) (lf 954875276826345516) (lf 46734412128323) (lf 46734412128323)) (node (lf 17248821409) (lf 1035953265466703958) (lf 17248821409) (lf 17248821409)) (node (lf 3211543) (lf 6125057697579801018376) (lf 3211543) (lf 3211543))) (node (node (lf 10625756950164884652048) (lf 83566373732376) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 50033081294923) (lf 100063074762804) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755045) (lf 1130507969201946632) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 828752501322055700) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548899) (lf 3342681) (lf 828750302432985110) (lf 548899)) (node (lf 11476967587) (lf 1008889885857579032) (lf 11476967587) (lf 11476967587)) (node (lf 1053962173398212802) (lf 1053954470104891444) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1630363545429098538) (lf 138001058463756) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 13691486349) (lf 83571943768088) (lf 7674701306558673305632) (lf 13691486349)) (node (lf 4228243499) (lf 1053925883205468184) (lf 4228243499) (lf 4228243499)) (node (lf 5839151171) (lf 981884780365398070) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 1103509462390210586) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 136347495268363) (lf 8560262138778398425162) (lf 84023517438318590189256710)) (node (lf 483381) (lf 1026906484464451612) (lf 483381) (lf 483381)) (node (lf 1558295504352788506) (lf 1144026463994560588) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17114718399) (lf 1130512370872401982) (lf 17114718399) (lf 17114718399))) (node (node (lf 2214830107) (lf 119852807929867) (lf 2214830107) (lf 2214830107)) (node (lf 14295801989) (lf 123151745466412) (lf 14295801989) (lf 14295801989)) (node (lf 15772442819) (lf 1053962167089184858) (lf 15772442819) (lf 15772442819)) (node (lf 3227941) (lf 5534689831825006821388) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 828755799991205910) (lf 2483101701)) (node (lf 15369281699) (lf 8412553050711841521688) (lf 15369281699) (lf 15369281699)) (node (lf 112713566560397) (lf 126450683002932) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726093) (lf 1130494775867523092) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435957257) (lf 1008889885857349643) (lf 8560262117887677497380) (lf 5435957257)) (node (lf 12550824099) (lf 85769423519772) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 1026920778115612726) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800679) (lf 1130514567882424352) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945346057) (lf 123151745187851) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292319) (lf 125351036878892) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1117009263874195540) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 1130534363923857512) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084556) (lf 1117015861950873696) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1035941177349128326) (lf 1053965465221333036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003056068993060733092) (lf 9371981942711529554020) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391797) (lf 8781325796003048243212) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 8781587010278994346006) (lf 13221666949)) (node (lf 12416508069) (lf 8265096191712208519192) (lf 12416508069) (lf 12416508069)) (node (lf 5436465227) (lf 1117015860944044084) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291535) (lf 1103472078725873686) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7748434236364146507923) (lf 837755296490422283) (lf 1044936280029069354) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 6863008536317934354460) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104419557713788950) (lf 954865381355978810) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 206716307161176) (lf 138001058676774) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119307280490633) (lf 954863185621057590) (lf 119307280490633) (lf 119307280490633)) (node (lf 4765294659) (lf 1144014369366392876) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 9371999948313946046548) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 6051225685288554807304) (lf 3162383) (lf 3162383))) (node (node (lf 1302683) (lf 702645107706527768) (lf 1302683) (lf 1302683)) (node (lf 15637979273) (lf 136347495825452) (lf 15637979273) (lf 15637979273)) (node (lf 127008828350631) (lf 1130485978969063432) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 891813890684928012) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188963496839159814) (lf 3187075) (lf 7010510433512864399392) (lf 1188963496839159814)) (node (lf 58827831877675) (lf 8486484142194890063896) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 1144050653250650164) (lf 1712209) (lf 1712209)) (node (lf 202317723664464) (lf 1103500666028621846) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 117108525703317) (lf 112159246352428) (lf 909835988728627270) (lf 117108525703317)) (node (lf 1515673) (lf 8486457122796149047324) (lf 1515673) (lf 1515673)) (node (lf 12691900407449987498008) (lf 8634103149472806371386) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2105581) (lf 134702926594110) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957989897410068490) (lf 1008908580172857402) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505150469) (lf 1026932871938015276) (lf 55530505150469) (lf 55530505150469)) (node (lf 1859683) (lf 1144039658134208598) (lf 1859683) (lf 1859683)) (node (lf 3326231) (lf 828753600028393480) (lf 3326231) (lf 3326231))) (node (node (lf 10805829789) (lf 954846689523761176) (lf 10805829789) (lf 10805829789)) (node (lf 58829979607107) (lf 954865381221548084) (lf 58829979607107) (lf 58829979607107)) (node (lf 1621361844068098150) (lf 1103492968507588616) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3244369) (lf 828755799856988180) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 7674566193072293806102) (lf 1335429)) (node (lf 12013854883) (lf 83570400329752) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 116554004594740) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245291) (lf 1130512367516958732) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 647185) (lf 83566373568523) (lf 7453376406470775062560) (lf 647185)) (node (lf 7449600047) (lf 9372062965723380514840) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 100063075024950) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 1130493677161185312) (lf 1859795) (lf 1859795))) (node (node (lf 100615985488019) (lf 102263641554996) (lf 100615985488019) (lf 100615985488019)) (node (lf 434205) (lf 9150620974244193681436) (lf 434205) (lf 434205)) (node (lf 14698569931) (lf 9150611993433217990732) (lf 14698569931) (lf 14698569931)) (node (lf 2105599) (lf 1130531062570352702) (lf 2105599) (lf 2105599))) (node (node (lf 2214830101) (lf 125351037157387) (lf 2214830101) (lf 2214830101)) (node (lf 125907840311429) (lf 7516897324) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 1144034160576168026) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260711) (lf 828743704692031500) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 936849887629803542) (lf 4630618117)) (node (lf 56628540137507) (lf 9150422813661565763608) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724033677) (lf 139646433148980) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 1103486372243030036) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 1053925884748972056) (lf 882806693175001126) (lf 1812111379)) (node (lf 3557187605) (lf 837755296490618908) (lf 3557187605) (lf 3557187605)) (node (lf 121510599237781) (lf 1035927977370370102) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798647) (lf 1103509462792863776) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233353) (lf 126450682724363) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200551866551) (lf 136347495333932) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114603739) (lf 8486511196778003169364) (lf 17114603739) (lf 17114603739)) (node (lf 3547567) (lf 828743704423596040) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 1053967664244621323) (lf 2214846491) (lf 2214846491)) (node (lf 13356277897) (lf 1035953265466703916) (lf 13356277897) (lf 13356277897)) (node (lf 61029942616135) (lf 1144039658134306916) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522871) (lf 7453178237092054122508) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3359091) (lf 6125039693076896153626) (lf 188423)) (node (lf 1908903) (lf 954846691403137048) (lf 1908903) (lf 1908903)) (node (lf 7449731147) (lf 125351842578484) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485263) (lf 134702523662358) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 29139004497941) (lf 85767678558219) (lf 8781695107665167712298) (lf 29139004497941)) (node (lf 135801968320663) (lf 7822257242551085383708) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1026922976333447226) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360888) (lf 1130517866820010022) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6789122479188201341064) (lf 981884780365135883) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13624713411) (lf 981886979388424236) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 119854284357718) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293455) (lf 7010456377123196321800) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 7822122132363240767512) (lf 1318945) (lf 1318945)) (node (lf 15638143113) (lf 918834384642424884) (lf 15638143113) (lf 15638143113)) (node (lf 9076870068535266394310) (lf 1130491476527284232) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 1044936278015803404) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 3383707) (lf 828755800662294560) (lf 221195)) (node (lf 90068884532267569981440010) (lf 1008889886931681304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396644407632502292496) (lf 8633913996089433210934) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811091) (lf 1130491477735243802) (lf 811091) (lf 811091))) (node (node (lf 7822122132367603810436) (lf 5771722763) (lf 1071965575314260038) (lf 7822122132367603810436)) (node (lf 1531963) (lf 9371900838335818137628) (lf 1531963) (lf 1531963)) (node (lf 123709622493337) (lf 8634112156672061128762) (lf 123709622493337) (lf 123709622493337)) (node (lf 1941725) (lf 138001998348358) (lf 1941725) (lf 1941725))) (node (node (lf 120407060603027) (lf 1053944576446644282) (lf 120407060603027) (lf 120407060603027)) (node (lf 11953940561512599404548) (lf 1117004865827602476) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778806307) (lf 1117021358502264918) (lf 6778806307) (lf 6778806307)) (node (lf 3522841) (lf 8560054936911655288840) (lf 3522841) (lf 3522841))) (node (node (lf 10805813401) (lf 1026904284635430936) (lf 10805813401) (lf 10805813401)) (node (lf 120410416455883) (lf 1026922976333217844) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257893) (lf 1103500665089097736) (lf 15638257893) (lf 15638257893)) (node (lf 3391829) (lf 936849887495585812) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 6125012669280108625942) (lf 286725)) (node (lf 1335331) (lf 1143997876691894296) (lf 1335331) (lf 1335331)) (node (lf 129206509461699) (lf 1144016568389681204) (lf 129206509461699) (lf 129206509461699)) (node (lf 1908965) (lf 1130485979237498892) (lf 1908965) (lf 1908965))) (node (node (lf 80999653353768227677749252) (lf 9060122635) (lf 909828290536620064) (lf 80999653353768227677749252)) (node (lf 128655344099490) (lf 1026904285441196056) (lf 128655344099490) (lf 128655344099490)) (node (lf 15101206735) (lf 9371864823832450269238) (lf 15101206735) (lf 15101206735)) (node (lf 2056437) (lf 138001058578458) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 126450682658827) (lf 972891881070067792) (lf 1237015)) (node (lf 105015911276715) (lf 85769423863836) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711884953) (lf 9371999934020294885434) (lf 16711884953) (lf 16711884953)) (node (lf 210015244697662) (lf 134704671424600) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 981871590655615122) (lf 1117004866834595916) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 15369543875) (lf 1026937269984591916) (lf 15369543875) (lf 15369543875)) (node (lf 15504023779) (lf 8412724223781565628506) (lf 15504023779) (lf 15504023779)) (node (lf 3293467) (lf 936849886690279432) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335443) (lf 3440993) (lf 8781388851895389683734) (lf 1335443)) (node (lf 1351717) (lf 8412535036313332006936) (lf 1351717) (lf 1351717)) (node (lf 1495239061920055308) (lf 1053958868151468084) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 129207851638955) (lf 1130485979774369812) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695879) (lf 954846692946640920) (lf 8781587015776552484896) (lf 1695879)) (node (lf 3557187619) (lf 954848888547016732) (lf 3557187619) (lf 3557187619)) (node (lf 981901281160872082) (lf 9150566945342316298294) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007269) (lf 138001058627616) (lf 2007269) (lf 2007269))) (node (node (lf 819742003734659206) (lf 116553870114827) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216672815) (lf 100059182432300) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853205) (lf 9372062994310682837068) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 1130534361642156102) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682651) (lf 1008926169741606923) (lf 121506840682651) (lf 121506840682651)) (node (lf 56630687948871) (lf 1035947767908483116) (lf 56630687948871) (lf 56630687948871)) (node (lf 1603338648727093284) (lf 1035951067114553440) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244331) (lf 8781316788803793485836) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 7674701301061115166742) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 8486421091800106762264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 119854284357684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856897103) (lf 1103509461987557396) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013707411) (lf 85770967023644) (lf 1044936279760633894) (lf 12013707411)) (node (lf 34638307581975) (lf 1008892084880834588) (lf 34638307581975) (lf 34638307581975)) (node (lf 9002984002601856041108) (lf 1116992771199991862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 1130507971080994852) (lf 17114783975) (lf 17114783975))) (node (node (lf 84122774184073) (lf 9060614196) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564833) (lf 100061329932332) (lf 1564833) (lf 1564833)) (node (lf 17114554527) (lf 9150611997831264501844) (lf 17114554527) (lf 17114554527)) (node (lf 3260681) (lf 828744803935240200) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 1144039658134208523) (lf 4228112407) (lf 4228112407)) (node (lf 14564253833) (lf 1053968763756265516) (lf 14564253833) (lf 14564253833)) (node (lf 61029808136231) (lf 9372063008604333998182) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 7305631306099873546252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3375481) (lf 7674566195271317061658) (lf 1368199)) (node (lf 12416491657) (lf 1026904284635775000) (lf 12416491657) (lf 12416491657)) (node (lf 16040730831) (lf 1117019159478976564) (lf 16040730831) (lf 16040730831)) (node (lf 139654017630414) (lf 1130511268676403222) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 83417800140907063963435012) (lf 9060122668) (lf 1044939579503476798) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 9150422815860589019164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882073) (lf 8634058113476532584506) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056427) (lf 1130507971483648042) (lf 2056427) (lf 2056427))) (node (node (lf 7969822190145161560200) (lf 100064618741814) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15235375299) (lf 102262098051116) (lf 15235375299) (lf 15235375299)) (node (lf 15101272225) (lf 123152819290198) (lf 15101272225) (lf 15101272225)) (node (lf 3277077) (lf 828750301493461000) (lf 3277077) (lf 3277077))) (node (node (lf 10625473221738958618640) (lf 702645112269930520) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1044953874766020744) (lf 1026920777309929524) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 9076870067985174806694) (lf 134702523547656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375437) (lf 828747003763834900) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3539287) (lf 8559982887014198624278) (lf 548875)) (node (lf 6644080675) (lf 954846689523826712) (lf 6644080675) (lf 6644080675)) (node (lf 1053955576194228418) (lf 1008918473160097844) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030076604459) (lf 1130494775330652172) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10470137988) (lf 123154362793995) (lf 1071957877122252832) (lf 10470137988)) (node (lf 3020201997) (lf 1035911484695953432) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 954863184077553718) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 1130512368456482842) (lf 2056439) (lf 2056439))) (node (node (lf 47832446984211) (lf 7516553227) (lf 1071975470918910040) (lf 47832446984211)) (node (lf 1126004372998078618) (lf 8412724189696705167388) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 190221619183690) (lf 9150539935839179931724) (lf 190221619183690) (lf 190221619183690)) (node (lf 17114783983) (lf 134706147819630) (lf 17114783983) (lf 17114783983))) (node (node (lf 1286173) (lf 1008922873824018516) (lf 1286173) (lf 1286173)) (node (lf 15369609413) (lf 1117009263874179116) (lf 15369609413) (lf 15369609413)) (node (lf 15772475619) (lf 9150612001129799385178) (lf 15772475619) (lf 15772475619)) (node (lf 3244321) (lf 7674701293364533772296) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3375461) (lf 7969741119849947774998) (lf 1089541)) (node (lf 55528357404677) (lf 7822257240352062128152) (lf 55528357404677) (lf 55528357404677)) (node (lf 114912724082829) (lf 119852807929908) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224435015574619766954) (lf 1103472078591655956) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 2214731789) (lf 83568655269899) (lf 972878685588357156) (lf 2214731789)) (node (lf 12550856883) (lf 1026906483658686492) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 9150593966940080570422) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 1130511269347491872) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346069) (lf 119852807651335) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325111) (lf 5771788332) (lf 12819325111) (lf 12819325111)) (node (lf 15101305037) (lf 1035944469373567060) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 1130531063778312272) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 1053965467167572064) (lf 121506572181645) (lf 121506572181645)) (node (lf 13893165251) (lf 1144034160575987756) (lf 13893165251) (lf 13893165251)) (node (lf 130307497435301) (lf 8634112179761805312100) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391789) (lf 7010438364923710062604) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 8560181045397803286550) (lf 11074117765)) (node (lf 127005875298467) (lf 9371864807339775852568) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 1035951066443415604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324327) (lf 1130488178931875862) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161207443) (lf 85765396856843) (lf 891813892698193962) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 85769423585308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 47834326425623) (lf 8265060181606887161914) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 1130534359360454692) (lf 2039929) (lf 2039929))) (node (node (lf 119307280507017) (lf 136347495333899) (lf 119307280507017) (lf 119307280507017)) (node (lf 2105505) (lf 1053942375476805676) (lf 2105505) (lf 2105505)) (node (lf 1144037465285836958) (lf 9371981933915436531796) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3195149) (lf 8559964864919107715080) (lf 3195149) (lf 3195149))) (node (node (lf 1319071) (lf 1117021359509012586) (lf 1319071) (lf 1319071)) (node (lf 14027366537) (lf 128650377510956) (lf 14027366537) (lf 14027366537)) (node (lf 131407277777095) (lf 1103458883646619656) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260741) (lf 8781370831999322030092) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 972878684917268506) (lf 9739988966106397196292)) (node (lf 1908873) (lf 1116976278525362200) (lf 1908873) (lf 1908873)) (node (lf 1695943) (lf 1144042956669141044) (lf 1695943) (lf 1695943)) (node (lf 202317723713640) (lf 1130514567211335702) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 117108257235091) (lf 102263641554988) (lf 972885284000301124) (lf 117108257235091)) (node (lf 16711622839) (lf 8043735265026314502172) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769369) (lf 8634085135074296856634) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056429) (lf 1130517867088445482) (lf 2056429) (lf 2056429))) (node (node (lf 85231410240267290920763402) (lf 954865381221548043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042021443) (lf 112155958018092) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961569) (lf 1053967664244621398) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227927) (lf 828752500516749320) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884619280) (lf 819738698689380376) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 58829174317131) (lf 1116992771199516724) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642343) (lf 1103489669972656136) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490125) (lf 828753600833699860) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 7010483406417541988374) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1026904284635496472) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 112157702848564) (lf 1679437) (lf 1679437)) (node (lf 1630363545428901930) (lf 1130507969470382092) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112160656171140) (lf 83565836697611) (lf 8560145022098342395936) (lf 112160656171140)) (node (lf 7449468971) (lf 9371999915328597213208) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 1008906378532274230) (lf 5839151123) (lf 5839151123)) (node (lf 2056419) (lf 1130531060154433562) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546404981246148614) (lf 139646432804875) (lf 8781695132953935151192) (lf 84023517546404981246148614)) (node (lf 483373) (lf 9150611967044938924060) (lf 483373) (lf 483373)) (node (lf 1558295504352788506) (lf 9150566957436944203852) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 9445881521099734106302) (lf 1130514569895690302) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15944730714125) (lf 123154362794070) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543813) (lf 125351037157420) (lf 15369543813) (lf 15369543813)) (node (lf 15772442787) (lf 9150639022727563657306) (lf 15772442787) (lf 15772442787)) (node (lf 3162407) (lf 5903624713299868942348) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 882806692101259286) (lf 4630585349)) (node (lf 15369281669) (lf 8486340027006813945880) (lf 15369281669) (lf 15369281669)) (node (lf 121509793849485) (lf 128649974693940) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 1130496974890811412) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 1026904286984699928) (lf 8781695104366632828964) (lf 5436088337)) (node (lf 12550824083) (lf 1116978477548273692) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 9150611981338590085174) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800663) (lf 1103496268653133856) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619751945) (lf 125353386082356) (lf 18143619751945) (lf 18143619751945)) (node (lf 17114325175) (lf 126450682724396) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 1144030862041071700) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 5460866824533992112136) (lf 3449251) (lf 3449251))) (node (node (lf 990878240020267148) (lf 1117015860944044043) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14027382981) (lf 123152819290156) (lf 14027382981) (lf 14027382981)) (node (lf 9003074083391570215076) (lf 1053967664647323748) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359031) (lf 5903651734897633214476) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 8560262110191096102934) (lf 13221798021)) (node (lf 11208532105) (lf 8412670144302153367576) (lf 11208532105) (lf 11208532105)) (node (lf 5436465223) (lf 1144037459110920244) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 1103473178237517846) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 954848891969896476) (lf 1071957877793341482) (lf 1220629)) (node (lf 105015642742935) (lf 7822239228152575868956) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 8265096210403906191418) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307046488) (lf 1130507971215212582) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 119309428007061) (lf 954863182198259723) (lf 119309428007061) (lf 119309428007061)) (node (lf 5033730115) (lf 918836583665713196) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 1117009263874408532) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211535) (lf 6125012661583527231496) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 702645108243398680) (lf 12819095703) (lf 12819095703)) (node (lf 15638143185) (lf 139646433361964) (lf 15638143185) (lf 15638143185)) (node (lf 135805726941383) (lf 1103466580228128776) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227975) (lf 909828289194442764) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122437) (lf 3219847) (lf 7305658338692754096160) (lf 1122437)) (node (lf 32438747488291) (lf 8412724187497681911832) (lf 32438747488291) (lf 32438747488291)) (node (lf 62128917192781) (lf 7527109351664846848054) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 1130522263792844822) (lf 974947) (lf 974947))) (node (node (lf 117108257235077) (lf 112155286667275) (lf 936857586492899398) (lf 117108257235077)) (node (lf 2039993) (lf 8634031075386093895708) (lf 2039993) (lf 2039993)) (node (lf 12691900407449987481624) (lf 1026922977138868282) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 2105565) (lf 138001461477438) (lf 2105565) (lf 2105565))) (node (node (lf 102815008792731) (lf 1026922978682372154) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042021381) (lf 1035940071326973996) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 126451354222678) (lf 6913040483) (lf 6913040483)) (node (lf 3408153) (lf 7305658325498614562824) (lf 3408153) (lf 3408153))) (node (node (lf 123705863954589) (lf 83568655433752) (lf 123705863954589) (lf 123705863954589)) (node (lf 99739700883462732043010058) (lf 102260353220660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621361844068098148) (lf 1130514566271811592) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3260753) (lf 882806691967041556) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 7969714098252183502870) (lf 1597573)) (node (lf 15235080355) (lf 1116976278525083672) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 981901273039798324) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900334283) (lf 1130514566540247052) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 385055) (lf 819738704125280280) (lf 7674737335355692335136) (lf 385055)) (node (lf 11142328850567594852390) (lf 85765396987932) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14295916739) (lf 1116992771199778870) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 1103473178908606496) (lf 1859763) (lf 1859763))) (node (node (lf 6715326495144419672198) (lf 102258474123275) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 368669) (lf 1053928082228723740) (lf 368669) (lf 368669)) (node (lf 14698569883) (lf 1035940071998275660) (lf 14698569883) (lf 14698569883)) (node (lf 17249018081) (lf 1130534361105285182) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830093) (lf 9060614230) (lf 2214830093) (lf 2214830093)) (node (lf 125908377182341) (lf 136347495612460) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339076) (lf 9372063002007264231514) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3309863) (lf 7010429357724455305228) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3228009) (lf 972878684648833046) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 9371783742546483036184) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121510062301325) (lf 1008926169741606964) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574827) (lf 1130507970007253012) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3422724115) (lf 83570400100359) (lf 891813892429758502) (lf 3422724115)) (node (lf 3557072917) (lf 918820090991247388) (lf 3557072917) (lf 3557072917)) (node (lf 119311307415701) (lf 9371981917422762115126) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 1130534359092019232) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573015638421454868) (lf 128649974415367) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 140200551866527) (lf 139646432870444) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101288607) (lf 1008922872280514644) (lf 15101288607) (lf 15101288607)) (node (lf 3383707) (lf 7969660047360073564168) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 125353386180708) (lf 2214846487) (lf 2214846487)) (node (lf 14564335815) (lf 1053967664244621356) (lf 14564335815) (lf 14564335815)) (node (lf 61029942616103) (lf 9372063007504822370404) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244351) (lf 6125039685380314759180) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 3391859) (lf 828750302701420570) (lf 319495)) (node (lf 12416508041) (lf 9150539907251877609496) (lf 12416508041) (lf 12416508041)) (node (lf 7449731143) (lf 1117018059967332404) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 138001058545686) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190542357) (lf 981870486713761803) (lf 891817192172601406) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 837755298369716252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 1035930175722405946) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812229816) (lf 1130531060959739942) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7969714099905612644488) (lf 1008906381149601846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13624729795) (lf 1008908577555300396) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 1117012562409111638) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326223) (lf 7674539163777948139528) (lf 3326223) (lf 3326223))) (node (node (lf 53328528793625) (lf 702645110525100056) (lf 53328528793625) (lf 53328528793625)) (node (lf 1044953874766020804) (lf 954863182198259764) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9076870068535266394278) (lf 1103472077786349576) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162443) (lf 8560262104693537964044) (lf 3162443) (lf 3162443)))) (node (node (node (lf 352267) (lf 3408255) (lf 7674611234566125731872) (lf 352267)) (node (lf 129205167022243) (lf 9150593950447406153752) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396716465226540220432) (lf 837769593765707830) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 811059) (lf 1130493676758532122) (lf 811059) (lf 811059))) (node (node (lf 954848893111279762) (lf 119852807585803) (lf 936859785516154954) (lf 954848893111279762)) (node (lf 4228341803) (lf 981870486714236956) (lf 4228341803) (lf 4228341803)) (node (lf 16711885013) (lf 1035930176393625658) (lf 16711885013) (lf 16711885013)) (node (lf 1153058959936815324) (lf 134703731900490) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 120409073885339) (lf 1053944574500093963) (lf 120409073885339) (lf 120409073885339)) (node (lf 11953940565910645915652) (lf 1144026463994478636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181492323) (lf 1144042956669141078) (lf 7181492323) (lf 7181492323)) (node (lf 3162395) (lf 855785093397463048) (lf 3162395) (lf 3162395))) (node (node (lf 123705863938201) (lf 1035911484024389656) (lf 123705863938201) (lf 123705863938201)) (node (lf 129206509478091) (lf 1035930175722176564) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712016103) (lf 1103509461182251016) (lf 16712016103) (lf 16712016103)) (node (lf 3424597) (lf 972878684514615316) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 828747003898052630) (lf 548869)) (node (lf 2617548835) (lf 819738698689445912) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 954875276826345524) (lf 129207314800843) (lf 129207314800843)) (node (lf 2040041) (lf 1130488178260787212) (lf 2040041) (lf 2040041))) (node (node (lf 81000833945388945089052676) (lf 102263641554955) (lf 936849888300892192) (lf 81000833945388945089052676)) (node (lf 3020251173) (lf 9150611964845915668504) (lf 3020251173) (lf 3020251173)) (node (lf 15101206733) (lf 954863182332723254) (lf 15101206733) (lf 15101206733)) (node (lf 2007267) (lf 1130507970409906202) (lf 2007267) (lf 2007267))) (node (node (lf 30238247673875) (lf 128649974349831) (lf 1044949475108126800) (lf 30238247673875)) (node (lf 105015911276699) (lf 1116978477548617756) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454554264) (lf 1116994970223247418) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 210015244632126) (lf 138003206307928) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 981886983952629915) (lf 116557292945492) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 117111747289283) (lf 1035944469373550636) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 8486529214475047567450) (lf 15772459235) (lf 15772459235)) (node (lf 3440925) (lf 972878683709308936) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3473761) (lf 828753600967917590) (lf 1597587)) (node (lf 55528357404707) (lf 819738702581776408) (lf 55528357404707) (lf 55528357404707)) (node (lf 114912724082885) (lf 116555749425204) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234498250) (lf 1130488178797658132) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1695903) (lf 954846689523597323) (lf 828753601907441700) (lf 1695903)) (node (lf 3959873587) (lf 85767678689308) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 8412724203990356328502) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 1103486373048336416) (lf 2007253) (lf 2007253))) (node (node (lf 1253401) (lf 5771788295) (lf 1253401) (lf 1253401)) (node (lf 69823216672799) (lf 102258474123308) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832853197) (lf 981901273039814740) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 1130517869235929162) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 1026943869403299936) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027664488512300269574) (lf 1053962166686400556) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130307497681061) (lf 9371981940512506298464) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260715) (lf 5903633720499123699724) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 8560172038198548529174) (lf 11074084997)) (node (lf 12282290339) (lf 8633995044390051610648) (lf 12282290339) (lf 12282290339)) (node (lf 8117504253868195217548) (lf 1117012562409111604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856897071) (lf 1130531059751780372) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161191059) (lf 85764859985931) (lf 1071957877524906022) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 1026906483658752028) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002017000365523092) (lf 1144014369366868022) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 1130512369127571492) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307280507029) (lf 7516618763) (lf 119307280507029) (lf 119307280507029)) (node (lf 2105535) (lf 981884780365135916) (lf 2105535) (lf 2105535)) (node (lf 139653010899150) (lf 8634112170965712289876) (lf 139653010899150) (lf 139653010899150)) (node (lf 3293449) (lf 7305586267904576503816) (lf 3293449) (lf 3293449))) (node (node (lf 10805829787) (lf 126452897808486) (lf 10805829787) (lf 10805829787)) (node (lf 15637995657) (lf 126451354222636) (lf 15637995657) (lf 15637995657)) (node (lf 108203214782563847118798918) (lf 1117021358502314090) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178821) (lf 7453205258689818394636) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3408249) (lf 828753601236353050) (lf 1630343)) (node (lf 15637880997) (lf 1035911484024733720) (lf 15637880997) (lf 15637880997)) (node (lf 13893198023) (lf 1144040757645852724) (lf 13893198023) (lf 13893198023)) (node (lf 1144045712696983758) (lf 1103490770423824406) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83418980732527781374738436) (lf 3490021387) (lf 1071961177267748926) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 8486421093999130017820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 981886980865081402) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056411) (lf 1130511270018580522) (lf 2056411) (lf 2056411))) (node (node (lf 1269787) (lf 100063074762763) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 1116994970222805036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17248821457) (lf 1117015860944044118) (lf 17248821457) (lf 17248821457)) (node (lf 3326229) (lf 7010483398720960593928) (lf 3326229) (lf 3326229))) (node (node (lf 87046200935750735069642768) (lf 9150287705672744402968) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1044953874766004360) (lf 1035927976698888244) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1908841) (lf 138001058430984) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 828750302298767380) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 6051252714582900473878) (lf 286739)) (node (lf 2886000675) (lf 83568655499288) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173398221003) (lf 1026932871938015284) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 58830516477995) (lf 1130496974353940492) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112160656171140) (lf 702645113813434392) (lf 7305766425083811184672) (lf 112160656171140)) (node (lf 1351104630041640972) (lf 9150620972045170425880) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107603027) (lf 9150539923744552026166) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 1130514567479771162) (lf 2023651) (lf 2023651))) (node (node (lf 47832447049751) (lf 136347495268359) (lf 1071984267011932264) (lf 47832447049751)) (node (lf 1126004372998013082) (lf 9150593952646429409308) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 190221619183642) (lf 9371900864724097204300) (lf 190221619183642) (lf 190221619183642)) (node (lf 140204310388927) (lf 138004682702958) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888236565) (lf 116555749425163) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931077) (lf 1144030862041055276) (lf 13758931077) (lf 13758931077)) (node (lf 15504007363) (lf 8634112174264247173210) (lf 15504007363) (lf 15504007363)) (node (lf 3277089) (lf 8560199052099731406856) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3391845) (lf 8560036930209727168534) (lf 872488965)) (node (lf 55528894275589) (lf 837753099346460696) (lf 55528894275589) (lf 55528894275589)) (node (lf 121509793849541) (lf 123151745466420) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224444022773874507946) (lf 1130493676355878932) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5435957261) (lf 981868287690473483) (lf 1044936279626416164) (lf 5435957261)) (node (lf 12282388643) (lf 1035913683047645212) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522516036) (lf 9371954895824997842998) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147479) (lf 1103490771094913056) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768329) (lf 119852807651339) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819325087) (lf 119852807651372) (lf 12819325087) (lf 12819325087)) (node (lf 15101304989) (lf 1053958868151484500) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 1130534362313244752) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 123154362925152) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503777987) (lf 1026943867054456876) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229124) (lf 1035953266137808996) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506477) (lf 7305586270103599759372) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 8781541974282720559126) (lf 13221601413)) (node (lf 1035927981061849222) (lf 954846689658306584) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898083468) (lf 1053965465221333044) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076833839) (lf 1103469879702585366) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013756563) (lf 819740897712504843) (lf 936849888971980842) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 1116978477548339228) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 65426780905495) (lf 8633995063081749282874) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693419988264484952) (lf 1130496976098770982) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 88520954912905) (lf 139646432870407) (lf 88520954912905) (lf 88520954912905)) (node (lf 140750240546976) (lf 100063074762796) (lf 140750240546976) (lf 140750240546976)) (node (lf 139653010800798) (lf 1053958868554301524) (lf 139653010800798) (lf 139653010800798)) (node (lf 3244301) (lf 8781325793804024987656) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 136348502524016) (lf 10671579287) (lf 10671579287)) (node (lf 15638143173) (lf 1117021358502264876) (lf 15638143173) (lf 15638143173)) (node (lf 135805324288199) (lf 1103463281693196296) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342661) (lf 828753600296828940) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188959098322862084) (lf 3506553) (lf 1044936278955327514) (lf 1188959098322862084)) (node (lf 1044936279761125512) (lf 1143997876692238360) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16040714439) (lf 136347495825460) (lf 16040714439) (lf 16040714439)) (node (lf 202317723713616) (lf 1103496267982045206) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 117108525670547) (lf 102258474057739) (lf 1044942878038360132) (lf 117108525670547)) (node (lf 12416639129) (lf 8265096193911231774748) (lf 12416639129) (lf 12416639129)) (node (lf 12691792317210438565912) (lf 1008908578629353530) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2056413) (lf 1130531061228175402) (lf 2056413) (lf 2056413))) (node (node (lf 85232590831888008332066826) (lf 102263641784378) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 981896874993221676) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 125351842578518) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277079) (lf 7010501413119470108680) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164750401552) (lf 837753097467297816) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 50032947060803) (lf 1144014369366392884) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642341) (lf 1103490769484300296) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178833) (lf 7305658332095684329492) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 7305631311597431685142) (lf 1106053)) (node (lf 15235063971) (lf 1035911484024455192) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 1117004865827602484) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630361895557480490) (lf 1103489670241091596) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253969) (lf 83566373568519) (lf 8781505950983259668512) (lf 253969)) (node (lf 4228243495) (lf 1116976278525575192) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 1026920777310191670) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 1130534358689366042) (lf 2056403) (lf 2056403))) (node (node (lf 100615582834835) (lf 100064618266676) (lf 100615582834835) (lf 100615582834835)) (node (lf 483357) (lf 8634112140179386712092) (lf 483357) (lf 483357)) (node (lf 14832853195) (lf 8486529206778466173004) (lf 14832853195) (lf 14832853195)) (node (lf 17249067257) (lf 1130517868430622782) (lf 17249067257) (lf 17249067257))) (node (node (lf 1946378261) (lf 123151745466379) (lf 1946378261) (lf 1946378261)) (node (lf 125908377247941) (lf 126450683002924) (lf 125908377247941) (lf 125908377247941)) (node (lf 8634112179769926238370) (lf 9371999951612480929882) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211559) (lf 6051198665889813790732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3408231) (lf 891813891356016662) (lf 1409392645)) (node (lf 125355399856260) (lf 8633913979596758794264) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871693) (lf 7516897332) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307833233612) (lf 134702523645972) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1204243) (lf 1026904284635267083) (lf 828755801064947750) (lf 1204243)) (node (lf 837769598262853778) (lf 1144000075715149852) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307530389) (lf 9371972910223507357750) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800631) (lf 1130517866417356832) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233365) (lf 125351036878859) (lf 48930482233365) (lf 48930482233365)) (node (lf 17114325151) (lf 128649974415404) (lf 17114325151) (lf 17114325151)) (node (lf 8265136760400524181660) (lf 981901274516242516) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3482023) (lf 5534689829625983565832) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489035404) (lf 1144037459715145824) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14564253893) (lf 1117015860944044076) (lf 14564253893) (lf 14564253893)) (node (lf 9003074085041038983332) (lf 9371999957110039068772) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408183) (lf 6272586616372495335436) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3482023) (lf 8781623039076013375510) (lf 1105927)) (node (lf 1515687) (lf 8486457120597125791768) (lf 1515687) (lf 1515687)) (node (lf 7449747535) (lf 1035953265466703924) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485287) (lf 1130494776001740822) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46731190509587) (lf 954848888546885643) (lf 8781505956480817807402) (lf 46731190509587)) (node (lf 135802505322663) (lf 819740899860201500) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104419557713690646) (lf 954865383100809274) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136904835801273) (lf 1130512369261789222) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 119307817394313) (lf 100064618528822) (lf 119307817394313) (lf 119307817394313)) (node (lf 5033746499) (lf 954865381221548076) (lf 5033746499) (lf 5033746499)) (node (lf 193520556769360) (lf 1144030862041284692) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244303) (lf 6272586614173472079880) (lf 3244303) (lf 3244303))) (node (node (lf 1302679) (lf 6862891440528599253016) (lf 1302679) (lf 1302679)) (node (lf 14564335753) (lf 1144050653250650156) (lf 14564335753) (lf 14564335753)) (node (lf 131407143297191) (lf 1130488177992351752) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 936849886958714892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253513) (lf 3416479) (lf 7674593220167616217120) (lf 1253513)) (node (lf 90067113590792198824411146) (lf 8486511163792654336024) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750395921) (lf 8043618185729653817398) (lf 53331750395921) (lf 53331750395921)) (node (lf 974931) (lf 1103509462121775126) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 116553870049291) (lf 972886383511928902) (lf 117108525670533)) (node (lf 16711622809) (lf 954848890426392604) (lf 16711622809) (lf 16711622809)) (node (lf 15101272277) (lf 9150611983537613340730) (lf 15101272277) (lf 15101272277)) (node (lf 2007277) (lf 134703329247300) (lf 2007277) (lf 2007277))) (node (node (lf 120407194837147) (lf 1026922976333217803) (lf 120407194837147) (lf 120407194837147)) (node (lf 11953940565911115702338) (lf 1053954470104891436) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7181475939) (lf 1117019159478976598) (lf 7181475939) (lf 7181475939)) (node (lf 3424537) (lf 7674593206973476683784) (lf 3424537) (lf 3424537))) (node (node (lf 10805829785) (lf 981868287690637336) (lf 10805829785) (lf 10805829785)) (node (lf 99740291179273090748661770) (lf 981886979388424244) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835916005) (lf 1103496267042521096) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342673) (lf 891813891221798932) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 8781370837496880168982) (lf 1204359)) (node (lf 12013887651) (lf 1143997876691959832) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104516) (lf 1008922871206674484) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130307900137643) (lf 1130517865075179532) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 647199) (lf 837753102634795032) (lf 7674755349754201849888) (lf 647199)) (node (lf 1466419) (lf 819740897712635932) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1144014369366655030) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 1130494776672829472) (lf 1728691) (lf 1728691))) (node (node (lf 711652314142883974) (lf 112155286732807) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564735) (lf 9371999917527620468764) (lf 1564735) (lf 1564735)) (node (lf 14698504347) (lf 9150621000632472748108) (lf 14698504347) (lf 14698504347)) (node (lf 2105593) (lf 1130534361507938372) (lf 2105593) (lf 2105593))) (node (node (lf 10477894764999764770828) (lf 136348502523990) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8412670172895966150788) (lf 139646433148972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339044) (lf 8486529217773582450784) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3326247) (lf 7305577262904345001996) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 1044936278686892054) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 918817892639277080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323533) (lf 1026940568519524404) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929871) (lf 1130511268542185492) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812127763) (lf 83571944325144) (lf 909828290939273254) (lf 1812127763)) (node (lf 1387137825643986964) (lf 954848888547082268) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330671253) (lf 1053942375879884854) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114800375) (lf 1103473179177041956) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573011789929414664) (lf 128651921014836) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019321196298398) (lf 837769590141796396) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 17114603727) (lf 9150593983432754987092) (lf 17114603727) (lf 17114603727)) (node (lf 3178761) (lf 5903633718300100444168) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 125351842578443) (lf 4228128799) (lf 4228128799)) (node (lf 15638077639) (lf 125351842578476) (lf 15638077639) (lf 15638077639)) (node (lf 57731273252903) (lf 9150639029324633423974) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277119) (lf 6272613637970259607564) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3424627) (lf 7010483408616565243930) (lf 581639)) (node (lf 1515685) (lf 9371900836136794882072) (lf 1515685) (lf 1515685)) (node (lf 14027448523) (lf 1144039658134208564) (lf 14027448523) (lf 14027448523)) (node (lf 139654017663206) (lf 1103486372377247766) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46732801155093) (lf 1008892087498440732) (lf 909831590682116158) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 8264979100320919928860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 102262098280506) (lf 48934106603545) (lf 48934106603545)) (node (lf 9187586568371679461560) (lf 1130534359494672422) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7969822190145161576596) (lf 1008906378532012043) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14161600707) (lf 1026922976333217836) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 1144034160575987798) (lf 15101305041) (lf 15101305041)) (node (lf 3178773) (lf 6051252706886319079432) (lf 3178773) (lf 3178773))) (node (node (lf 53328528777241) (lf 8264843990133075312664) (lf 53328528777241) (lf 53328528777241)) (node (lf 972891882010476680) (lf 100061329932340) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 8781695141208057757862) (lf 1103473177297993736) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195211) (lf 5903633724897170210836) (lf 3195211) (lf 3195211)))) (node (node (node (lf 614411) (lf 3441023) (lf 855785095008075808) (lf 614411)) (node (lf 12483649698) (lf 9371954879332323426328) (lf 12483649698) (lf 12483649698)) (node (lf 12396716473473078771728) (lf 9150422830154240180278) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 679987) (lf 1130494776270176282) (lf 679987) (lf 679987))) (node (node (lf 954846693886673028) (lf 123154362794028) (lf 972888582535184458) (lf 954846693886673028)) (node (lf 4228341787) (lf 1008892084881113116) (lf 4228341787) (lf 4228341787)) (node (lf 14564368537) (lf 9371981919621785370682) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 138002266783818) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 102263641997370) (lf 120409073901723) (lf 120409073901723)) (node (lf 11953940565911115702276) (lf 116554004594732) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6913024035) (lf 136347495825494) (lf 6913024035) (lf 6913024035)) (node (lf 3195163) (lf 882806691161735176) (lf 3195163) (lf 3195163))) (node (node (lf 15100813469) (lf 1053925882802307096) (lf 15100813469) (lf 15100813469)) (node (lf 120410282221763) (lf 1053944574500094004) (lf 120410282221763) (lf 120410282221763)) (node (lf 1908967) (lf 1130534357481406472) (lf 1908967) (lf 1908967)) (node (lf 3473749) (lf 1044936278552674324) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p38758 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc548a5897b146e475493e81d124a60b8c1258d0119f6197c93a4a3792f60c5474283451cf61b9437482f304d2499c6eb8a3692f70c5434286950dda1b94374897b1d0a097c1358e7d0b6233cc1158bfe92f7340c37286e912f61b9c37786eb0dda0d3c0e38d01030e47fc05481ff19da118c234844b1e0611d46674d038d0a1a5437686e50dd2097c13585b119e60bd46818bff1d9634026ebce4d025e375a940c6b50e0949fe78a845b1e3949f637186e924f7074419f5279806a01ba765c22b0bde3b2a93bc5eb226d47560e791d4a4eb190c8fa5273825e04ac71591ff1c0149c621d809090f321ec43c91b28ec31d8443a8740a4df3a043068e8ea4db11c4331526b88ca02a2934c4710a99499e37186e903aa0b4419f5265818647b2713d2651c4e38040c78e069c4f06640c88e26a4cb38ac73d81951c11494e37186e924a5498e75981bd1cd9493e9278e4d0376394290bc1b91d4206ec0de8e8123aa3962329d21700ba1d643cd80a10ca609123d0c8730f41498637386e51dd63474774525f90c61e6292ec12b0221496e3c6925990c61d0a92bc60d1db1495609781e4a4a70ba419f5251814e0cfa791c6e70dca34742078e1b085a3c8a927c1bd038239ea65fc6e50dc6330c65f86431971493676c85c51e411d3643a874c905b4494416524ba48e3c8a8f0c59f0d0247844165249809a023290dd21b0f3148ae02e922aa48f11b4912524583760644050808724871d4c439874aa483013c048523f8086023291ecaaf159208ac5884cff8dd21b943718cff0c7a33ea91dc043008a06d290ac63d178d477e8a28e088f2b117c8ef473388b61174790472f8fb60284399875c8e4b1e543ce87250e5e1cfc3ec9214a473118c05452378eae028290ad21500dd48d605083a90eae48ce43187d4a4631e7440f87d8a45f017402f8ed6a45b0814142522b841e08fa914c3570751477e37386e523bd489e0128284a44b1b9c3718550a44701ac0018110a443183477f521f88be02a290cd21901414876431876ca437218c3ab52198eb2485e2e78110a42b001c1d452138c1a39b2908c07b00fa3a02907c1a9238d48364398768a41706340c7808d009638ba904c05b006602c4097920780d6481605091cda39a1cfa901c84d0f053c7e104807d087610b478f8f2b00820d5400a51e7a3ce1e52900c1c1022147fe0d191eea3fb21cc3ca51fb90ea1dfa3e8c8730fa147e63bf91f790ea1d528fac3411e1d47ce3c481e6a3e302a422881e5014247343c451ef8dd21b9c0c348558d321a34031806505c621528f6c1d1237d1dbe3b7884d0f3547ae088806b23d31da48f3c8730e7d47963c591e390ea1d828f0c87b10b5477e216840ea3bb1cbc3ce51db90fa210e43b8842a3b302d40f251d78f3a0284397875aa3ab1ba437391cea3a71ba43728282a3a3083c11e51cf8192062a8e6c8730ea5472e37486e30f7547260c6818f0322392471091c7809602328e2cf251a3a3caa42ac6e90dc6028c19f47378e6e21528e1c6ab0e06449e89386cea38311cc22251bf8dd21b9c0c551bd88da1542894c6ab22511eee0ec833e8e771a9c1c585310981087639d87ba8437086c10e86a0a37712c48dcc8010da61ce639c886ea36f46a439ec73d10f146d60ef8558a3671aac38247b390ee1eca39ec73d10ca1b4a8d8c6c30d461c7c17686dca35f1aac36951ad842e00aa8d5c7fd096146a635b87048f6b21ec3da51a78aae46963fd88771045468e248850ea34301dc1f2519f82160b2a8cec6a305ea1b7242fc85f0d011ff643587fca3371b8c35f87148ef31ce43bc51998ff2205643d8814a32f07fc2b847358e6a1ee416551958d022064435885ea3271fe4402c87b10094646374830d061e0acc1404597804a009c2cb518f84420a028c6c6bd09c6462e08584d2a3131a54343913ca30f14c431a839708891266247849906f200543e388730e4546163198527080611128c1c7010cd621e443d884ea3031b3c8bfc55722fb21a44358824a2f71a942d786fb098145e638b86daa2ef12342575175842a084c1885173862245c610982809a4711b48ad4d1f86620c322b3c35d0acd3476233835d0825345e68b8d1b9a3617a42f78d1e9a37348c2f58d1c9a2f346c68c85ed1a2d1b8638e86e086231ba41885163a2c61b7a8b7c46d22db075c2a4516b8dc61c6c37e5169814e080a000c0070006000422a84cb074e044c3eb85cf909a1dba2e5c5cb0b9e1a828b3c0a50055085e10a82170d4145962348412a2c71afc2a3516188e202a28afc0c709494576231915b839a15228acc71f0dc1455e36086dea2ab07240a48202a2a714b422751518a021b828a7c6a30dc1453635186bf0db9452e37186e50dd234128a4c47b0fa2451e43987ee8acf119c205455f8ace157c37e5143839a080c39085610df9152e1ad91428a8f152c0538546a28b07342b484630a99450e213845f0815450635884ed0da544fe34b8689227b14d437e513b843209fa89cc3f10c2944de368859f226b219c417c877105d44ce29686fca2631a7c34881cf03a20b82897c3f10a2544b606380d1036144ae24280a8a2531b44381912790ca449643d8878a2471abc27286d2a24303440c2511fa23e34f426e8d64a23f13842738d30a23b1ac4369511b893a127c01551198432093a88bc4910a19) (ReplayFast.packedGroup 6 0x340e0e9832b24ea484495d81b900b24adc72680a10ea621cc3c48d03039a3a847738e650ea621cc39f832b24ea01640c6924925663b02681c1cd256e340c93c920b8606074c195927524224aec0dc8059256e3934050875510ea1dfc3a988730e7e09440378003005e00cc0b68e9b2416382a709c0591c254a6e02c802d00dd49e6195927503a649164bd926f1d2d48b630683f89ccb0cac93a81b91cc93b9e19592751d42074c74081b91c1e0644732c1d724aa3962726c2932459340e95d92b703a60cac93a92110372029c02c86e70dca103c20984270f2a10546818ef11dce0a6c709ce050141340e1a8801d004e340a702c75310e61cfc02c92789a0707340e9832b24ea484495d81b900b20a4c050875310e61f1c39f874b0dde06cc6818ead1c1200d41bc808700da129c713812701f5340e0eb82932576074c1959275242201646818e651c0a393401a92449a07074c195927524224aec0dc8059052602843a988730e7e04bc681929b1d15340e1818d030322095c70952bba56e0e84195927503a606e422e84550e663a5c77891f51e5e1e5478e81cd03ae38841818ebd1cf2064495cc12f1a054ade05392b58dc64ac63728662a53f49643f952998c1a09ec13c800f063a05b2939c6e30dca4a7a8f5c29306060044009817307e609ea8ebc1cd253139fe09792728e671ccc79284591e55395e0eb8e609c671d4c05047a5841e1d0a3cec79d05320a6c76a479d9dbe0a5c78e475b81421d4c439873f00dd1d0e8eb823e8ccf39e437386950d1a1b94374827b19f61e8c2f288751a3a1d54736845b01410cae3a181d71cae1d6c0e98e4d00f607647308297039a394405881b9014e016437386e30dca0cac11f85b90cce39e42e28e691a3a39b422d80a10eaa21d43d191d31cb20c0c306827a8eb71b943748205041e0a1472c432b83ae1d0c0e68e510162074c726807b1cae07647308297037201643ce881f0eb602843cc88630f7a1e9405386e30dca474c72c820f06060cac13d86510cc639e23a1c1b900b21d0c71992b1052e0b1473f81cd23d61e648e988631d421ef478852b3806601ba94cc6e70dca116c22e92989cff074c73f52b18e864a8e0e681d91d513b16003806e90bb21dc42e86809cff073473d4e338e86073474f4e0d86923b4a3a1c1d90e851da602c92a28e8704bc05881d3037201643a18e0d1d0e02fc94192730ed206340c888731c2a1cfc036924900663b12706c1b90e86383409780b1052e1dc2706c74303a604bc73f8ed5017e4ac49398e0d031a063c8e38e329e230c0c194474383a61d0c73f8ed50326074c73f812f016206e437286e91e214ac60e98e7f025e02c40dc86e50dd20644788cd0306060a0c7674d03817e01ec955816c8e8704bc05881b900b20b1477a8d03031a07943c688630e8601b4019825f1d89340e1628d0325623c44016802f011a3852788c1d31d0e02fc03d81db025e02c405380590dde1b9c37186eb0dca01b439f88730e4600541a884130a8e3c542b8835506ae3c441db8f12a563074c74380bf00f604bc05880a700b21b9c37186e5256201b439f88730e4600541a884130a8e3c542a992b2a56300b401780351c2a4ac478852b383a63a1c03d80b103720164036873f0e8621cc43187230f1a00540f3835525663c42681c6e50dd208141078d02a567063c0c88e3d1c2a012c958c43b011d4abe05892ad80b201ca955c6e70dc61dfc43a878b2553079c953c5530a8d4a962438570a54700cc03552a180b2481a8ddc05923754a7e2eb8666a53b016494dc03500d948b614d8ef0a44748247604ecd9d9a094c78751eb8dca1ba48e8823d245a3a823b8c0590ee2207c3ce823d001e00148f5477180b21d1c3b89222a437486c12152999d66347475847bf909a1efa94bc0bf038201f418182c502da4a0c90e8780a3ef005405091f70e4d4a4e9498e96a52b018c0eb811ea5270c0c7784785838601ec3c247cb90c61f2a3edc7c30fb51e16194816d0f82207c3c25243a4860282948c875251f1d5405051f9860602848fc816ca28f028423d91470ea54a3601880590162063c036876101c94a2e92d81e4a5131a5434686e30dca33ca943c30302d938be02c80ab250d380601780311c5e49247005287810a01b4942d2590e9d4a0e05f8110a4eb1b9437487a8a4e7016405881bd03ca0444933d21d0f191e9e42687a69c4b1b9c37481870dde46fc06181b7010247549398e25026a3942929c7f70f861d428e6c1fb03611ea610c82848e5b1ea400a881f0e5946ee8e6806ca297123c27591ba8e731ce44004f1ba2fa1562781c6ab0da13b2e43e881790ee205a434c86b10d13a563ad80a09d0b47547424dd7901620ac44147fb90ee1fea681c2851dc925ee4bd86990d1a1b8c3728d031bae3a548ea927d03a2494c171824b179a197c93a8bc49d2b25ec6818e7d86823a126ebc6e30dca2f42681cdd71d0e340c34286990d2a1a3437186ed0dca2f441918b4d05d22f3416f825104b6092c74a85b1178a17a45de4dd79a061a6434686e30dca47546eb825705ce39f45e88323169939f66eb826b1e361b9434a868504be1bb413585b105ea2f345de85ef179d375e8ea8d030d321a3437186e505c22f445a683231de9340e37286e916c533ce2ee85e1146f11bc331497b8d321a3437186e50dd2)) (q (ReplayFast.packedGroup 6 0x1d5443a877f0f46384c70e87a500f6070c02c80a10eae218c3ea875310e61cfc71381730b7609da713c0591d891e9670983a11c020a4c03d81c300b202843aa88750f461dfc70e8ed9249a1e9270ec3030526070c03d92989c271b8c3728e271c020a4c03d81c300b202843a988730fde1cfc04c86e70dc63874709841508324a6c2a8847101223882713d26d1e55387604c86e70dc6154470cc46308e23cba709c6e70dc64a9c23d4e019c0211a470d4e018132340c70087331c13019c70a4e019c020a6c0e1807b0132016437386e301421d5c43187d51c2649d47758e091c32386e04c92249c3349d42318eed032616ec12d8eee9c2738048e98e129c2b11b40544e13853601ec0e1805901421d5c43187d501321b9c3718eeb1d9e381c704d1bd1dd1381e04c86e70dc617140c98eed1c0b118c2a84e019a06474c7784771858a1dc2681c6e308e24ac2674c20f0b8a1d0a672c5bb19f5333e2f28ccb8b8a33ea58bc5bb04b63cb2396c25b0bb50fbe1f783451d6d194678983411df50fbe37386e508be05c60b8841287db1b9431e864319fe05a458b432ba3ea3c72044c02f011109e605883451d6509de12d8f288327114c02c922882e701641d44171804602a204cc6e30dca029c0e98171015602cc04c8e071d221e543319278813307340b880b101320d04752409982e202c40558e0901663adc3ca8eb3065649d475092b71d7a183437386e50dd23aa404c830306aa339475683ef0876333a04cc171016202ac70480b31d6e1e54759832b24ea3a8495b8ebd0c1a02640e992111d520c0c0eb8e51017e05cc1288e9a82e7016401982090e5a09ea0b8c32b03a6029c37386e504ee05c47468d1d24e649e20b8c1cd032609dc0e9832b24ea48440dc80a700b21b9c37186e50dd207640eb8e2704f205cc70c8d1d07da05c43bf88750eaa028471e927f060633a467292b90ca23af20b8c16f02e202fc1818e6087db029c195827703b2389c0e99275242206e402c8e051a0602820b9c27903ae07640c9827703a60cac93a92110372029c02c86e70dc61b94374818d1c2a384c70d8d1d1c7a49fc05f830319d233940b986510f023af470088630322114c1f687291c423cbc6658f1f1d99386e7928eb10e66115c0c88f229c27063470a8279014e0cac13b81d91c4e075c0c981d324ea48440dc80590dce1b9405087530eaa21cc43a873f0efe1e8c3ef8e131c36347472080bf02e60c0c7548f15025e38749164e419cc239b48f5922c9c2b09e4053832b04ee076471381d724ea381470a4279814e0cac93982791c3138fe1a08ee29c6b016470ec00700d9384e8e48ebc8ebb1d740504193839a09dc19581b9014e1b9c37281d903ae064c7138e131c6a386468e927324fe0c0c71e92b91c3938f673c845b1cd938660eb81d904ee074c1959275242206e47588e691c3204bc9554e35a4ea3ba49398e049c4f389c14982951e2649cc78e4e27a4ea3b9477492731c99384e0c981d703b209dc0e9832b24ea48440dc80a700b21b9c37280a10eaa21d43bf87a31c3234749398d031c2605b400780bf04f6484c73c4e138326340c3a988730f1207640dc86e70dc60c0c7098ea89a071d4c4398789065649d46814e199cd23ba478980bf250d064e0c982791c3238768eb8ebc9c3309dc0c680a7031e06448e4845708b63c8c72191c71c393816930845b1de109e613b832b014e49cc70d419383ae076419592751c0a064c7268e18832707640eb8e0502d2063413b81d3065649d490881b900b21b9c37280a10eaa21d43bf87a30fbe385470d8d1d03263af49518eb323d618341fb8279082a020c0498e089c370634758818f032239048e38e1a9c2b074c1959275242206e402c80a10ea621cc3c48ea11cb23b9c92492229c0b063413b81d3065649d490881b9014e49cc7588e691dd23c4c0c882931c3649249048ec68eb701643ad4e018dce1b948e2427783a60cac93a92110372016495b92bb04ee3a5c7408e01052a028213bce0504ee4aec95b81d3065649d490881b900b2385405081d91c333b9414a8f1c9c2b09dc0dc86e70dc61d4c439878903b24a8c709ce57025e4aa2702c1cd03b2063413b8ea9031e064471e91c71c2909de95d92b703a60cac93a92110372016472680a11c02073413b4e01a56e074c05386e70dca49e42098e0506b63a2a13bc1d3065649d490892bb0372016495b8e4d01421d4c439878904ee482c681ce651d4109de0e9832b24ea484495d81b900b24adc72680a10eaa21d43bf818d04ee340c7138e010606384c0b980bb1c7e382e027808c9c033a840c78e349a07482c0c68d0303a60cac93a9211257606e402c92b71c9a02843a988730fde1cfc7768ea10322383c924804b011e3b0420a803308f6077c0364277831a074c195927524224aec0dc8059256e3934050875510ea1e8c0b492b304ee38640198e01238e382a70cc1d3065649d490892bb0372016495b8e4d01421d4c439873f03ae38640c98e511c5604ac0364e199a064afc2a9832b24ea074c90892b71c9a4aec0dc805901421d5443a87a302d24acc13b818d0ea621cc3f78e1903263adc704808f082a11ea95fc6e70dc6151a95ec059025e044a13bc1911d423a6c104828904ed38661959275256e393495d81d3242206e4029804b1c263862959c2510655) (q (ReplayFast.packedGroup 6 0x38f42e2816b19f505ce923809902e6064e3aa8dea82e71a3468186950bca1db4922869902e60b9c374830303263b647368f2b249a0b1463c41938eda340c92286990d1a05cc17381932422489423183030efe199c3d2868d0d2a179470686538dca1ba41628e691cf2194c665466786061dfc399922f0f4a199c76f8edb1c363a7a333d22f041e0b147348e511ce239e432985c5016a199a3d2c68d0d2a179437286e918f631e43068edf1e4a16fc1368f328eff026437286e91bc2374c3d28dfe8edb340c92286990d1a05cc17386e70dc63b947678e59058a46f43b2c6950d1a1ba477485e51d1a0bfc63c475584d23bd23a9c46f015105ce70c924502e609de03180a882e7386413b8df11c2605ca397c60d0ca31944680417384ee386422881932422491c231922f02e63b64790876519d23caa0b9ce19242209dc6f89247245e118c228819302e63b54789872f1a0905ce181875302e6492a3a9c3030d1a1a542f2922f08a21b94374876d0c1a1d4c67d88750eaa028405a8e9f0b8a3ac23b6c45100c61a643468ebd016a02843aa88750efe47240b680b7017639240a2876d0239386e05a92910ea537c604c86950d1a1b943748de11bd637d46ff83030c1a491c2f28ccb1be1386603191609c27052403186990d1a048c3b6c26905bd1d9679380b51d651cbe78b80b51d511cb604c8ddb016a37e213bc0991bc609a4771419383260a4c1488ed4832739947724171a512197a04cc6e30dd202640c982770e5e0cfc16a8171068a493c1f7c4690ed905c670981930e5e026437186e9067e0b5493a83450eda05c47154279909a1d920b8c27702e225ec90b860d24c509de0c9827907de1cbc04c86e30dd20cfc16a82c124ea1b9c1a28e1323de062c70d876d031a02dc2358277052a47d21f7c193013202c405983ee84f3064c0b8897b01321b9c37186e90e5e49d419f82c105aa1cb470f82791c3247bc0c5818d016e0d1471382770c1a47d2396c1930e5e026437186e9067e0b5493a8e250dce1ba43968099031602dc8f7818d03261b8c19f82c1068a1db413b82951c5711c48fa472d8dc61b94936872c9c4b1cbc7098e1b8dce1ba404c818b016e47bc0c6819324ca1b8c19f82d5058249d40328059068a1db4712827708a201f48f880a11c5600c48dd4e15a3aa385493e4e198162064c0b883451cf538561a082e29c27064c0b88e7c8e5f064c0b880990d321a3437186e9067e0d0474282e28ca7194c73c419382e225ec04c86e70dca1ba468181931d0e0cac0c580270e5e18348b28f148e5f1cbc0c9c1931c351db637386e91cc11cb60b8924484ef396473f8ea08327064c0b8897b01321b9c37286e908c638642348e911e4e062c3068025050a3bb20c9c193014a05c44bd809904ee38542348e410c1a3c820c9c68d1a063a2c8ea8193014a1b9c37480990316009434a83a10e5a3a020c9c6e90dca1b9c04c818b004a0a1406180b723aa05c44bd86990d1a0b9c2348193038a39e473686538c1a39620c9ce4d016611440b8897b00b2064c746807d01421d5c431876d1c2601642e28e791c920b1492e419387421a3434a85e50166114402c86e303263cac76c8e3f1cda390c107807d058a04ac3298cbc9d1b3bc42e28ece9d1705c474b897b23a611a49374e818d321a34127825705c1399614b8ece9cc3062c00f80a89c3f05c404c80b1015602cc75b8e1f23fe3a4272bc7d10e7d1cbe0b880990dce1b943748e870e5e3b92720c17101321b9c37286e91d1a1cbc7744e3f82e2026437386e50dd23a3c775872fa44e062a0c9c05900fe1cbc0c94e3d9daa0cac37386950d1a1b942f28f130b8a363a713c4652569387617782de9c27495c76f4d9b8bfe178241bc85d106d364e37386e30dca366c6c9864d1b2107b693381ec9c0f486c0504e0185224742682c32b06ae171491a4cff8dc61b942dc865e8fbf1f4c3cac8750fbd0c06027808e82e302640b88301016202cc67f83451d6e0d04231879499ff1b9c3718f17228a3aa258bc2d5067d1f5637386e508251e5642a80a886030c0470d46518dc61b943748d050c861f52180c17108da19440b88469162e0c040b8847106561e5423686e30dca1ba43068d0519fe33ec3218d0099ff1a543468ccf8bfe176a180c3010f292c5e78a83411dfd1f563748cff19f91e560b8879524ea1f523cac17108e20cac234845100f601643ca91d31dca3b3c1a282991c0e485c39747d59c7e3b923cad1d31dd505c604c86e70dc605c405880b30f2a492c8a292471d611e9616287a38c1a31ea3cac171016202ac0598b170f4a0c0c04c80690dce1b8c37283a10f46153466787d50f2a103c75b84330aca0f7a667c06501511e8e23487a2962f1b9c37191df1c3d1f561d086e70d2a1a3437186e50dd24ad42f28173228a3acc75e8e9f0c1a332a0b9cf271e5e18340b947a58dce1b8c3d2914523a63a823d2d1d31dd91e8e0b880b30136016423184711c323c9c1ab91d31dda0c0c30681730ea621d43e98b1707511d4e3bf87a31c3905ce1d086950d1a1b943748ccf1db505c604c817308d21b9c372817082e7026437386e302e611442a8407380e6496c0f641739c020a4c0e1807b0132016437386e301421d5443a877f0f4605cc7098e1d237a3c8213bc46d08e23c920b9ce01052601ec0e180590142) (ReplayFast.packedGroup 6 0x1c4c3324de18ca605ba6edc41d010d374e39f806e810b039418c8084887b15540f341ad835a10f40474d978fba47ca6c9c4ad01cd363e0c681e49a3f09e43954d0586b20eca681c217046d33fe8f38b0a99d300cc0374ce5804a047a665c353075132fe23083b2887f10fc0484cb983aa030408e4ca38aea44da640c6330df931ee012823698f30e3431a91890b5d31de405868098eb49640364b1fa4b24ab258ec12f00d521ee0dd818f026a00c403548778e2e453243ac8290aad21ce0978ae68e8f0c4c07242e5a3ba1d1c03742dd85ba1a4c172486b8486218e91883a88e874964037407380b201ca24cc05d0e85125e24b84988e4b017c3924861837a4822333c2930ccd217e059847a90b702ec946485780f238ba426c6a322c5064e0de8192908f06f495e408980f20222420c6e91a3d20fe351915080df0164037407180b201c2036c05900d905b603d816c847b017411e416f80f605ba1d4c05f0751021603c808487ef01fc1fb43a780be0e9a1d5c05f0755090602e824084870174121411380b6044a08ac05b0229044602d811087eb01fc1fa408780f2021a13dc07d04f50fe603f83f8907b21ac42f483990d620e2404c86b10111ee643587b88eef21ac3bb483190d620c23f3c8770fcd1eb643b87ac8e53218c394482b90c620f23c9c8630f251d8e43187628fbb21cc719472390e61c8a3e2c8730fb91dee3e2877a905320ac414481d90562072405c82b1015200641588008fdb20ac3f6483b90ae211a419c85710751fae42b87ea903f215c419473190f61cc2409c87b10811f0e3e188128fef1f0c3fb47cf8f861f3a408c81f107d1f2642688108f1f21343c7472790ea1c9a3d8c8750f911a0643086808e63216c340429d8f620a7200ac73100291cae39580148e531ca400a47278e4e0052391c723002901ae058805900d52c2e02e8e0095cf02fc02d92008f3306ec3cc48558d4645e23f1c5651a451b8635186e08f831a8c8ab47bd8d4645622d8c6a50b6118a63728628849f019412747158dc61c52186c6e906191b6635186d889871a9c261462d8dca18b2290c6e70a410476031811c8247018c091412580c60492090c0630241047e031811e8b5f1a942d745b78d4a16da2d9c6a50b6516d635285b489931a9c26444c58d4e1312260c6a70981131e35384c68c571b94315462f8dca18ba313c6e50c4d1b6e35186da8dbf1a8c36f46dd8d461b72187c6e9061d0c2e374830a848b0fa412247a780ca446204cc0991be91e9604c8de28f471c6437e479d8f1a0792035d28b00d51e6603d80bb031e05b2039c55500e51e0e2c9802a8ccf01f40e183030cce05b23bfc1c30efa499c0f2477d8386017416292828eaf15a48ae472f839a159410143b380ce0eca333c27b0f4e1e0a328c81f0f810fb614b805d03863c448e8879910c61ef2122c0a10d321a3470a824523960282122d1d30e5e02843468699048a0b8c0ea83450dde1a5433381b30eae25ec9238d030bca47d437386e30dca1df432886e30dca05a458f83ed1639194637286e90ca11df66cb8d930c86363a333c0a10d1a1a6417181d510aa0d1402192390ccd1d5e050868d0d32091417181d510aa0d1437786e70d2a1bb40d992471a0617948fa92450c1a3b3c7508e0f1dd206442e28b0b24720fc42258ae68eab1f0c3f1472f848a1cb2329c8730ef909161a080a0832702e4094811081430264050825704b2379a0b9c027073d05ae0e99238814305ac8ea80990d321a3417380a103261a1437591d5038e47fc37386e903160d24346872d04da1b6c34a82610dda16c4122801f015205c49448eff0ca612040b98f0e8ca71bbc376844b02e6194a122c2451cb91cb604c8de6814302640c9816b0dd61d5405041718dc61b940b84245858a3b4a050c16712f6475404c86e50dd237846fa8ddb1ba60a5c0df82c5014237fc3068de3050a00940e991be814301fc02e80990dca1ba47138df90e5a114c050875710c61e6467f8245040a083c1428de282d705ac12c872e8ecb0724054475980520e7a397c09904ae379a333c6ef0dce1b8c37586ed012211141e885710a8d08fe02e823e86571d64050416b8dca1ba40b5832b256e0a0c922432b8cce0cac04c8df504d23bfa195c6e90dca0a0c19546539e5e388479984191a2d0cae0b586990d1a1d9417387a30f3a194c19583c10e5d1cce02e92968e5f0cac34a868d0dca1ba413685dd0efe0c0c39786ed0dde3b7c73c82c50e651dfe7788ecf0efe16f477747a3a56e05aa3bfc1cd00f606e47768ea11d9e396422980b500ba0b14703476d8a0615c2399c73307761112399c6e70dca1ba463d8c7707e231d2329c6530ccf02640c946538d1a05ac05392b50d2a179434c86e30dca194c76c8f2b249a075c399465382d6029c95a868d0d321b94374876505ce1db4141868d0d2a179437286e90656199c13686531dae3b3c76e83030c1a33923b6c68d0d2a179404c86e91bfe3b7c73c8f2504da0b1479985bf18f2474c949476583ae05aa3aac269069d1cce1738e6d058a32e465e863d1975194e162865306063962333c6e50dd21d9418187a2865702646f183030efd05ce3718173197e193431d8cc682e71b9c3728ca319720fc4640416ba3a61a5434686e50dd205cc681924503863c5476a8ee50656491c30685e51e26)))) (q (q (ReplayFast.packedGroup 6 0x4ca680993291e76018c030932b82523d12994c063202601847b25013a02604bc09a8fe0a0273f9c0959012a57f4afc993c0a50146153a992c87511054afe35f92bf0dae4b7a991c017004218d411b53218a5205f40d8531fa62a463244fc8990626227a2adc8290ab54c7629486fca6370194031833b055a0b9a8c9d193095d4c660338065262f16142f05315900a2082989c06500c60cd416e5311891a4c448c9918ca623037c8f04e358e8a1f5c71a83a68e4b1c9411f530f855a0c320a6c1cf029a047a986c20726170a6411f474388f61d0c3f9530988a6105c1fa8379260f1f2c3f0530588664c0e1ad840aa60302ec0ca816ea5ff1b1c38a451d8a3a062a97ec3650d414bee0a1811ea5f3147c2b352f780a60e7c25e83e4a5eb06cc74092f38186062a4cec6af13394bc641d881a933b150429f899d01512bc6174834e93c34bc497989e101be2bc2979c0db01c22952978ca15158e037461052ef90ce20bc2ce52ed8dd21bf2975c6ad0d9d32fe1f18cbf07cd4ba627e873aa5cf19f415f52e58aee1672971d2110cf619dc78fcf1f0c214846908850ca5c31aac36745a38cf612ac2d152df85ea4b3296ec6fb25b706cc96cd27f03614b5e201844ca58b161496252d58c7615f430852d3870a0e540154173803205ca968d0b7217e183486348539062214a967c6c1259b1c7c36d52cb87220f8a964c80509a54b1e06e929aa58b17e42d752c381aa12c2960c5050db94afe38f86bf0c0e1b6a95ec07702c54aee40084aea5730fc488b52b78a6a112a95ac6390e294ace27b84c0a5630c8c89452ab8aee167a954c3f10a194a9e27492a3891e12c28cfc6bd233d4a6e24684df09614a6624d8520a52f1bec0d94e8d88b23a32949c6b125251cd639a887e843b08741655293859621c6369821d843a21c2948c1fb069d4a3641e887e843f087c11086a0a5131a841108310a50f205c4118558a50b15942a7528380ba081c391527f80960242381c6b30e05072e0e580a8a4fb07340545279842609fa43cc87910c949d62bb9136a4e7123c287526f8b4a499e89a86d0a4c715dc2d152619d82184a92ec66d24b71cdc436525790ce1fec258524f86ae116473dce7b074d413e765850e8cf318bc319840a859f413482785bd20510b1e1638679059d4936017924b8832021a923c05101fd491630683f6a46b070405f816c9b2700fc6c952318c6618a2917c0b300d91d86256806d0ec2039a916c7270e8148a6018806ca44f163c912c6c90d41488e22e85bb0751486e0e780c90249485e184827ea427184c18f82710615484640e8883103620ec31e8611241719d43805209865a0ab418551b7864646da900c4170aad47fe8f091f98ff247ce8928700980b301418c8b689d5b0c7c7565157840214ac8ab51f19c3e15c28f7d1cb09b6478418f87fb069e208c8f5c1db0ab1479e2ba859ea3c3123426d84b0a39712348e551df8aea47828ebc4db250247562ac91d19052220a8e5c4db250212c43fe887ea3930bd43de51c58a561302081c0c3030503f6081801901f946fe31e8702a3770e342d751ab8d3616ba8bcc49b0e75458e24d84c0a2bb1c7c37e515988e219928abc5711c3e0d3a8a8c5250936130a8a6c38b098d45163fd882f0b3a19ec2575119891a3cce3fd84ae9e5f126c2634f2d82fa06d2795c6ab0b0e100c792cf250c4d3ca61c884c89e4f0bcc0b24f258c721c02791c3970b693c8618f91b29e3f20ec78ec8810e013c5e31e86149e2b161c3134f1383fe0d3a788c8230aad3c3e2768effa2fe1b4a77dd17d0da53bd603b83e69de301ec03f8e9f1ddf123c8d588189ddb1ec43f84eeb90ce1b4a774c823104a1fec43484b10cee1b4a773c3690b393b9607b84c69dbf162c2c4802a9dbb11cc2ab4edb80fe01f430a4ed98d061bf20fac1f501513b5e07984c29dab108433486149d9f161c2d8493b80fe01e475e4905920a0c6449d4ecd80fe01f47524ec78e2a3b1623886609d8321a44224ebd88ea108275bc71106193ace8d18eb19d522062756c1db069d3aa643486d29d4b15dc30b4ea18e421bf274fc48f0a253a6e184927a801701743ec923323ba48dc005823e9d2f01fc22d87dc9d23149c2904837906e1722747c74d0fa53a361ab8e8b8752395c0374e87839a48e2742c58d0c4d3a0629781b69cfb00d41d48e7b9cae01b273cc043011d39c623286609cdb14fc29d80a9003e0612700c51d2241195633485bb0ca91e4e0df806a8e5307141628110846318c470040e98ec61e4c394823101d11e0e2ca87829cd3009c06280c7076617462e885d50d410d8629986fc86bf0d841af86a08efb01f414991f88edf0b143be876f047939961a686fc9cc32064286434b86961bf272ec48f0a1939668f3823c9ca311b41d94e4d80c607540544e49805e1074721c06d1c834a140434e3f8c6618b271ec5870b5d1d9603187649c6702ac017806c9c5f1c6c38a4e2b868e1bf23d0c5310df909ee18182930ca61e84713800f04f5389e18181c302d9389692c80709c430cbc0544e1f83b248e270dc1d922c138663c7872a9c2b1994331858d0c59384e2aa847a9c1f0d4c1d34e0d81820492703c02f032201aa6f1c4711bc538062c3862c84630db41184dff8b1a17826fcd2ad253e11ea6fac03500d537c62aa8deba55a379e92d81e69bc7) (q (ReplayFast.packedGroup 6 0x4dba971c63d25c54b5e29392d69bb702bc6ed5285839a4a12724c0af1c91216e09a885a909b1b8442652b38a564aca9cdc45327354e4e0e99392a72f074c9bd536d806e4db297dc1c925f52c5e0ea8b16829b03240a652ff8bd2479a0c9c05b032502260558088907f1c7441f519b8dce1ba40c480270dca061c053841303a202828c7c71b25fd3c563188f148a3b074c28e4e0183a638020d6c04b03591886310918e8e2f1c5c8cd4fb78c3e10dc3f6c7ed012123ae0268236881f103c206849b104f0d6c26347ed80360a0230ac5c50e490be617c890d0f550be63d5861505f21f9618c890a884711d42ab42f98f561bec03d807f06260c649e688ef08461f943f59125102a209c28888fd02fa0be447b849b0a42187c904830f11d60c7c19891a912290be617c84151f6e1fb423a855709b623ea7dbc1ff25b9108e30a884905f201fc03c84231f6e0dbc47b4fb780fe01e417c842108e6108c1b4893b0fda1bec379807b00fa13dc2b884c9238a0734907849b272e3eec30f8fb6a7a30c4c18c88eea79b0c6c18c88c6a79321649e2c73922454ba635791b910b1212648186311215168e25782bd0b451fb618c89008c2b0be430a831906361bec379807f00f201f448a88c70c7a3c5c424883b0fda220449d8421120211cc0ff85710a024d14489461586260be418c86f300fe01f44778331278a21bc42492e9256a18529e2c07b00fe1fb440e893b0a22240429d88fca5d31aa436286bf120a244c76ac5ed0da12256349884085f30be431a889485f30be4499c31912050be617c890d8632243244ac31911e90be618c86f311ea18cc4858ecd108a212443487fd103a0be448985ef06261b4478188ef0d521ac4356891511d6241419882e90496144e15682de85f3144c47b860711f6216444a850505f2453a42cc0df2535144e03d807f25d2122c24d851311f920c630391c88fd31ad438047af85ea21523d5c947110a1bcc03f807d0fd225043d789050f56185478b8ecd0c2e18e44a889370ae61b142fd85db0e2a11b40ec80a88f571ebc48287ab0fd22504379884310a219b431c863d12a21b1438a88e7062a0cc448e47af8f561fa44a0807f0c764f1496a47ab8fd22504379807f00f201f42f38831126e18d447389210f560a3c18a8225123a1ebc48292d50bda21244a687ed05ea24ec41f89328f5f18d449086f300fe01e403e85850b660da421187e51026185478b8639279225423d5c07f00f201f43d587af10261fb476a47e98c6224dc3f488318bce17a42f78905279a25323f4c8e700f20c744668633124218c449b86fb0de601fc3f4836f124a216449981ff09ee15c423986731062108242cc475127619cc418c7ed10b11fa64738079063a233431989210c6224dc37d86f300fe108c3f487ed10d220c442c859d0ce619d42ba847308ea241449993cf03fe25342b884d90d9d4f3e2fe93cd8d824b7a9e5c6750c2d4f2636293c786621c5297fc33525fd4f1642188510cd94f0e76086d2a7831a742f053bf8b0e18c42d846798cf218a29dec12f0ee14eee339925b0da94ee60918e0d02c93a2e23586230cc11c967458724a76f11c40ec87130a994ed6028810099e317bc2f68cf0a7674404887860d21a54ec61b79262a75f0c6c18e8b3aa75b14ac26153ab8d721abc35a8dc4a7532a14524836f14b5215e01788568a3b034428e53a78aaa11fa9d2c207052e08f29d1c0450182051407d53a195462ab41b78aa4a73f074c081539d8b2200aa893c6ab224e1c029cdc355082e0fd29ccc21905014e5e0d09120a72b01042cd837aa72711a428f854ca72318cc2c984010c4d0846108824ea71f07ec38d834ea71b3cec1308fea9ddb107401d80af08aa0d4c7768e0f0fa648cc3d887f306f213a423d4eed883a00ec05784df09c60de4776847a81d300fc0744d3f89be138c2728d3ea5df1ab42ba92ef0da14e2e9c5898d09c2261a9c5c4e709ba26529a6d34d0da14c2e2e2930aa7131c7437e53878a6a06da9c2c531098d4e0e31a86a50a5a1e8e37187a2a703123c2574f33891e3cca9bfc73d0e014df63cb823ea6ef09ac9bb537b8a3e06122adc86f03b6156a9bcc63522794dde12f85b0a6eb02ac9b9c1c50ee14dc609a8031037a01aa6f3c1bd0162379a9b6c19926d94dbe03e820f0e4d4db60568086a6d7039c9b4c7630f014d9e30f8280a6cb106c04353638b5e1a6c2634de7825e379c03653618b0a16ba9afc86d0da9171e32185c6a6bb1abc369535b92524d6618d88d8a4570a44915535790f23c0a462c31b11894d5632b8714848b0294032806100461f541228098a61f05f498749818626260298dc6c726354d4e189833112dd4d466f3876891bf03cc46f831b12614d3e367934d8e6221929a5c5850b611dc614b87708bc7252c18d88e28bbf178c34785dea69306f482d5347805e481a9a2c6ab0e014d0e2018626a6830d5c1fa47478e8e1e6299fc5250df92706488894b0456270299ec8290ab13a2e00980051d15215635f8854a67700d4036933986f64cde3d88740a65315d42ce410980c6018499441078212041c8fb4e8f9d1e021a99ac6c305da4b32999c0df096939f61a98e7ca57f0bd495f532f8d7e4cba998c7b106f14cbe38b919ca57f4afc05280a3265e1c5c2a7532f814a028c36e86bf0a9d4cb67c381311e89) (ReplayFast.packedGroup 6 0x55fe156833b0d8e54ac173557d8d3e1a44185830d03a6152423894012af71bcc38a46218616188435055798d3e1a4419d82e0aaef14cc2a3849b2aeb05f429084692aa2153aab2c63d08ea5592ab9c63d268955c61f892e306322f4aab7c6a50dd20acc2c586a0aadb0fc4971556b86322eda909cf11222d1c0e2be864d24261c0aab4c4fd1061531633b831f0c26143c13894c4aacf1384ab2d3252689558e29980f309fe1322ab0c04d0121557e35586430bda460aa7ac0f329e95576364824b0b0a556e2fd85dcaab30c645d45557865a0ab4173851305d6047aa50c5af294216daaaac48b0981554e92e8f02aaa307648c8543d8c6a50f2aa7c6a50c6a44f2a91c2712a4555362709126a4231244908554b84aa177a967c5fd259d552606a954783b606c2aa2c2ad06760c32aa1d23f07c15266904832d2931550640c8809231947ce359864323e554fe18c8bccaa7b0c645d3553b90122062a9cc1672909330e35586b1198554de30285aeaa6b08cc88d54f9a9f251fea3f8acaaa670c645c8553184b2177aa97c6c90b221a82a57d4af166954b618e8ad0aa574e6418555298a62022c1cc844eaa4f069c263552585020c42a91c31f061d548691f844e9e373c6c369551fa75e2b3aa8ec3191545546e2c582330b61498e1b49262aa3313fc26155178a4a126c02a951580a2131aa89c81910fe1444a11d4232365544618c8b8ea8035004140550f85025436197830aaa170c645c6550989222dfaa83c319168545fe8bf92e0a4cf499c9725491a922476ca6c5505a5ca4aee95d8834aa0712346ae4aad86362ab2a80c319172553fe1b79412a9fb0c644fd5469a8d21b3aa7dc31b155d53e618c94f786362ac2a7ac1fb036d53ce18d94f1863a2cf2a77c0df096150062c59400a9db0c645d954eb974e0c6462154e998da539e18c8bd0a9cb0c645e7513d8dd244f2a71c3191555538618c8aa8a9bf2adca6ec31915a1536e44194d98c9a1acc38054d786322eaaa6ac3191781534e1508eeb90ba3baaa68c3191741533e1b7914497470c645d1548184965202a66c31917ad532e18c8bb8a9930c645d654c796a62e7c0858a04a98b059c18754c3830a009414054c185020c2aa5fc4d907c952f606e8a1ea9771a0c34385daa9732cac18e8abea96f09c475254b590221f62a3cd479106952ce1569209065a1b0c176939905bd52c62828830a95f0c7456454ad8d860bb416f54ab863a2b1aa54d399241149de2ba86ad24ed529e15086bb0e6152963568be6a947139c62654a18d3a45caa4fc6c905c551ee364947aa93b2f3ca4dc31918d552669cc85129007042c401877b02790bc617886daa92f2e2418c8c24a92b0c6455a52fd86c64bf2a49c4dd09ce3582a48c57d0c9a1842a47c6890df9523618c8b88a9170c64552548986322e12a43cacb06322ac2556c319155952161569483865a0c32a40c6c90a2551fe18e8b36a8fb0134047547b84961782a3cc801096951de96985aea8eb0dbc8bb547386ba119c20654718d3e0c32a37c4dd15fd234ea37831b0626234aa37c8cd062e2472a36c00b075151ae298842708be130424e849b082551a64338817222d519e36085e4a8cb445c53854638c0e0f72a30c07701f1517e50f914117dd5176209845f089d209e01580f9104d45f62ac917d0d9d516e31e91269dcb14c41cc8ee4a8b31aac754545785d20b7297ac1ff25e93c4640b8f10a8ab009c00e80fea8a700940c5545185420afaa27c6ab22954e263519388a297037c8a55429a85231ba409c813109d07c60f880a8a69b15f4356934ca89b200441a544588d65112a25c6c50bc951261b2835b0b5d511e11082130b61511614280290825507e60e941f1849510e35693c325a9510635584e71d623972a1fc5ed28424fce9f9887ea5d717b4975543d871a4b12a1dc6cf095e179c1b485aea8671614a195439839e03240c254378bce1b52a1ac67f096150ce2fd85daa86317bc33653e98bde4fa2a17c5e70bb550b62358662a857219c368541fa83e30aaa14cc4725c631caa13c8690da9509643386d4a8470c7c0b3830c9ddf3bbc72e53618bee4d82a10c6b30c861c02a0fd2e3184d50766a786431a8d506e0fb82f7069d506631e864d1b49505e31e864d1a9127a607080df13d1505631e864d18c5504e2478e9f233212baa08d14510cd503e40a8820a81b46e425a540b89ce12d29dcd3b902c54576351915ca81345f436a54078c763532a02c8790da518662be864d0c31500e31e85ef224d500610985b4a7ff4b8436786af18754ff6400886f25c14fee1c685b4a7f317ec2d851c38c7a470a9fbc38f089d4fd639e9280a7e721a478153f18c0a0f829f7c83d10894fb63218702a7d7071c05453e990ce3c0a9f3c8670d9d3b067608f16a7cb17fc2ef53e387aa0ef42ef53e198020c5c56653df818604029eec4e1149d2b7e9ee831b06262b7a9eecbf9062e2b129edd3db15b70c4c18d8adaa7b72afc18b8bf2a7b31aac3588beea7af139c26d8c38a7ab4b8488e8beea7a7139c2748a1c8e8702cc3a152f58a5e4bd28dbc6b7236d3cae3198f2a8efb070c3be4df1816637c2039c0b300e54bbe2f592ee8b8f1acc2e34e35816638d2984c355261147fe35a91fea79b118c244465588ba1952736c1d31cd91dbe14b876e9cd311bc734536f80ba))) (q (ReplayFast.packedGroup 6 0x14a463886ab0e7a31a48d994d9268a0c7c4878c62a423301c6128c2b184e18f423a9567183521d6145817d27e2459c1b88529183e21d42758a1303f606c40d980f1012121d6145817d2b0a21d443f886906e2521488e8be290eb0dc46288c4f2ae631521b8d16727e20a2c0be94852b0a21d4ab58319171a2f3c5bd8bd717a62d4423a9139110620a41b88556a27318f435b8700921f0c3c186863927321a7c34985e528e6148243ad3f1051605f4ac2948522ce21d418c890f09ce3aa489c92110d621b4c432886f224a20a4ab9855708ea2df2908cb412aca2d4a89ccea92b8e2d3c5ea86b10da6219489291a9268a536418f8639178e0c3c18693990d26556a754ccc3179a2ddc70cc4751dfd243e5c48b8f16d62e2c31e84752ace2dfa43ad3f1051605f4ac2831917722ecc5c18bb50d5655ccaf2887e884311a420642bb81aa06c2145d16727e20aec1458c0b183a30f462384e70842573c5f0911d188a160e437847510e910866218c49188a18f423a956718590a2e48793f10576160c614848f18d6459c60b83f11676314c38d83310a1a206c63787eb107611d496a842118ca0a2c36292b52271243e15d858322ce50a22c1d16705764fc42c1890f2b9e3864754848f09ce48441f8850d1032205c434882308465682908c4e717b65614358920182ce3ac2754c331180e56141f88167184e11d4ad584ed2bbe283270ccc251826123c273958502ce31a423a8557281e143a487d16705764fc42c1890f1c32139c75483f12b9a31c423a921318753aa6273848f18323054355863d28b64d142f6887d10fe220c60887fb102e21a44148585096250ec939855901aa1bec0b395469a3f0aa468f80e49c334fc460383f1283d243e6128c1318da123c27386ab18d211d42ab955f1046209463087fb102e21a42c285f909624e04a1d927301aa0da437d81670b6655840da4583a7e230344988c1f189e0fc424792110e360cc4ac2850d02ea206c41d8c5125aa313436291610e290dae06f92a68577459c15d94d727e20c645c68bb716f63aa45eb95cf16a20dac1b8c4db17390dae1508bcf16f60fc4247850d102e208c40c87fd1226243c0c6938109620dc41b580df01b22e7440483f10d7a134c9098559107a06f423b81e50b063862754d571179d0fce12485e085774fc48b383f329a20c645c08b6f09ce0aec5a386b10da621bc414855708ea2ea2730d561036d0aee9f883191702139c5d386e9055a573c9048bad04e24e6435582bb091619ec9128ba50c9a4f0c30942bb8d56139c3698319065a219c43287fb0962037c15d89f70e620bac2be85130d922e92478c25507c50fce8b3859925c657a427383191cc2573c1f988f11032206c754883b0cea1aa43588b4d07e21c6c198958c91e3123c954831909ce123c5a686b10a1a3aa4369882510ce1fec90084ae87e70c642478b4111e22ddc47a82a10d623aa4369881910ce14343fd885d07e612bc258858301b2038c799c7230f8e0dea730c31909ce123c9e595dd1e660fc4a208b530d623aa47304f338632139c6618bd11d521b4c41288672bd63cca9e5c31909ce123ca42920902ce09c4ae88bd116fa0fc4897881910363aa441d93caabdb16142d955eb89ce4804a2055e9abd20c6419895cf16921ac48a595df13f157a624794ed06322dc45dc86ab25522064af2cea909ba2e4aaf1c63926894b8e9f895e32bca4b8cae7948d07e20c641988b432bd2219c8a095df13e557a640b911716fd579e19895dea5c757949f8948d07e254449718319171557969f8831916d5578e9f895caabc344745ee4f119e221432aefc2f3271d577624784e706322d045be8b7705421ac4aedd4411d521b4c43f88670e02182c42e55d982da1cae901872aab9f55140ba81792b9d575e04881b4aba3139cae855d5891e44baae9c4750c7a19aaae8c6ab1d61573e90493990d8e555a912c6a50b0a4892ae6c3f128813ac67589272a80308d42db51678c6a0e34aa79167280254dc34e870b0615498693086d0a2cf18d48b395c72375459e31a817d2b9a459c8ddc6052375573629a8635003a022c1cd945cab970c645c155c985421ac4164516782f205d40be858b0b12459c2a655c78d3a162ca9255c5a50246a464e55c388c60fec22255c188d2153aab7c025094a55baadfd577061556f60fd81b12436057aaddc3192af932f635586b10d5a32f2adcc319140956dea42832d02ea047c16e558b988e1384616471786621c5c238958b0a9156d661a8a1917d256ce248918cab6314cc26c84c901e6569c6298c3909c62872ad7c57d0c76184aad6c6b10d5e2f7aad5c557281e1442ad4c6630bb5484661e8c2f181a313c62a8c5107e24842acec06100ce0294ace55a7ab46284c2728c2eab4b097c1a755a389da138450755a1a23a2faaacfc01b0121567624483e0a85331ac6238c1707e250a29f8c39127e1566eabb830cab33280c2718b9cab230cc438d853309861a4438a95912b2f11c48ad559583f65642ac9c1792a49564692081b6aafb2eac8d18b9caaef0acc15a802aa7e355dcac3957d2aee14cc263871b066256140ba81a10a920d3c231846d04d24fc2ac7c331069d5176a2e844cab1b4ad4308558b83a65542abed577066255f2ac4c2350b65561e0be958586624642ac1c6af0d623252ac0c3670055) (q (ReplayFast.packedGroup 6 0xec42f051db967a185c5a951d7802a54446154845ac0a0bdc49682f72c1200548ed8bd716762f3c2bb91d70d3e0ab45a895751756123ca4d8819108a21fca628bd2a3af0bdc5e78bd723ae2eac247928d02ce49cc40c881b103a1ff441d888306d61c0c5018bc929362d4419682eb0d92144aa4dc2a10d6e20f2946d485061a2d4418f82a10d6e4a348d451d785ee05f4294830d063e2f5cab88b9d01aa551c8eb51dbac120054a4d82ad053e1a7c17b91db06320bdc6358bed0aee1adcaba8c47091e20f440c884510fe5314637549bac120bdc00a960d29360bdc8ed85772c160c64a428167241209c46239273103620ec309863d18dd582e17b91db06320bdc5f68c472c16059c939881d110644e4637560b8aee582ab06d1db293615dc18c817d290a2fb4b05c31104e23ac67588c6ea3b70c646394ecba4e63b2c8d44eb18c7a44e45a5d1db0c25005614580152a56582c00a828b2b0a059c0be960d2b9e58445a586b11d61584675886b106322f92758c4e71d621b72b07c3191861325e35786b1192d58361458015170b2e1418c8c20ac170054b02c2f7051657865e0831918b95686929847aab0717bc5a754d38bde4972a5bc48f0c2d52362f78948a6bf0c646235135903e4d7a4a4c66d10a220bc42192ab050e57c23aad1350da9005600a95492b9e00543aa894909ba1234a4694b706322d22a5bc6170aee53b2a46c755091a56140be95cf002a252426e958302ce0cc461e8be32bbe5684509494985ee24b65db831918a51d5600a80bd97060c6460f4015ab9e56140be948d1292139c00a80bd0eaa0c645cc47558aee54cc247861706322d1230bc6b129a502f6273958502fa059c3578eb329d61234357857729a60c645a3401589ce573cac2817d02ce56b400a8eb1185900562738eb318862f842bb848d09ce0cc4496892f223a219c3fd884310ba4784257829f055202f41b7836d06ea0c2c00a82710eaa184c30b845b07e92526a4695cf2b0a05f40b382f7031a2524a5b957f86322e72a5bc48d1a3f347c2bb94e49a3f0c64abe95e116a1252661c8c47129a25246358bed27ae12348d185770d7a57aca5b953b10320db41ba810d0ffa20f468f91e0a91b573cac2817d02ce5824abf9605291a15dc18c8b81168612448d195e1a5822062abfcc1d1836124435784e1234654ec40c810510d255fcaf0560985ee2e34b03c3191851581618c8b7eac071b3c89ad1352555580627584dd14c557ee8a095f3a31a201443255eb8d7a5686085953aab271af41508680a7630e842ed4707a5764ec217bc2f705161c1ca95cbaf0632312a383c2f70e0e2ece5d98319189d1c5e18c8c508a270ab4a9585128e0f1c1c38b8546aa932e4c18c8c2ea9a3534461e54b397720c6462a47058d6a12448278704a8cf0094ac95419902e143a6d5c08b270d21d6294817d07fe57acabb470782fa15dc17b94b32b0a55d4245869b0d3e0c341889525063e0cbc1389399004202a4238846d28ce21d438395f1195e35a462a92c1108921d6a0c88751b554b0615086bd10792e8e0b381b085ef5684145954917860bdc2a346dd974630fa17bc28b296657cc38f95a12aea1a4434f849b09461b7417b92c08dbb05f4186831f0a521c7cab795fb03b61b7426c91d497872f0c18c8c5eabff05f42a35549ab4255242a351d5a3aa1c12afec2b52a4957ee186952506860094ab755f989b651d2af7d55918895526ad0817d2aea122c34d869f09360c44186952500420cbc18f939904e205f429494b30152386c2369467102657e4aa4831917322d34af78bc50d6a0a8443e857510b9552661a8c252397475caa491caabf31c1c31e864d282a57de18c8bc68e0f57c48ed8706902757dc40994e8abef31c49f7c31917a9204e2bb881306322f2c5a986bb0c760a849f795f09027319c2f4863b0cda204caf8520ba416184a8c9c36f23264632a9fd53f18d153162bb863d0e0e531438055f582ce143aaf9c6b50d6e325aaf8c5770c2548563269214abdf4a045cd93ed172d4a2637492892a4955d62949574abd703c404581b4abd310dc0d955e586322efaaeec3ad06cd57461c59562ab9b042c35e84912a77468ca9d84d2ab8f11a42a455ab890202a2978d2f10c211d4e0338752a96f4b8c93952998a6605f494c47ff87e20dbc9c094130ffe059c41d94b706215686ac2817d0e2d55062489541234556361af83b2aadf06c40d9955f809603fa310c0292add0dc637486208517557c0be828b06e2557cac3828b0a521ba48ae871f02fa55442a7846923224b7429083430d22180436d557197ae472c5ce53fb8c6a4feaab2c6af1d65557e2a387170515556e40c881b10d220ec36886750c25536e0ba94a188e21522a20c0cd02414c7e98f8556a8771b1438a5429814e1222a0fd53b222d47061f491c0a7e3496c97053cb8c7a554a9e1d1a727014b8e40c87fd27014b7eaeb92a7809e06d2908c81d29b5459e30192de98270e542d9490f8d22148243ac63b1b4d19be321866c86e3180c31a838d29410a2e145817d2b0a0a2c0be916706e221d46378c53182e11d46358c730c7a52145f6913911021cdc3374875851605f4ac2887527e20a2c0be916706e2521490884e7121e304c39e8c1917de484e23a86b11dfd1cf6355873d2ae5304ea428c1319863862487c17d2b8e) (ReplayFast.packedGroup 6 0x476e5cf849123b518fe5c88bad09c218fa9ced547171d4d7e083869f0c261a4c8e6883d05ee3ac4ac5928f9892500c62251cd8e364732655c48f1dd52d2e270935f173d20f642285330aee041c156829f0d3e0bdc3098cab16a22e745d586bd0922217441e880710324634abe8b4b140532ae17b8107053e0ab42bb88450d3e184c18c8caaa39b0cc4ac294db0e2932ae2998bed18721af4623849110ba20f44038819231a468c50e8b4b82ce03cc8e6461382fa5614aba440f8a66131c0da8433081d041e083861329da4a3c2bb81071956204c3099467273a4824a4295cf04e24e640ba95570d521b24a2c8bb9176219345a58700a8b30c64309539d8aee14cc18c8b9317422d24248861709b213944fc80f305e656f2947c613020e0bdcab5458f8b1e4e72655c613020e53b46558845002a184c083928f29954fa65da885d27d14a3e88f928f09ba3acc5c9528f8bde15dc5c1822b0b3e20b4ab94cab99562114309810728b2572c35586d3251e5342a2cc0150c26041ca654cab802a55d42458845020e05f4a42830d063e15dc3098617195e21e497085ef19550fce2c883f2989f1bfc2a34613820e184c627470582fa0c32309c1070c262cc43828eb318a150665c184eb13f1375e1b495548e0b375c30987050a660bdcad894192b4d375e6eb8613020e315461783312b9e12445f194592bbe284aa2cc6af0216253c3695423870e131a6ebc1070e0a204c61e4705820e005462a4613820e0bdc629436d9bae134a083c36d26be041a116c5ef2795041e382861309da13841168107063214cc4fa9563283303ccae895948c2708b41b687050c2650643558319173212449b454198c2608b41b6870506322f444938b988c2708b41b687050c26500c18c93ff280b12445cd53ff8d564da694486d28c27041c299822d06da1c1430980f303f606c40b383192bce19045cf4613820e15dc116836d0e0a0c643098b9f0922476ca9c86408c271a9c37483312b9e249c18589f5168a09c430b91410502122c433821f10861b143098b970c762e6a116c36d045a4d7e37f8eb0a593309c759c63d291908b6382822d06da142417b810709c21364ad195b1187603ccae89590845b0db4382822d1d654a3e247928990ce219440b91252846143a759c18d05f630d44938c6d1a3e049c0fd920125c23acc4338c25102e14cc0798ba3234548062f78c689d671244970886710de1fec40b9145105212c48d183750ab202ec07293690f31347e61a86af0da630d44338865102e20148d195392b6908b61b68705045a2cb44938b3d17bf500c59c49278d5e249a116c36d0e0a347c299822d01e607ec0d8816717be500c3208c3697bf14cc0fd80f30362059c5ef871b06620bcc1a7422d86da1c14116940328ce3acc904939924013ace5f58c3714361244afd422d86da1c14116948502ce573c5efc641187508b61b687052b5a08b45ef8bef124f44d4420422d8e0a56b41b6822d1876287ca2f8497892257ca116c70506da347c29986a70aee0a2c420871b0662059c75992ed0616249c4958a0f186e18dc8a085ef082a0a044338ba524ce0814a0c822d092d484613888432be1480617495b6a26b059c7594eb18a12151a6afcc93063e48041864ba5a26a167a1b6c70505ee347c4098eb106da18fc27095328c7f53ac18c940317510db668f88130e0a18fc26c84e106da357c07995d12b22558a31fc2f70e0a347c4098eb129920bdc3828d1f10263ac437483312b9e0c2c31f828129d609c4353857706322d1c30b86d30916219c10f88430d8a57c45d2863b17513ac6ac58eb11892310c90895731889484643f886927fe17bc6224eb198861c6c19895cf06162f84138911d10ce210caf886390e2a1b14620863b1889347e00a85470e0a041c0be830d1a3e3ac418c8bce9d630054aba831f09160c647588b9923af4a04a2c887e9d630c7c0be94850aee21e430b958325c1347e17b8d1f09c24f5c60d4d1f863e324e3559404979f13842738b7e929f4b244324705929e142417b94670e0a573c90494852732059c0ba95570d92324c68f8bcf103a56ea5e7c88306322f3ca6c8bc89a3f31ac61c8c652422468a382c94f05ee475c94481671a3e30e4382831f061609c47585289861a0c4418f82712b8a21fc7588319179e2d445ce85770922526a758cc6b17da15dc75851d7929e0bdc8eb81672512059c68fd57f0a12124468f528997da30e463995410662577c50e51d79082324ea668c72929f211417b88130a274d7c5d5433b86761b1c289481382fa0c34353849b2aea1c44944464189c2559231fc6af0d62324a1b6c4e109da2982163c6c90496163c1d785e0820f211400a91d71026041ca42817502ce48249cc832d09ce519c1b68bad091e515caab82c7173d0db6083948502ea059c9049399065a139ca3383191892123ca2b955718760b1e08286a92a75041ea7484e7031a15dcaa39571063231244a7895117de4f5424786b110ce21b4432886f2a0a1cc4b0187fb10861cdc3da877906da0dd415482ab050e12c439387232be231c43a087970ebe18fc320863b0ce611e4037823f01ca041c9478141037e0b1aab8c5772a8e17bc18c8c70aa8f2eb424791da902705f418683112a4a008411080152aea1a44245939904e20cbc0be9485102602a4a62c5ff251b))))) (q (q (q (ReplayFast.packedGroup 6 0x123c20a8577124e1aac7754927924e2fba5d9c5770e420cc438a863906ea219c43687372862267442e8b471a6e12446984b47891e12346ad481380420a023ffc6d90aee005439081ff057614bc4098b8511762eccaa388150d561ffc2478bdf0c2e2d043b68b4697671b645c288bb002a2eac5d98bbd1d662fa618c8bea977b0c645f74bb38ffe1ac418c8d5f124f1c840ff852f18321db450f892718752eae18c928e917715dc45d8b8b28064e725c2c01515e31c840ff8909865a2bc245dc319259120565d4940317591c7643794368d0312448c543758da61b5435786b10bde326a17bc0d505ed0aee15d871d0d16005429786e906ea18dc7504375855a1a2c14f869f002a14bc37481ff0e421bf440a950b06ea20f4a72801503fe14bc2bb88bb1212535c30787310d021fe440e8b4b89620354422d5f5036120f60be95e90a410dd600a872103fe14ecac2854102ce14bca6b860f0a1e20643fe84b101be0dd43b688c2902b1c840ff852f185231ac61c8bed0aee123435e868110161db48c58a1c8e3b0054349871d0a024672383cbd3045631ba15dc813107a21145d98b4b057635ec6908d95091a0dbc25787f9102a143c0b38b848577005439081ff0a5e15dc5de8b8502ce0aec3ff836f175635743838c46857734546888c170c1e1ad428782bb1032320c3fe832d10b20d3c1758a4a977b36743ff8d249697005441e81ff0a5e05f45a54bb3907a21146998d511a1a15dc5c2816702fa34e430783f1225e206440d883b1d4a09c49048c8f258230a25c2c01503fe14bc5a5d5252b3e06ca422c0150a5e1ba431b93888e0f12341158706907b204c41e8844928305d4aa84845a93a1b6445d8941108a2e7418c8c3885774b0415088190d02143c4008167057612c2422c6b5108a18f45e9831918dd250636c8512927b01dc28183e6925b1ad41b687009177005439081ff0a5e360c6ac8d9d091a121c2b885031536249c664948518e6059c45d8858924f123435e810b2bd6134c0b3880703621fec96149098d6a1adc64e49078f2a1fc22fec6c10bf920f600a852f107923fe2a884830ae122ee8cc850e90eb08ac63845fd8e3a17f2422c8450e02059c43e92110621211635a8491209e1c0241ec1ff0e3a140495246d982fa0c34197883c8bfb17f428086d8907b00540be9525004214e4054433d867a05d41864813802a5614198817506160a0401083748edb121c3b64613891e5422307c48f092234ca305c5e90c7625221bac53f01510a2e24180a8820f14cc26140d994ea13946b0401581b20a2ca95828b01b200545de831918b1005614580150d260a7c34f810701b2184c1ba91cd0a66182c26c84e109da130c0798a648c171b745e187ed0d561b4c248886710ca205c421885d224a182c88b437581b20a2c00a869f0c26041c34991cd17860dd436e829f170a1fb424686ab2bb5182e307860b2415005614580151026041c06c883d09c21fb241ec6dd0fda1abc493849126d22f0a3f6d60f1729103e270840e8e2f0c645ca4015802a151c14580d9020e0dd400a817d0a520c3418f8bc30d561c5c18c93f517291c5e61091cb186118fe4fd83191429103e2768a6486eb524c2708d2a85ef02040db41078516036417b95e081b303645d980d9020e0ad4159869f0c7e14cc1ba84d90986130407b840f063223fc41e4375881e0dd438b80d906322ee4a018bb4881f0dd4207871785ee0364496463f8c7e211400a80d9020e0ab414f87170aee0c645c18b4917422ee4358848f27d11c5e31f83190a52041c34f817d0a420fa400a86930e2e4c9c422857701b20ab434e8b49177250643588f1f1696524443a8f030c722ec4a39942e8e2f211406c8107055a18fc38b857706322e0c5a494b717411c5e31f8845002a036408382ad0d3e05f4294852107d20c645a48bb90d62476a31fc845002a103e06c8b3118aa3acc38b40d9820e0ad4159869f05ee18fc06c8533081e136426184c101e603dc3f684ed070622ecabb47ed939a20f2207c1070c7e03643f6893d081e0ab40c6890919860c645d38bd11216241c5a686d310ca21bc892880510524d148d985590aae0c9419380b508ae0cac3c781e52b662e62484c1070c7e03643f6893d081e1a4c8e6440f855a1a7c0be85330a4211a420780f7056a0accac2831912123aa41ff802a927b1fb431f82f729c91fb606c863f020e0bdc63587ed18860ab45f486b10a6630d468f80f303f644d40d847ed820e50141bac1070d26561c8e640d98c7e211406c84e7292d036608382ad108a18fc00a8cc3031a0bec49e87ed06322e9c5e8890b120e2e245a6848f0c2e1b4c2bc857b10ce21943fd8817224a4e04258927323660dd406c945e8fdb041c31f8845002a24f434f817d0a5214841568cc3056a0c645e889090da621944379125105246cc2ac831f03b60c3cab781b310ea1fb249ec107055a211431f801519860a7c0c682fb128224f46368c2528b2310c247920127aa219c43287fb102e21748a29125096249cc2bc857b06ea46cc05d945f83865762a2cc107002a501634f9574a6bf4fcc89c4b47968e2d0c8a589eca5934b24615478581761e128edc6d31697219c4328843224a3a94a9191b2907b0e0c015463f907a041c15686930d3e184c8e6935f063218fc5a5857723b6500c5a794050c2d) (ReplayFast.packedGroup 6 0x44dc11283a504dd268e95f89b30bda26ba4b9c48d092226344d188df89fe5062446c061004613649c58391197d1916174864490e3019403186718d3a1a3c1714645814a028c989854e8c2318444ae89310c8a0c4c4b9464580ca018c19694568c2308ec08588b105e608ec08588b1257e26cc35785e7257e26cc033806500c21b44433886d0c0a20bc39b89af134e4bfca1892ef0ce619141b4804108e60f7c27f898d06de1d0c2d0cf730b8a3e021d2c23b05e60ba4458810b12b908ee11d85a1135508ee95f83a509b226cc35786d310ca201411d88710b7e135a2d0c0a501462e9411d85e7257e26cc98c89a70bde26ba11dc3a509b24afc4d986af0d9e2194402823b09fe263424684d284774afc4d983a509b21abc3678865100a08ec33f84d2847718444d588df074621c42e285c3136e08ec95f83a50a0e22c44d984d90d5e1b3c437877910da1cdc433882f10ba122c24a84911346149482685a10ce226ba2d0c88d00ce018402b84730282374c91680350b42269c302839107c1374e01992831ba5413626c806300c204fc7a680d5203b0f3c2634141816602d40a04e7b8e1a4162308d2bf074a26cc26c86af0d9e21b439b8867108620bc05280a300ce018c03085ff209a3d343088ba58d8a153a308d2bf136626bc03285ff00ce177c31c93190bc2269c2b9858d135a2e942ce866b06ea00cc22a8610936f018c4ae89b7135617fc174903e936f25741d284d910e2237c2e292bf1366357c4db931b12e60c4c49848df80ce018c826826b206d0e9695f89b300ce018c1d2904b09ca22c4031806705e640da1d2c8df05e64afc4d988b109ca0184031887111be0d247548017003e03e40c689311e964074058888d00ae0ba44ae9459037e0a5c0f5878d0f12496492f87dd00de0e9473d545985424afc94989b291bf4afc4d9806311be22c4272903c91bf4afc4d9806311be4e2c81e48df80c6018446f816090e30194031902705e6018c03292bf13661abc45884e5204e24c495f89b310e20ba44ae522da45a01ba438c2a110e20b32a29c6072669495e92b86cea88b4464433543780ce019403186c9251e1a74173542f89fe2632a0dc69b014a019c03084d92716265439d86af0912499c1b483dea8330e448b1540587224b12a01d38b1322136c4d953f58e3e506a71ac4551c694fa609493e8a7e71c6cac748458a5221129a8c62328893c8e31a8f22a5af18cc96b51638a4a458a97dc0c125f531d60968c74a433016c90c51578e42455a224c0b126a1111e22486fb088d218e2e2886326154fa60de8f1e9cf7001411f4847825e38d42e788470022000c73d53d58b5e546c96953ab844a16929cec4fb27594e2619b80a8858f0ac415786c92632161416392d32b1235829bfcffd1f0e04ac81e487990f24b829b4c0a70cc54cae348869301a54b8e2c483890b5d4b260d7921b02b54b0e34e868f05c14a968fd87409d0307fc740528f8d921782938c49b093e062a932c1c70315491e0db81b30186491a908c05301fd482e01581792b3534369d58d0ca4034b8c72e4d0b89da342a8f6d0af1fb60a2486951dbab322eda809d0131eca4cac79d51cda8a609fa8e5c1d9061946ce231854ea33b073c08f519980aa16ba6edc03b1bb544d60e780c90239413e0e8818a9fd328ec1898a1c8fab09140d981b70faa030c932805301420d6c0154efb8d563bea7b4c31906262d7279ec31506262cf2754cea91fd23cf40978fe29e3f02e40894eeb89ce28b2754cea51e9604d480e4ea5825204ac7b447d580520094373818b23da029c3ea80a09d430b8c16f81d5023d1e1614987849be35704290478586061e126cec529094605ec69cc4210a41183e30795031a710876355821d235d36563648d610d41360617180cd0d4135861578d609af7013c9384d7983ae058a6b0c2b10055357e355937e9abb04ec6f84d5b8a66446c01580ef0985356634f82de9aa314a469bc1770a41349e06280c70d4134960b395409a430ac416f4d1f839a153a68ac0c3036534463688f030d5e34363568d7899934fcc9a24cc78dca330e2978ea094a3294426e84eb14c132ae00a852f0516136439081ff2549327623683e494b3296426e84eb14d131662728a5a94a329442728d2697bf355454b84df1afd2ef618c8a1e96ff2dfc26e84eb13e92dfe5bf84e513e5296669784e514b122ee21586fc902745e445d42bb82ea1542145c6e9002a14bc15d86a70e421bf431b801509ee1ba400a852f0d4e1c8437e81ff0ae210e44a084c10d3e126c409833105152ece35586af1b012eae35586b1198d249e90d81b091ff17ac2f78c62917714bc1c584870e76132424e88bb0de6459422248bb8a5e15c40d49165088d21160be8520907b1a4426048138a5e1bcc47f47ff888a0242145c015067a0c2c40987190a5e0a2c36cc5710a7e07d2308c4170e850dd62bb861085772e143ff80150e4207fc15d852f0dd2525c1ba8cc32a7e17bc36788670ff6205c36c869f0d161bf431b883d29d6205624784b101aa205236cd53f292e1b64a75848f198617bc367928929d10dd615d87ff292e56140b3817d29d6123c287881910d20dd240ac1ff0a5e21123ffc6e9002a14bc39087ff0d161bf41568693053e1a7c2bb81ff057618dc41e8bb31176249c9ce88150d5632aa493cbab0632)) (q (ReplayFast.packedGroup 6 0x16342ee4995a2361302419c833110126364c68aaa932351bc577498d86322b12416d3ed105a4bfa4c2c42d0911260626e9445235d25ce2e285bd21f125be41787fb0b4a0af4259496b861a1a2c89e8633232125760d586fc9273069c0c24935806202ec0c780b102de4a940364931882e4e5247cc4550996383a476c45906ae0e9a474c0bb037605ba471c41b1c852346141827f0442189a458c0c9272d1d860188760914b0d4c2568378913f18c43028ece9017195c468471d8b0e18a230dc2eb2625043e03180610e39038e99380e312524afc4cf810f04d608ec45584ed0bce1b544378829062625bc8f593f2821f028c05293270e36043c071880b0a921c54494806700ca4d64294831312de05f4187830d0d161a742f0861a90e30e2c920480ba6a624a22adc31911f1135e30387ae827f04bc81140e3a64e04fc997823b09ae202c09f806700c2038c08588c326ba21bc414855b1dba0f923c9c0d52641156e11d880b09ae038c085813f264e019444f833104d6430c16290e289af138427188c281c704fc031903d04d6019c030813f07ca11cc40580631e96135c15086bd04760294051801f002e152445880ff12623f8c949855b114a21c407180e10f25156e754855b224522c624d895c89af04fc4059327047602940518899265e252c891886710ca20bc4028549231a19ec246892309ae458a09fd2bf027e1de644c8319112504fe28384d910164c9c11d80a5014604fc4a5912310ce2194417880511c615248c6849b0cf61de426bc369072224d426b859c8ef3252c11d810b22462194402918d0cfe4a4c18f886f10521de438d88b1098e035409e81db04d60d3a471c0a5014614942a448b18476019c0308edd07c1135e2f78944827f04fc458447998f256720f1c091036d04fe40582a1264e141c38d810b09b21af411d80a50146448c949886710ca21bc3d987b5100a1de441482cd0a920a5c8c684d70a12149424d8495092604fc25e83cf07921564031806103ba078c23c81351e923d3422a85bf28d911e635384a700c6018479b82bf08f2374a09fc6a7094e131c06a813d027e0afc23c81e31ba5202e99388e31016245a471c2e926252346033806527c91cd635a8735250123160be9470911f0c4c0b6488d8d2605f475b488b81721254269488988ba081c431488787d2189a442c5331dad043e05280a3021e153a38ec1fb01e6056a087c10f014602942a4871d06322312405c31911d11c7634986911016211438e480b8a3e210438ec313063223b2387c31b11a1186e05292ed0c3619822e1c31312d5170629980f32a3111e6445888906260be429292ed110d056618d888e82ab0c4c4b7410fa64e1b1c48b810f047624a427086a900ce0194031815502b24324814810b11324d7427f886512462014167c48d09a1056611d810f264e055436389171252138435486d310ca1ed40ac867f099a0b320acc6a9021e08ec49484e1264e1b1c48b86d310de20a4432880510ce1fec0318061231a22640ac892323c2156406a81db12e5056649486a9021e08ec27093270d8a24e436389170da62194402918d1132029405184ff111a15220aac6c5127224a427086a902aa16fc3678865100a1b1449c85c30d8e245c3548159099a0b0c39841598e1a1b1449c85bf0b8a0e8c44286a900c6018482b8f4f1cf6134c82083d5092a099c4a29053204a11e46e941558d8e245c36289390d52019c03280630e1a1c440aa84d7059e202c38e415580ce042c162889905e64372087c10f257e252a087c23b0e1e4afc4cf93270d8a1b1c4e489691262043c386871102aa17144c082c505e6439a0aac6c513921b1c4b482a10d520bcc4c8848d00ca007c00b8159271e478408087f91fe21704398410f8e1e4afc99386c712d224c4093899f28062644354823b00ce019403188e3219240a40878155217924c64cf94031322018c00f8017118603fc283810b01be3f8a471c48d00ce0bcc0ac91e10ff2201426a82c5126243720acc06300c20354070815b03f6238a0aac06700c201947ba815502b23fbc83a80e101c601aa4c0c2f312622644031801f002e4e3c471810101c23f824b9c2f302b51c3eab4870e92bb029403380610e7612241f2470f933e1c3c174896905e6230c085823b09c60294051806500c6273c99386c513921c342a4895d12e640c42df826b20b125ce03280630b76171431d902f205a27341ea83cf230a40ac23a898492bb019c032806304d60b3a498c33113011c3e05280a30a9e267c3418691048a018c363871b12d21c3c39d853109fe230c37e810b264618d44e090208e1f1b1c4b486c51392273c11d80a500ce01940318985091211d487a90c120760b142e290e10e1e4422458c319122122368b1836907224bbc49a4871914a19162738f1a8c230bcc0b1423b932a08ec49843a5a4b61b4211dc3a5135608ec4ae806700ca17fc94782e910e108ee05280a30a9e01941d289ab00ce4afc4d985ff0bbe08ec08588b10c22269c35780610d8a195c4d785e1135a17bc2b9926728360da430b83e3091a50ba308c3a51356029405185fb174a4c621d2c23b257e26cc35785b90c2219144ae810b1162268c49882a10da2219c3fd83a5134e22344b9934d135a161c31885af06d20e448bb898c874b4afc4d986af1346184403280610aea) (q (ReplayFast.packedGroup 6 0x604acd542b88d619921bac3e906e9499e9338c28a4d70ff431349538bd62a3248bc8ff18ae17b462d489d8d4e254c44e80df122d499e1b78c169a5f147c8ad411581720452120c207048122ae23484a988e2189a1c7c82f0b4905ce0be948482bb34bc0ae8173095a12a493580df29b21a941c78a650d5625bca15438f871e34bc0b9926b01be29ba1c7c1731a5e0e3c93580df29b222ac1898a2e91571bc434591cb09ce136437c8a63115614fc93354d98d4629b2a68c0711caf395c476526b8d4630e4767c4eb141d34be3538c1b1a5e154c0b986a30d4e3b3c2768319136d3b3e0b986a7063227ca697cd2f0d4e34a2697c1730d4e293c1c7815d0d4e04dc6978d2d0bfe07fc75d4d2f8d4a1a9c69586a31a66057457fc2bd16ed261e18c8b86871f05cc1c748d984da37921c7c6a729b253942758aeb01b6306a0b9c17305e6057412d8f0882e70bcc06a84d900ee059458d88d902c2072405494ed1d9e17fc10086a50d0e1a0c34586a70dee0d1416f817324d6117c313898682e7136406a816102ca23640e480a90df21a9435386f707be05cc1c7808d08960ff44c3caff130e5394a6884e7179e34ac3058d2e82e7072435286a702e60492767c6a50d4e0f8c1f2826f2b563b3aa76c2f302ba3c2412d85ff05e6035426c807702ca08040b081c916362364341868b08da153ca7693891c39541672b8070aa071f443e3514988aa452447654ed8df21a248b7921b1fe21482a75c43b0601529e2ba94a69d1f02bc47684191d1d53a60e28f1ea53b02cc94e54e58d4630e435186a71a660384583549388e2176a933c1f524cd3ee62f68a849d5734ec2768a569d1328741158a8694ef139c2758a769c2f2be406f8ace9a97139c2758a7a964335146aa85e91a952c6e17981fb02c92c166a185eb1a912c0658d85e91641057626c80d50d461a9c0ae8c391a66037c0708a6d160e01dc0fd94e882bb0354a7284eb09ce12b426c86f90d4a1bc435394eb00ee2c040b2815d05de486c0d889870eda075c092801902e6023c6f68eab1d123ee470b88570632216a580c6a529ca13aca7584e7160a17bca498c3103fa03845804b059aca30dc0fe80e1160953ae53285ef14d553a654d816502ba0bbc90d54e58d4a1a9c69585ef1a61536e2758a64a9b31a9c50789dd01c2293aa68c6a7160630cc0708d2c914b00fc4524aff8d461a9c88f8d7e930f1a9c57f8c2f01c234a246cc6a7130e23640708928a99b1b2417354cb8b1a18a2a5bc6c3231d526e862903f058a4392930c57d0c7617b493052d5838e080a4d3c63b134e4b52a4bc58d0cae18a2a46c0c3272d0d863538360a8df0d8c28d8412a8db4e7c7485467862a27e2a2fd14527cd516632b85daa88b18e48c7542f8bfe09baa0dc04b0129506632b918ea80727e49fec31914254fe618c89f8a7db14c41cb84c08d8711c493e42f18d860bc29f4c47108d23a128e5c1d323954e2e36286570bb94df6352895d088649029b7c49b1e994d662f78b10a67f1a9c373933ea6a71abc8c0436d891a1ad494084db06d926562998994a60f0d541fb930706f54ce60218090a65f014c260532d8c6a16da991c533098d2a6e37c81b0905b20b454d531b8c6254da6bbcd77151e137c6a54d598d22356230ac45d0c294c6626593e8a62700d41aa841b26724186055806e8ebb06fc05a875c9f8714c42644fb99f7206540c78fc29f733ee40cc90609bff198c6ff866490c71174103835310c54afe22e8862874b0e943394f71a65a04ec097903c827f3dc409d813e9ee33dc40988f40a563009407c52a5817e044a941c0bf02dd499e91c857083d706ec0f5525b88d2147c98151d78a1246762349302963b06f458e51918a1206128c2c21f04fd40260df9008a29f132c27750f586ae11641d450e7819a0492870cb3921930c4c5b2507583a6060a82cc1d70245015602a802b0712390a7a7c2911e9d415e55a8319159d07b60dd9006822306f40f68110a09b0f341e88570a0631f3c3a8443d816a10f2817c5850bee16c2814c1c903614096064919ca047011407f4ff188ce0d741d9400b80160ea4006801309310d961b285210b660d6c2104fef88ae155a38ec6310e393f8e2c293f89eeb016c02e82cc9e9f4dbc9be4f4d88063a42324c6490e013c6e06081209dbb07540914dd38ff62162651c52108d20d6c710959a96ef1ab465148f39ba62dec5bc85ef16e617b45ba8edd258a18c45bb85e70b0a16cc37988f316da1abc594935d06260c6c4328b551546449400a81ff2b4a0c7c19891bf16f93b766e98b7b16f217bc76e4efb86362ca276ecb7307222dac1b488f316da1ce68bb873926b93b5e2ef83b101513b3e02a8759046d23ce5b68dd316f613745b584e116e214ac27289f109b2179c4798b790bde17b45b98b750b0a0e4479485b322f603d4a9a4eb788a611f273dc31316a9390e02a82369ba70bd42f3871f229e374c27e8b6a9ba7179c38f914f1ba614045b84dd38bce1c7c36d8b6d16521b0c5a0914f262214144f84ba589c2475a577c48d09ba4ff425849cf9df6155a4e6c6ad0c9a1c021b2c69b0a420d9421049c988d2102a4d9c9b313f2139c4f949b7971a2edc2748a02936713b42758b82935f190c2f692b0935b1b94319915c935719ac429859c909f47cc42749a7882e19aa4d1c24b0d92) (ReplayFast.packedGroup 6 0x304a8a6c6f5089d43961968f12a0df092c9f24303a1ca434c181906e9d5719dc2584d67a732533269fc027003a03e257bcaf701ba037c5664af795ee036c6134d2997a62edc23a8b7a89d334fc27484eb09da34a253bca771d5534ce234927c89d334fc2748d669a13121c8a944e99a7e13a4699482799de0c4c628456d99be0c4c61b442f9a120c4c63842198432030c217821901864e5c10c81a1069e1c6c9c9442f8e423c4c9ee81848433086412c82dc843310bc10c82dd00ca57aa10cc56d23524cd416e806523ea029c0e3834f0dea45348cd81892412086428388270726131a8cdc6f523ea3e4c98284c70a0d4536013840b229a141a2b6c72127ba3c4c8cd872105ba06140c3928905624824170834f0d0615b49b38e64885f46a421786991e264ffc9bf8184a7ff1c849eec1c7069d294e5298a7d14ba136c536537f804e0ac417086c9197d1a660e995c68863074c0c5442f8a9646a4217856707c910be2a5842f086210cc8d4869905c21b247f883e48d331a6434582ad056239940db81889fc34dfc9ee8fe102723d129eec133025a3cea529d3dd2c02294a9eec4e727b94ff68b4854ea513009410c9209030547d6348869f05c146a612d82dc9e271c847894fa3a66a096ca564fa18dca49b48fa49ab8bd215d44d54e6198c217b46344ced87163f0a666c6910d263e846668ced2a9239848d486c51f460c6461e51a9a3521364272888527f93986aa486910d261b146768fa3199a3e845d08e6109b2139444289f8a35312449ff4e61a35e1a4c6c2c491251133b66c28ced19b136166c28bf906322d726c2cccd2aea3e843488323043a519c44284d91925333636286930d22560c7d18ccd1b0a33521b2d3bf06c9361618a8b82999b1a443498fa12aea3334aa495830d8a3e8cae085291b0a1aa434784dd091a46bc4329125100a46a42698323021628c40fd84dd235e219c3fd943d130254e41b480d51cc216caae0d5c119d5560e36285469b0b3334ae795830bf63612ac1c6c50d261a447d19582ab9f1b147585583999a560c2fc95c18626312aac1cccd0bf233aa7d2c63104fa4b4c71e4ccd8d52333443386d30da217bc88f4ccdaaea3e84ac18b83199a0c8c7d2958f89ba324a7d2cccd19db0c4c6174ccdab062e0c5c987fb199a3e8434984dd091a46bc5d0928916b93336aba86c50d261a44ac7946f09ba12347d18ccd1f4a33b42bb861717f1563e7d18cd8843b0c8c153810b09ca0872ac1c319183e560c18c8fa10d2630bc60684dd091a46bcac78c3d062a4a245fc558f9f4a0c5400a8bf8ab071fec18c8c2f28de307aabac6c916920c645f1546f89ba51d2a1bc31f26ad4fa61b489809f4b18cc36286911e9a05dc7d253bd862a2fe2493c92702b549161d783669f473e8c4224fa5a7d2153a7d1d1cb2b813e8636294b29f3f07642a74f9d880638fa7cdc63300293e6637483609f2f1a7434782de9f2b049c07e90129273030c49c4f938dea06da79ac355248934be32f866508d618b23b8c08b24151d4e3198e848e4b10cc92045d98aca34ba172c0352af9090620a83f6823b3e8caed811d277a16f42df8fa50ea63e7a08ec72500c601947c98f99023a0904ac7896284831c94aba8f3500ca3e64a3782c104823e5c12f8f9a8483090401982e4823b3e6c39283412aea3cd40328f9900c651bc7c985e70bb24ef47ce9437038a1dc408e8f948e4b576caf38fa5277a02a414c95751e6a1144ac187251f41560eaba9582ab6b11acac54ccb88aa332aac8c5870b693e8eac88fa2ab073cd4a37c0b11f2b560c7ca45d9803e4ef4af495d91f3e51bc7cc85d92b9e56d2af5c469015157a68b08fa4abcf4ef48b04d2f88d234ba2ecc01f277a1762ac7c2c52b1d577e3a292acabb311b4aec55dba8de3e6211ec2c5047956d6aba86151e693e862368f9e8bb356d47d080a88ba7174c2ec86a09f43118c7d055cfa8de573aaecc01f277a02a2ae7c01f277a02a47cc829908e23e92ae5c457053648daae2c45d0b8a0ea2039c13b00e556f6058813b00d956ee3cf91fd0fb61cfc1d4800700e154c61369530ab6b02ccada53bda77a56d2adbc5b90cc94ef69de80b12b6d4ef6a378f990372075c0ec81cd1f263e749de8f94ab6f07347ca55b5aaea3cd2ad8c7730fb60eaaa37c2571f351d6e059875a8cf3146c33c946eab3f11bc1d9559983aa0492acac45306aa0fdaac8c26b1f3552d6a5a85f292630d54498558f9f360d047ce411d824e04bc08e8f92ab170184054558982964a52ac3c0332af9003e007823cab070d247cd557d816601ba2f8c5f1075155d61348f9a8be352d42f8557188d251baab2c2990c29495628f8d1c996f447465b4fdf826604e409d8fde936f02c492a49b3936626daaabc9e914bd5556aaa9557154a037c54e555781b60374595555593e6274c07089eaaaa314d42224a3394660c4c50a554786a6488a9d3c455274d3ade20b8eb68eb31a94353801b0eb152f6103876ea4a7494c23e49e393c62bcc06f8ac893d327a4a5e8ad0aa7f09841f2553b88ea1572a9cc48d09ba12c2a9bc39123564acaa9ac52f0f4554ce29584f71e51548e27b93aca5e30fc4978850caa331a4c34e85daa7831a4c9e0550b8a461482a84c19103cd5166362858d28b10bc630382f0a9db00a401382b6a9cb18d42d754d98056)))) (q (q (ReplayFast.packedGroup 6 0x587627b961b8a561322529d11b098d13a62748a52ac3303b4262437d895a00fc1be56178dce1a84b0ac4a3094200aa9a4c037032a492a978c78f08413e860e6857081433e8405052618afa18ec9784eab8ff63aaa220c4410601417e3569260a02b0c5c1898acea0130c6c62d5005a00a06ec0e09010a00b4d248025003a00607040de81c520bd400e80181bb03864052801d0092005316626e8c58ac270f6c7ff561180661d0a30ac0ab0c291e8635387a0ac1f0cc4185560d81d606ba024c049073d582e88789732189279657b89e501c2286a882c31b154d187634d861d0a412f065e48bd30bd22f026e2c1af036e14a48274007a21a42b488290f7000e430a6dfcdbf1b891f7e9a087df11d951e61b7947923510fbe0e983ee9c171a4c34e85dc8897112c7058444ac1311ac9815601893e03e2ae1d3ed0d363c8aad4c24704dd565627f8cecaaaf13fc8bc552f83a6061aa84c4e72545524e32b8e84a8ff0e34ac84f3782623cda4f4c9e92aae2bec06d8c2a9c2f009c00e810094bb29743c6472b86a61caa52ed21d001d279e4f38e1701ba036c61449e794ba279c0708a1ca8ef1a7415894769a1713ac6854293852e0a4c85b4285a7c20c4c18d8ae2843f087c1425075a0ea1482a2fc49109a14a061919280a89b30c466dc31319b5508ea118bf5062e2b02a11c31b15bb0c4c56e54118d621aac64f40ed81da03d40154421837610829eec58d2c014e9eaed80148b8f17a42e34935837624d211ec29704794e2e05a93a6936f06f44db47d58dd21f52655c59919550a2e2cc828a902713dc409534188b24d0298dc4172b293e863718fa0a54b1154707528588da4a128e7c531284546b62c6938aa2af161c98d5061805e41824c2c45f130923a60c788e88f3f1b343cf50ff8352506a752c1a127b938f63188e3c9b03073c8e74d0d8562360263dc4fb22ad1a0635a86809097006463d412d825a3a923cfc6ab1a191db6296876c8e53149cae14699855e54ba32ac51f0d31126602891ac884302b4a84403981f203f40299162801f0704952400da43a497c0078728800f081c98591fd0e7e1e7c3ed85c508ba332c876800d1fb20ea400383572afa43fc7c38433267100360068207261647f439f879f0fb6497c2e2829908ba00e4057957d09323e1c210826d2215003600688888843025c04e884b0fe619a432a847d0752182420a841906a2108487f486b853221aaa04c0f701de163a9fec52d0c6a121c1c68444a6a70dbc273945ea3eb13b4a0491b49e5314cc07984ff1e5147c62ab850d08e60fa4aa84ed7a8221b52730c6392ab937262ba95f90bd251348d44dc188ea19ca636c4e126a5222e17494668f3b4e24a3342a782160a9a322c48d0d5e139c369864510ce219443787fb100a20a4a9c917709a6222c2ab803f037a04a407280b50ec61e72635c3e71a0a0f9239ac1cd27f90a9e19182a70e69310e31c8cc8984b16146124c35849a088a287c50f1b813096a4995a88a1f143c6358bff8a0220c259bc2a7233d2b2e390852f23e23c4a50cc60523e9253e1c184c0927f253c367481589f62212287c815184a1a9c49f8c6d0a561e8c29d8c43186a124459b8315063a2ffc565958503fe059c287881910d2448c6e48a18902b24fc636853b188630d424886af09ba1b4c43387fb102e4a8c2878197102a2b2a630d25d0da124fe59b893f0e42318418f81d9192644ac18e84d9159631a6297919698c331847308b37062a2ffc37f893f063a2b2c9368ed698c331845ff8315166d2d2e2478b4a974703545d14c6198d233243218c6126ae0c7c31c893f28fe3b5e789825704d6250476b560585d23c4a9e2c6052959372e06e93c52a71372637d85030de615c459b893f062a0c745ff8acb128248e26e3c36f1301370659b8315063a2ffc00a8aca9b7f36fc6e0864d1b8d36fe31e86431b7d37166e28dcb0c763722b01d08d208204bc7c5534780f20164055934690d711742e2886a90f306fc43c45458a86151405456018cae44ec31755fb8a5205f4aeb4d358b1a164414240cb81960ada419cd3509d629ba2e3c575284220cc2e355f58cca189a4d5c643135557ce29884c0abd7042c16653358c064cd2af4d071204e04bc7b94f4f841e3d3aaf3d33902b5576e319913cabb30cc4a3355cf86262d9aac8c6312b21571e22a847ca06300ec1bc9031010d570627691aeab073e5c2ee558189c24d72abad0a721520b148104dff9bfe386a683c3131a0d4ede07b84bd2b0137fe6ff8de2a4af123435792569bff4edc0d985ff1bc6019c032871303b211c42a8817d067e1b246ff484788aa211aaa4c1bd03cd4ede294852f276d533609b8d92926b04d449a546d8936100ca3684c6a95b0e3499654678e360d3c79ac6c30e29116e22d8f3493c7278ca3380dd01c2285aa33ca5701b6308aa07c72125d94a4617592909c4f1f4c3a083a7013601b2395c07b04121cac71353378b3601c499b837ca3cb04dc21e91e51b251d8605d8760a80306cc02581b0a7ff014402681b4a7cb030c0c253dd8186071c0c253d58ab2503c28653438c664d0a9bfc02904fd44a62f79128a67b0c2428e51ff8d6a1c0449691ff110604a499e53679dbe16ca973c4750cd54a2641787b325ce167a8fad3d52a363b7c9699400a3530dbc2ce519b87324e12609c5850bf2) (q (ReplayFast.packedGroup 6 0x5c969489d802e49f20e5c0170395226600b8c7a83eb005c0fa4893802e3a1a445c0171c35214e00b8e1e82d7005c0b5480b802e48e2054c01701511e0e00b912a8057005c0154779802e446a387d02505c11b6600b87190db11c16aed8caa85a30b4476e423b8d8e08ea0acc5ef02b1186e33d91a88c2b0dbc9a986750cee4aec2ce45e3a99e4f9a1a5c4eb02b1091629a89ac8477005c19a888a835f18e44a44159a99e50920aac6c50cae55eca49413f802e05f494c84092b35043e462884481c7038c1848f4c821311c42a740e38c66100c7ce862b0b1a378a052d64322a1028e3508067802e1e0a032c5270c664bb2031c335271d01860bc960c80af49940db4023870e57ca010d0ff035203e407e80c70e75007e060811e802f005cb1f8830802f007c00b810f014a03fc03380a502aa028c011801f002e015c030825f004202441cf8e81036e227c0d7402180c2015c010806702aa091429a938708860d2a030c0570212056202bc10f00ae0552010c155021e008402bc1ff01c5008600b80210d4a08dc03380a500460e7c37c86870dee0554087806500c22a6c0db872500ae0d0490b810904de18b44618893116a22642ff8cab045625e202bc0670df205540db8725021e0194031806128ae015c09f823b28f21de211dce291d4e0b1444e413f802e0084352823702aa063403280610c35019e0528155031a043c122806700ca018400f8017027e09ac1a4834105d2097c07f83e107c611cc26c85e32b3a14d49969387047610fc216834b00ae1854162861b9d3a377c75f80331639185609f83490682005c08780a5003e03fc030806704d60f842f1959d02aa4e1c2168535048a10fc1a58057031a3a9c71d93711bd1015e033806500c6018402b8e6b1c9e388c7338dd11cbe01fc22c80b1006204d40df9207052e39522f1c06100ce04fc13583e1002e043c052801f01fe0554243847981223a0211dc96912c225942f793ba827f056409f84790c0a17fc13185e709b2005c08780a5003e03fc0aa806500c604241a281ff05ba08ec2f189c112c659422f1c06300ca005c08780a5003e03fc084834505ba55d45bb896888f3005c08780a5003e03fc0aa806500c20084137823702b204241a681ff08f105660878778827f005c08780a5003e03fc033806300c20f7c1f18fe108e6179c2ff8605117e224c45a8899117219cc115885325fd02960aa810f048a0294051806700c21a9c09f81592c82038c8e2916307be07fc2a884870abe4b749f9851c82b304fc033806104d659041f1413f82aa14cc353810f048a019c031806106d20e441c5815904d60d241a082e904be0d2cb2083e50c6e11cc2f188c3138225a44cf813f0216403a2f1c155021e0294051806700ca255c2f1880b278215443828615074a17bc4e188b512c2266410e89748c2b2514189897e8bc7178c4de89c68bc726e41d2415987220554299810f00ca018400b80212c8208dc13783cb01c61c848cb4155821e05642f18017003e043c07c80e326b613940aa861511964f2427b88d48c2b448c43387fb0636589cb2089228b870a6430a455b86a60de20aac06300c23f841a48ea8821f592c11d89111296179c031806104d6043c2ad861b10de20a40aa91eb02b5156eb25823b122213842ad892882ab005c046812700ca018c03093270b8605549f9833102a2438c8618f87207a4dd47ec45c38626232c18e88e482ab1c3c48d410f82aa252c135964b03f6043c993892327e6170a0aac94b04d6592c11d89110bce018c03084e70c36219c3fd89a103f64c9c0ad93f301aa05524d0c23b09ce186c4378829094e486230dd64f25c21b3c30d86af1341252e4e8891192220c644a549d193a20194030801700420bcc11b826e93a352fc0318061003e005c17986112c5a07ec96581009387270c2f789d0937326e42f585ef138d594e3908201069d52feb2984d900ce01841f0850309fe4c9c1b4861b12ae52fc433886f0ff620a4179823b00c6018490c81fb02b64fcc06a940b0b86248a90cc23b23d64862b29c4d908e6140c993823b0c36255c77f415982b22262b28c1db22f9258e35886ad0bfe258a4bcc31312f12dde4b2896116ee258ab20c4ff2c8152fe03380610da21b4c2f394beac9f255c367521980c6018400f80170202056c07141e183c248620aad1e102aa24a2a3cc12f0252373a0f7c4eb01ba51e20f4c1ef012e07a2b26c6a70a561e8ab25c06300c208042818610ac93137c8bb4f2f8a4a3cba4bcc97524ee25e2977c5ed25dd402e03f807b20154bbe356863b18c14b2e033806109fe4b2a4dcc5ed137126f697789bcac8f0e348ab5645812e01b2a1dc719287547a68f4800e8e73137439c56438aca4c82b20c4f701c558fe282850101c52dde2f68b76ac7b1ac4630534f891a4d3ab1dc63b0cd558e61c89156ac6f18c43d156358aea17a42ce563384fa0c42953c053254d58c655694aba9562cca890c49b224158be559831b1671255e35786b112ad58b6030806302c1579e90d95e6a6c718d41cb853126c558ae1c694e481a30344aeb56298a661322b13c0dd2a712f3e5e78b9309ba2e0ab12cb3109ce2caab11c31316ad06be29481af002a062a7ddc07900fe3eeaad8d5b10225588622e83aaac3f1dac3d8837a9a3336d46b78d8b25723462a08c6af2821) (ReplayFast.packedGroup 6 0xc645578f97264d364606f84eb232d33f667e8d4f885e179c18c83132c5e2d94904948502f225d267ecbb3085e179c7e893551a9e13ac18c83130636452c9a58cfd163205cc6c84d4fa6aa3f446ab8d4f282e34c42728d5e9fa34d5418c92d31fa228029aac42f146f179c364824b2aba28dc98b5353855a1c0a9a5c6ad0da62194892886710861fec06f9333232e0da411285b30d3a2f545e6870316c94cbe59a8315063a2ff400a8ac8a64f0c64189831b16c20054557530fa5a62ce46a5801525c70c546004d4b863a2b3269ecd4b1a7a13b452d43f1982a143c1f88c44a5a70c64189962f002a2d926e1cc631a92370c6c8944f15194b2e11a823300554aee2f38fe32a3608d401550338ef240ca8cbc6d310ce1fec3d99435057d3096af68c2507924d2c37d86f32bda4efc8cb8570984b4d2c37d86f32bda4efc2b883b5184945ce06191729f4b16cc2db869b1f49465e1db8c24873b16141ce9196a06703b49ce49b98bce4b8c35285af0d361a54347903286730e4427f89b88233046419c82dca4fb0bac199811905b948e666984e119a909561dd8255262d487e69381609373179c97185af0d36162c4dc51ab9f0e3ff409a90889a570e5c8d593ec8e531ca42a74ae195c2536c6955219a43234b42728a56a43313ac26e8a66a42f0e0c465520b8a461bf2903ce5107c146a600c8090a33711a4170417783e614a40bb92daa0eb07cc1a74d6791a218aa170c49b0a4a41d4061852084ef0ab41968015290a4824a1c8d6682371b24170811b04ed44868b980152241465e353877912c1446688c887c85bf0b7c72682e2a2c314c48b084c309820e1c07651618a6212743bc80ed073213224cfc5330d36267c261470f855a1c3c186511b83e203c40ad50e9a65e130a819c499098d3b3e7678a0d09ca306a767c4dd1d9d20ce41984dd09ca297a804c3b10bbd33ae726816298af07640544ac7870600aa217cac70bde17ac2178c57178e33ac5e382e90e4207fc678831519f933ae18e8b1898af2b1c2f78c57085e2b1c2f7900919d62b32804d0eb158e17bc2178ceb06262b8a7ebc99d176510be563842f11fe2b1c2f585ef085e57da6e2c471231d35967f883e098af06348758284904f309c6e58a1a80c70bac031442f958e10bc2f782e9049643ac2f3856d1b8a209a217cac70bde08ec875842e97f72fec6b284e514f52fee27684e114d52b1e5638bfb20112c463579125100a4d142dd945e958f17b45638bfb18ae2c427e8c2e90bce0804281807702c604643c18ef5234239441d68d0499e30cb41a74ac797f643ac8748ac695c3139426e8a54958f2b1c1898ae097f708ec7e88bfb19e235bc6dd872103fe0ba41a78999063e13dcac78d4299e317b439081ff05d20d3c1968cf09fa333ac5fd4f9785d6397e281899899d70ba4789833301520ec4445906e97f72fec6d085ed1b3e312c875831319d52fee5fd8c5b17f658c46b78e5f1fa12c6e03b80f309fe2c6a72fc2ad1cbe55141868dbb063e2e9272fc16702fa19046c54cf98cba02a25fdd11b0bda33c45fd911b081e33e45994dc58d922e946e28fd499f3092c364823b05d2179c1898cf91abe324c6e2c639063e560a681c0ef0055336e19a8e5e97f7446c2f6963117f6138466d8d6a97f717b4678823b17f5336e12586c9047607ec17585e700ee09bc66d869b0d2a1a7434385911f2e0b8c68188eb022e03c46e24cdb85d6179c1258fd720652fee5fd912b18bd2fee2f38cdb04961b241898cf9174a3f5418f86391c163872599cbfb062a2cca88dd11b2c6144ae355912aa2370cb42f690eb223544ae6af86691dfd446e156930f061a361c0b386411ad543ae19682e9290140268048b1298af0c6c62b50e9862e0c6c5fd50338d92177494783b10cc5403e6868ea09faf179c364824b0bba19647eb833301513f5e16e811901513f562708d5e99e3315c1898cf09fa30c4c67a4b0d961a0c6c6254fa58df6130279ac0c301f53b7e17989989dbb23544944ebf85e622624ccc1ff13313a3632c80a89d0f00cc6f34e6b88ea40ea733c6c526a9397e36382eb13293956362897e9c431244a5340d381a6466c0154e1f81663a3270dc1c902453656198871b0a6607fc0f98d950342210434989c70e293656261869114310a267d59021051240ca6b0c357111126b638d83451359356e6ad8d610832105c7e84d61a1d210747ea4d5b9fae43f420d90ea9a6704bc0de8df4994715040c54c7b8a7e2dde2a080a880af015c0da4acb806601aa529d5970e292056299881501e607f428e81b094330cc438d94a10e290dc67008185056a0dc236cc6d913a3150440546d98a5e1b6200bc01714a5271e00b91609387005c9f5479d802e1e724e0c0172c2d26f600b96149373005cb0c4499802e12624d6c0171e6903b600b80ec9343005ca3b499f802e50224ccc0171595151600b8544932b005ca33497f802e57624bcc017276d25d600b8fa492d3005c9b34965802e34ca2c7c0170b1d1dc600b877092c7005c90f4961802e36524abc01729b1252e00b8ede9293005ca5b4055802e01524a2c017132924a600b95be9247005c9c4491b802e328a361c0170d85244600b8a1891cb005c90541f1802e07c246ac0171c41232e00b8d5a918b005c6b048c3802e56aa45fc0172aed22e600b959a916b))) (q (ReplayFast.packedGroup 6 0x245c9e488269397272c76689be8f47328c3d14d7581fe11e2651c52f03fe006411a8395280216cc347853b1d8e0cc465147a38a5e1a943d181ff18f211e407f80c325b9321e048924692a7491c0268090894b44b429d84a4927b048478d849f2759209e6b785eb1ae91cf64a98a8483ab4ee40ea86108e73179ca6d8c8724c61ce448b8cfd104e1cf42f694ae904f24f41ca8dca8e7b498c39c8c87122e33f45668827186d1ce6931850f190e536caa286a519fa351c55d934b0e721cf26e5c50300ee45ca39cccfd063a2cac59687391b9627aa39cc3592b5a33f42dc85e70a0646841d8873896272c4c2f69358a4c7498c18c831b1a8e17b45575263a4c655b4643526386320c6c1898c8729b6179c6a395430d4a2ac45528aa126962adc31e926313a624f41b49374a4c713ac6af517384020bcc79381650201353e11a8c129a871c84100876c98b3316469884eb14d532266a18a85279235ba643cd470bda321c6449545265e0e442f394052bda1bec55d8391046a08cc4a78017018a45ca55dd40915762a72644cd470bda4dc46a383592a8a50f418d8319154e23cc54f8aab0d7a138470c4c879a8e17b4643932f1a8e17bc6448c871a8e0d646a7926315722af49098ac4a4c70c746a78c871a8e0d6447993b724262cc26a7d575190f351c2f693712af6321a644d43d2c61321e18c831b1912321c5554c8986b2351c18d8319153e1ac4369886f105223cc2118aaa990f13842738d4f179d2c6658c94a519112c6627384e1190d0af606a82bd24c63cba589cb190bd62c4a695c6351a55536ea6d84872ace536cabdd43d2a8955de2f78d46a9b7536c4e893ccaaeb589418e8abf09ce2b12a71c4e70636538a65dc359196617ac65d54dbaa8a536c243943d2acf351c2f69370a9b7551423994db2aee351cab3956d99fa5512ab3d5670a1e55d418e8ad1157a55b456155778722126c95993cca9b755146a385ed29b61214abb850f06b217b4a0887390e7b2afc5688ac109ba1cf239cc5e7063a0c5c5968b2b164e2cd446a84dd0e421ce4369836910ce57b43fd95a52a720804aaa55778e4212142f3831306360c645528aaf15422354553937527920da44e995ed04025692a6dcd4708e6559c2879575063a2b4456294db158155d65968b3129b62cf2ab3c31b06322a9c558898d29b62adaaa5c4e709ba30baaa2cd472a8717bcb184f2784023c9aa7dcc3709ca286aa6dc63d2acd536662884e7184d05960b280c102c552fe1ac8c8d0bde322a9f1c4650cc520f61c5844e8bbf177c9f185dd076a20f2a5bc39300a213224a7c77901da03e40158383002d03b627f84c309fe253c07654a589ba3252a51c3c12a95520ea41817f0a41520e34f91caa9030ef41b354778bd62992a33c6b1294932663568c98a553123c9544da79fe2550a6a6cd4d09ce369aa27d4a318453cf60c095fc980b3cf46024b3f967e0c54a1ac3131649509618c850e96672d7c599540d99b213945184abb862a2aeaa04c31d062e2c9a9dbd3b715714fb61d88548a7d713fc8b153e78636522a9dbc31d16494e7618c89d2a7130c6454f537586362adc4c08aa699331abc3588c9893730e5c4dc5371a64e4cba999c2f326654d9e170915097d32fa45a7536384ae3c4a9add2e326ab0c64864499d933a2eaa9a9c53f2b0a05d4054534b8e421b1419895850a761c541b8c1d306e14b4e96992e2a66714cc07981fb036e579c0d852e3a5c62ce295dcbef06322d4a63ecb4f062a31f28bdc0fd023943966348d7b1d013f469c08c449a970af4a064d47ac5e351c6a54d4f863a2baa5eccbd9062a0c5c1898a9c97b32f64593831b15412f6618e831915752cfe5ec8319167d34ee06f84eb0da6465c433859b0ff64cca5afc31306322d7a549c1ff002928de060929486b308ec1ac49878e3a08c432d840a91e323c498b404d809a01440db427384e630021cec389073910be1cb94e486b310bc2f38359130e0e4471e8a37152617b469d4cfd872214ac27b89fc9527179c2178359072238f467e898786b210bc2f389870bda0e4471e8a37152614cc4fe84f7264d27f62f38fa513fa1302549c31929f5261e6a78987152613945d9c31917352a4e5498bb30da6219c4328843224a0c641898bd5179a4d4c5b24d47863258ba549d3552bed26e629985e70c6a4d8c99680ef1371261e9aa8359085e179c1c8898715322a4c5468a6b0c9a3f5453d8d2d89ee4acc7d289fd893a127c9654987872201dc27f8cbf0b1212748bd4359885e179c6968e3d277e08d4318951b06b227f42f68987085e3f4469649fd885e179c4fe8d2d9a5a17b41ac93551a774cbc59a831d062a0ba456490e517f934b61ac8cfd96720c7418a8acd170a30024c3cb35070a0c7418a8ac9130e2ff24fece3d277e08d4318951b06b22ce41c2831d062a2b346008987865a23921acc42f0bce33f42f689fd1a5a4efc11283590f3e36444c34359885e179c1ac8d2d93fa049c67e85ed26aa1e7c90c86d310ca449495d8d471a9a34b431e91bf1faa0c7c69d85ed0636581457952bb824e48643cf86d310ce1fec18c8859172d27f667e85ed085e179c18c8313063627f4318951b1fa22abc5b08911134205e4a414fd18bce0d6631885871c7a1b9435286c904964c5c1ac92bb05d234324fec3190bda10bc51b89fd0636) (q (ReplayFast.packedGroup 6 0x354a1b3c40906cd38fe1b383ad075e57d26aacb051aa92a5e127826e951f09fc71f482d952e2a3c4168a86a1af121c3199152a19f17a454b4c818dca3202828c6e72415411e789853f12453eee29f8fbaa05317a45e444a9895202a2697c27f1a5d3eee39095a503f202a27d5c0a90f060ec41f24d9b8d3a1a4c6cd4f99880238fa30fcdf10a8d0c4630f83109f1f3e3c31b4f918dea0d340d94f8f8702230c1f04d75a852258a4ebd1691139274e4e9831d062a275a4e9cd7513a53dee0338d2e9eeb18cc6974f2da90a0cb478dd02505b93c1e3198e758a621132709cdd71c2604cc81b8fab0b864102709cfd921ee170c8864dd7a18604cc8134dcb9b9616f42df90fa9b9742f42dd90c69b874144823841d1f61367605992ac9a5f34bc3144d7785220a6414b90d683ab07541a740fb804e007407d4d75862e27ba6b9c031005e04726a6cf8f1ef618347c84d4ba21243f430690ce887310e43d04d3ba62a56ca69cd0fb218e16fc8874b479b7e2d1a696c605072234b268acd7309ca2a22643c49b190e0d6c290458fa44e163c4b04d018d5a1aac6a64ce787163cba4b7cbdd17c618545ed461b8c3625ba66fc58525d1334eaa58c1b09c2307a666cff107bd1cc62bb859d1bae1cc2651c3112a1a4f92644d2cb1fc50c8e19191c2990f126c69c49dd8e3214ac67691790e760e2c243849d0ae2483c8b2844693b7276c26e89dc98fb28342738a1297772eec7834c7581ee03bc4a54c69983e178c6064bbb8e5a0f6c78549e593ca2bdc52d4b478cbe4432588c63b25cd28e6091921b1e3640a23b0c0ab0ec128b6374931c8c2b139c30a4a27815e4d221b1c46906c5162605a8588908f02c442349fd8e4231a24c8c5291e59187637d861c8fab009c6ce46ef8dde1f524bcc07b1f7525a624e91ce91e312dc4bc48e380b248b23d1c033266d1d8601d88e28e7300c463a467982721d82293c52728d90d8e1b186788c4348646bb4617a3a646122c4c4551c250b1e2ff82c68adb264427384e115d5124e2fd95ec88f318d42d84431886213742758a2e886328b42728cd285c30b848cd840c867f13a488543078ba60f8217ec0770b0108be26c857109d1078e18a83191801074639c81e322e6078c179822f0e7207ec03b8359002a0af42f69371287a353c96480eb12221bcc1a792dd03a20cfc4918543209d078e0f186cd0bce08bc39c82fd06b233f439087a30d9607fc29788f1122255bc23c84310bce08bc39c82fd19fa078c1ac87210f4623c429781ff08f20c1c62c8c791b86124c2d985730d3a162c5138c7d133e30145a391af0ada185c4328b111889124e0ff852f13f90bf617e830783c61b342f3822f0e72124c1ac8cfd0e421e8c36581ff0a5e23c4488956f08f20c1c218c17d0b1208cc15b84308b1316cc4b4858900ea32fc2b1920688631a9411982350b4e2702183c5e7045e1ce42498cfd03c60d6439087a30d9a1b2c478852f03fe55bc23c8c7908621884513869d060e56942d94a27849e27f44b4807504de0d04a6049fd846a321a218c22f0e72124c2978cfd03fe179c47884312add11e63908c79072a484423c48f18e4231e400c88f0892717b49b881e3845e1ce424989fd03c60af24fecd4f287a35d4478c09103fe14bc68a8e8083c7124c1178d4f0bce1b340f195ed258a08cc4fe802b075e141c47883e307ba1b149f194a293fb1bec117943d0e7227f406780c52bad27f639c822f287a00542c286a50cc6034466686c522563012068c6fb0dda1a8469380d083c708bc39c80150926353ca1e85850bce0e144fe891101fe00ac96586fb04920a0c11193c1077609bc1a481e293fb08bc1c28739287a36741b48493002a267c1ac8b3f0d62198c4fe83190626352c6c889ee93fb1ce400a899f06b22cfc35891b9270245dc616499f933e2cac4e5c31517e5267e18c96228cc71b342744493845e353c2c287390d4a0d642f3839119fa14cca0289fd2bda0af400a86ed09b208941198b3f0ef2005c35880d501de1b4c15b886710ca1a843d99125199a1b14a288c050a1e18f48df8fd506462fd2117c4930e7245cc51c822f09261ce44138cbb06b21cf465184e5160a13dc409893d1ce908be249873922e6124c1ac8a390e7226743318c59133e08bc1ac94bf1b96289a4cfcc8918b5198e29787210bce13dc93189cb133e31a49b184630cc6177a51cc5ed0bde28e448b8b3786322eea51cc739092645cc2f787390926179c51c8b3715c20d640ff852f26a650445e186d310ca449440287ed19be1b746c2934528be1a4c34e86392761337e0be93212ade00940629524966f1c8440986371f3128e62f78b3293971c8427b912d18d112562c085352591124e9ba82fd8e720af600a92d2845f1b4c433884313960a2c35886d310ca1ed443388430f6620bc2dc82fd05420c4c7ba8a391a02337c69d857719ae185c24a849119ce0af4a28822f09250bf62878a1b180230dc10e8b3718e20c7c17e86c50e364ad4af85409a54615643cc9272a6eb1ce42f79359802a2cca207c06904dd036620780d8924f18f43f4458185e607ec49344938f6a042c8cf82cd040e0a5c11f87970e4e16042498730a5d31b144e052c983f60244964526389ee1b628b9c5031dbd44b60ec87829ceb1c840858e750c6e0d826e5cc5906b22fac9748c9a9947) (ReplayFast.packedGroup 6 0x274444f85b50442005432e86b127ba1b44436886f0e6e20a44e58cc70579272e110801527ba484c9de92e30faa272c97385fb0b0a3f8c60286390de6176a32ec5b50442227c00a86b127ba19744e8c2bd0da221b439b94a30fa91976110889f0b6a005435893dd0cba124c15e86d110da1cdc3eacba706260c647b4932716c62c445aa465da7ba1ac42da889f044200540bb87d50c0a22d415e86d110da21bc39b882913a219745d38cc786260c647b48cd908462d525d3c50f24264ef4588932e93a3005460289cb06260c647b48b632ba639ea4e5c50f2426574c9de465d84921974054494182f24b7a2dac5b509b208844fe89d1044216d444f86b127ba25044e584d913fa11cc1d2935497134d5c60249cb8d62143c3688865224a4b8c89c8c04928308842da84d9113e27f423189cb128215424e5c5b50442331c26c8edf0a764f7491c90508b6b3e9411093dd0d621b3c4338cc70b6a2e9c0ff89cb17121c8440b87fb225e0354aa1831306322d6c9518b56a25f07fc2978e8103624ce40b394db26b60c64a5c8613225e2dac4f880df254552e65b794e317012e264e582210d62331c5d383191f4a2e225d1c3192971272e7d28cc70a1e2e9c9ee82210d621b3c0ff85b50e42219c40b87fb0a5e53045d180d52a8653cc4e592a3180d550eac293f3066205e4179826b242257b42d9868f1d8d2e8e29781ff0a1e53049ad94f3277a272e5d189caa9e70c545fb54db8a5e1602a60cb2b16522e8c597535b83fe14bc0d88175229714fc0544ba78a7616d67d28221198e07fc9ee86b10d9e219c40b87fb0a5e16d49ad94c1063207fc2978b8927962eb45be8ba3171d2e265d38b89229645cc4ff54c18a1e4e2434a93cb174630629add4db0632311460a8c271746143a2dac221198e16d49ee86b10d9e219489294c126b653cc1898319180a5476ab98b62a9e7143c9e58c04998f18c411086a5198d538e5d194df86262d6aa6dcbcd16f22e2c5d18ba8a98300540ff852f02fa4b6494b54b986262d8aa51c39109253f467e88c26a77b2ca418a8bf0a713309c9e58c2a974757545d192a28d2b31149e58c488b6b07fc3528cc30d2a16d4377d2410ddd484e9de8b3095772cbc18e8ac295430c6c9c44a9f8a7e524c29d930286cb309c9518c448443351c550822106ca2a7ca71934c953f0d94550831b06322a7c551921315550d961108aa12aea0d922c5d45f15890d96550889f27ba2aec9ec86cf10da0d9439b898d0b162af255dc89f15424f7438d8abb0662528cad69487a4ba1b3a550caa11a8d4d2e39082f30402140c5754aa184422a8426c934b27cf4e74275934da7ce52e29a5c72105e60804575c07703a92a8644f93dd290e2a84a7c831b0632516c55b4aa1a90e088444f93dd0d4a53e418d831906262a7c55082a1269614ec5578aeb2699521e44f93dd0a1e521c9ec86cf06ca516c56854878a76521aa52cefb1579528e28786390c761c54362932ea90f2aec19895850a8206140128019004e0a0449442218442136491c544b9d7e03e29ced39f06364e729cfc9eb063a2752110cd471f4a088444f944327ba1b54436873706ca26342c5d4872ba6537a1b2c865224a53cc18d944a8443351ca21889f0442126c2928605072216cc1b28f2f0d3a162c9cf82812c1d08869ee82210da951b64c6945f863a0c6c598422190de20a47d2889f0c0a0e442db85b30df61a6c34e84c70442108c56f544baae6143a7d2c605072213dc7d254439df65076a8e8abc9df70c7477d541786362cf2a06c6310b0e4ddc9f9540783a602a29f6c3e90c723c529f1c4eb15294146366916914b24f2c4194b098e42414233acb9f063a2c222f1c4eb0bc507be0f784eb0cea178a9eec5e7277e07428dac4e32369028e37280a2927f1abc49f51db960e476a9e0c3fd01514ec601f93068cbb1974804537f955631b45534eeb888e0fec0544cf58cb602a263bc6bd18ed33be18a8bc499af13b47754cd196de2db4ad989f08bb71b1438a85db03b24fb210fc6e3043d2bf62758a3095db33bc6688cf50c2a335a575cafd15d612445764b0f961e50329bacb8d173a136c5db53638cae16349b149dd89ee27729b1c3b108d24f74a2553538f0615c29a4cf4d0d361c249a153378d36189a57ec48f091a2bf263bcc772b652c3e27684e1145d2c1e58384ed09c227d2583c9f909ca2e4a57ccb0f15f2136c583531d8bce38f40e852e9954e445c5544d639ac6139453c52d389fa46c269bc535137a0ffc7488d37034e46cc95b52c9873616d295ac01b0119327664e8c6aa4730e443028fa4a45b091c6974d459ae235148f08da286cf0d9c015462da4f218b2118c98706b608c2913c4df1a89482e1b492b2a40f3cbc1e79150a39f0e4c797470d8e1a27243134ee78ae63b9a78dcf1b06190cfe283833e86cf26f41b34f9980ce3e6401551c387a613028e0d63b2382510a2e4c5750b9146fe23895f4999b33342224cb3996617b46584cd9a47213742738cd8a3731ac42f1425384ce094c8d64ca39fde357a110cca304425494a8793e4a33714f40544c5995c217bc62c516998b22f7a8b2d135036144b62988c80a257006c54b4d799af24ee287ec17d0a52128420485209aa7354ca0b941ca1f71b9c98e50f78b263e669bf8f989c3f00cc70f4d57a7c60f826a9cd57280e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c0c433882f0b4a0dcc43788290d5644dc2bd85790cf62ae446688c91f562b1456084e1174a3bfc49f8ca3064e0c9423b810d23ed3eae1b78abf06d2482cb0e849f00a2512a78ec74100e112ce1b784b29df72aac9bf8475156519d62c68960800f0344b18828d04763c74362800705e619d2003c28d04763c74362871b000e034477d8fd906621c5432b93e70c6e3eacac24efb851a08ec78e80d10d8a1c6c5ec83310e2a351c32b85ef0c6e561477d8fab8d4e4cfc1b84f1d851a001c0688f1d05e62f647d5897f27e6136434981f700ee2104054921b02c2150c9f24fab85e62f644bf93f30d52076c65986cf10de20a42ac946c9e3b001c7d58f1c9fb32b7c27689d29f574e74276946c9e3b034465980070daa21b439b8d4728da3704a214b07960e0c64ad34cb38bd617bcafb891695470d64659428d851a2a8c0038f1d28da0c6c18c84e1154d3c760038aa328da2ba62708f68954755dc0038aa31e3a0c6c4c68b2325222ba278ecaa329e22b42551c0071e3a0c6c18c898d25c221bc4148d4708462a8a78ed4a5000e3b5e970886f1052351c211946c9d7f0c645b84d0b849607ba581c6431e392ade62a8c2b0c2a30623eacc7d1a1613b42f141ef80ee50ba003c0070e4207bc10090db17b107be146800705d22c0c0f7800706b21f5455b8ebf1dad2ade18c8ab69daf0c646a3831b2aa6190c55747d585d213dc04983590faa3afc76b47d5967a287c61d87d509ca3f6276bcd472aa6190ca574ebfa1d62f620f7c00705d207bc581c6c70ceb25fc5ec41ef800e0d6406881ef269a0c6c18c93e727423b5a0f7c1ef27ce3c0c433934d299e52920f7cc2b18322b440f78a1e800f0344b189577000d0a360689630800f19d475f828d000e19d418c831b273a2a8455384e516050a369ce80070cea3da4272809305193da6596831d15810a362ff84f71fba24f4859828d20aa2c940858b2c9607042c2ff84f7127a415255bc31b156d19d606893e3000e0804179872117b23bec1a7832f09b217fc03b8faa8697287c615834b1831187619892fc87970c64443400798f63da400384d90796001c65e86d110ca44946a3939d09ca2c0c33a4007a4263da427b8007079708049f840079ed2484c27b80931fb2442c29580d10e420f2c7d0861d0aa211c4236825b000d187639086cd0c390f2e27b85530ad20f641e590891f0e4acc8308e01127a1d148368f7125e1484e7b493e30402484ca0bc4d927e301dc6bc518b986e2fac8c58a1aa427034477d4f6998f60bcc0688721197a0d24909852b09ee3da42b84b7f96fe0c647674b03a8420e74581461d8dce4cfc31b86a722a21b2c01c80c30c3a349a9f1c0d124274f9c77dcd47269a58c40ac8ed71df64e8418c8abc9ed311cc1d28d46998f3da49094c878a4a321a006c2c5001930d63718cc68b23164461a512d8d4e44b21b1c69b06c5008e24e8022892b0bcc24a411b8562046a890c69f2241034e4b480d291e303bc4784aff8bd62bfa12ac3d304a9439639090e48043012c01049a1855e2682006c29700194f7655d831906362aa29ccd399063254b29ccd417156d4e2600a8b3f2c7a0af29a7c5071e093366ad686d110de20a469e934f062a33645fc842317e14d9e0dc85489a7b34f460a534f96622ca430a8b2aa65f13749a752fd8cae50ea948c5830da948e629c919aa3730da406a961c8c3720bc30d50db85d633c26b1cd6309c213b453450b5a396153a2f1cc1f0bc6284a69ecc510c2a309a5d3c319174d34062768c2498eb286c2118a12984b11d44e74bb98a66126c0bb817d1be12e9e5dc8b7d0c2a2e3a30dc36f0c35221e5028b5316fa2e3c27591b88fab2b440418c188b6753b497e44a5a4823a021cec31d06362cd2110c6a50dce126c8b186990739059631c888681a3088444f936702ca16142498c131fc61b242528015050630d41c286a5118a034445a44a59fc61bec3768493070a0e443648c130bf2161435281ff184a12944b04165a6ce05941c8889f04424f747d292390c0a13642db85b30de62e9c3ea4a7789ee4d4a143c69b18ea4c8a0b2c60502ca4d9c44f822127ba1b34680832d066a0ccc141865f209e1f5453b8d3d13664e2486d82872169413e05491390a72413a680c221113e4e6444f936704420ba4789816527ba1f546808a771a7a4e246304165a6ce227c11093dd1f2e0bac03181fb00ee4b9c26c932f02ca4a443798910a7331b1c38d8ec6a713354c321863b27c54d9e9b3889f04420ba478d8bd8a6cf0884175889f0c0a01dc13794a917b14cbe1a283410c0a01dc30882d504dd0b869b3915122c60d6c17053278a6653d2827d04f235346a497a52e7802a0af4602945b17472e8c28747d5802a1f5289cc1ff0a5e4b6a3eacc0527e21f52897d3890a1d3c6e156832d24124e6478d4c35855e30d2828c86d0e6e1f5600a87d505793486690929505b92e9e34783351d8d2c46196920904fa255a4cac3350d8e265244ad3390b0116d69f9897f034a2252110c5b520a208845d38fa51621414658883912b21331e38d83609623227c2da822116222e9e00a8b3e962316d4110889f16222cfc0ff87212a864d6a588c89f0b6a4f745f48b110632143c9e58bee96232d349e58b5293a30e541c288e493970c645a7465d81d606c22dac5b50d6208849ee889f002a) (ReplayFast.packedGroup 6 0x2d22309c0e9014a121493185db8daa219ca67831910de20a443280e917162d0c2ed84231705176ea67831906262d5c198853b05164bf45c08b870c26529a242c0e9014a121461a86d510ca20142cc93330c6e176c5ed8a0b24c630349de8331027e302cad98c088bb703a40528485186a166431b93330daa21bc4148865100a21b439b85db0d2e1bbc198813f18ea37045f18c3d185e042c248893e8ddf029436a8865100a21bc414848501d24ccc61a85990c6e176c34b86ef08462cc2377c0a50daa176c0748865100a21bc4148485186a4ccc2cc86370d2e0c542118bf88d2f03a459c8c5114362fac18a8c01066204fc33ecc452b6630da2edc485014a498c07444858daa21b439b80e9031a12144b78d3d0d6231a46e08c070c8a3022242c0a501d212146038b29062a2fc4604935b01aa495a242c0e903fe029436a8867299e2cac6138bdd062a2fcc9f982f304d6306c9dd913926b62834085847302f244d40d392111b850aee1898a2a82b303a458d95a6814b02940ac92bb29661ac4368886d0e6e121418c8bd51b822df20acd43701d2056429982bb01e6225499342bb814a0aec95d86b10da221b44378737105252cc242831917aa2df4502847509da155a242cc191b8231c215dc1590d9a029407482bb002a04fc24285db23b60c64ad145db81d2005409f8f0310de20a443288050bb60c642f1842319a22d022f1ca01169e2ea43408b9a8bb703a400a813f1e0621bc4148865100a176c6058bdb14161a0460445db98ea108c5f48c450d0230da252c5db11c9121636684852b4e0c648ed44859e062194402848506322e844fc8b490d022e4a242cf0310ca20145f18a13187a1a04617413f8a6605f409f80f7254e3cba15dc2bb074b331c27695a706970c6418989ee8577331c15d831906262d546128b648577331c9de8b3f057646dc59342bb984a078a0acc0a501d20d2c0ac82f303f60d3c37a807701d207ec052858101e20244aff81b282b312143558f0310de20a41d2815923d603a415d8546874b1aac36689b306321f5215dc17d0a520aea0acc3a506323afc5c1815917690e962f18c0c8697029466c8ba70d56336418c831321c22d741a583a4890b221c18c8ab686971664576847506232d5418c8bf085770c3415a956e814b03a40ff87210b32029431b831106c213dc34b86ef2389029607487210dca19f4188836109ee02944fe8485057644e2188c0e90cfa4d2c1a594371e2609ac134913902f205d43c180a908da0f8490884a4814b02940be90fd253203dc45f83108cfb03a489c923903a60f2e89c91a903150d2e1e5834a8cf718cc67a926a8ce732bc2708c9e8c3b123c0b2461ba2f213dc1c745db84fa24a22bdc6570b1a176a074d57701d115e62f585ef2bee23fa1cec4870a5a0e2c27b92b32c3a15c4ab8920f088d03a62bc831901d21abc3588b4481d315e40748319073a4e642bb86d1226e219c18d82b910ba15145538491155115e60748609073a4e645ec958502ce56b43688867102e15147b491a327b90aae198871b0d8a1c5431c866c81d303a4a7c839d2732094c38d912c844f2ec45a48b931c422e82074c39d04a615ec074939929f20c64319831b269a2aac27386d510ce1fec40b85450af2123ca84850d15fe0fa4a498aae81d315ec1ce80e9153a2cf45958b3109ce1b5443387fb102e15145979509032e49ca074c57b2aea0e742bd850f2732094c31986d510ce21b43fd88170e6e0c742c58d47269a233455c88c9228a1ac42a28ac3091e542428683e9292652bc2ba927710ba089c155867301d21f8498d457b873a094c5ec861b0c3a4e642bd94f68c3b0c6430dcbd904a60e7428793990af71c842968c810d1639b4420439d8af60e749e5962e873b0e74a7c457b863a15ea30ad3cb16c9169618c850f27964b8a2bdc39d0af62ac49e58ab28af71aac18c850f159a18f4630439d8af6094c3198f0310ca4494433881727ba351c2d2831b268a190c1ce858d02ca12447b445a59e0621948928867105e16649a286430b4a15cc2c6923d0b3d16967818865224a4f749a286390c66219c40b81650922189c1f492e906323da20b2d34502ca14322bdc2531e0621948928867105e16646a383730ae616342cf9421073a48f22bcd4e115750e3e319849b07163d340e9872886e7310c9a142538b320dcc129831b28390dcea528253aaee094c18d838f04a6001c1128373063a49dc59e858b17b252bc72a82f323ea4e721b9c007044a56b43688867105e16941b4836f06e50e3e1298007044a0c6c7818867105e16941b4836f071e162c5748ed6871f001c1b9d34d2c3a4d2c02896012565094e1b98579071e17bc0e8800716462c4c3628253062625fc571438f8af20dcc2bd838f06323bea1c7c007044a2a8435886d110ce4a248dc838e8af7001c11286150af61ac4368913710ce15dc30d8af48c2b001c112861d0c2a1ac436888670c364d3230acad50c2a2b6230ec57b0d6249dc33d86d110ce186c579861d15b519ee57d836f24dd15ee56a836f0b4a20d4400946f15ad15e62bc85ef159915e61b98ad115721ac400382250af249d428745798e36001c112927715921b1432b871506622f621b9d577000e08943558f03226e219c33e882f0f6616941b4836f06e60c6415f80d52916587477d4373844a)) (q (ReplayFast.packedGroup 6 0x5661a280d381d2038c052871b225a056406986c505561c52069c0e901c61a9c052871b0e0a44b40ac8283069e14d461a84a7082a07b40538ec70cc25694179825704d609a434886930d1e41645838ee50446074c36a80d30366219c077843f086e20bc5d1802b1a9a1d54972835100660de43e7874900de55f405890a283db1c6c1a78c35015209ac134846308da07b422183e084e714d4221952683bb0c4c5b0415981d202940718c350d4e1c6c382833702b20e9407480a501c61a9c38d8705066e02a40f68463186a056409181dc83db14d49c381b301de21120eec3410d4e1c6c382912d05060cdc61a8535082a110c21b81dd24e2549a0eec6d510da1cdc4338843105e06345d187551d9a077431c94312be2438418c827283bb4b94020857708a24ecc6a5846d04b609b496881dd211a410458e8f8a83bb01040f688870532218c3ad874303ba420a0acc53501e64c9c0d8844324e24e12071c0e9014a14d415e81f302b21c6c22d91890d1a038c67a867b12461c52071c0e301d2005415e81fb0cc6076c1fd445b81c603a415e81fb0cc602940ed8f9b07f70fec3588b3e87f745f466342bd82b20fec19883370e36038c07480a50a6a10542cc8341015220d431985930efe110c21b886103623834575812701d2063426c81530daa219c43682bd0e6e4eeca18845b21163e2481f8d3321dd116e417828304b60f0c2ff81ed0aee15d46778cfa83db167c2ce8041110e0b9439f87c508b62c740f6806a88b7421422d907a910f3dcc4318f8090c3069c17e477f86620cdc29a9387036603ac4224593906a0cdc05483410a6a0634366877f10c2110c443956f004a164c2838b7f221643b48369089215a09b40dd8f71008201ac7c34887831a1b340d3850716fe3ff488590ed211240f401f826d163a3e1a430c331066e14d49c381b3018621162a1818a906b0cdc054845106820cc438d86e30a6a063437e91891e123a8c33d828304b609b41318ee11da23794761807d052200cc4308e5b0efe049c03581bb24363a0a3bfccb922c91dc619b867b12450fee0ac80e301d20fec05245db816a1dfa1fdc71b069e14d40c686cd0bb6569413582f304d200541fd808b0ee2110c21f850707cd1dc637186fd1d763b246fe8033163a416473b43fb8e360d3c1798535270e06cc061921103a602a40c5846307f6111a339cf030daa1b4435886728e5318f492e42bd857a03a20acc15901c61f5497380e88d1b1a3476c46efa72248c413e802a8a9b3a342a6448581e236aa0acc0a501d20564242834503e618cc1a680a9101625ac1fe81a3256d12160ac80a50c661b940748535090a1a1c715844c8b2723ac923444d8b2a164c3b888e5089a014c9c3444d8b2a164c34e86330a6a0c2c3b88625089918ae2018844890b056407480a50a6a1214053832f02ea500418688b90d3e4e44200866507024912309cc7d09d613b460f448581d202940718159021212122a6c6332782189a242c6330a9a49a493541098a6a100c9a194830211056624280e903f6076c36680e302b21b5443788290ab2331a242c7bb01d202942ed86f10c661b940718535090a1a6c34785950b1a184c8c291590c564e4c0d8940101d63e62309c6cd01c6163465e86d110ce03a405285350e521a6c2018f4d1aa205ec309808b00cd121605280e30dde0bcc41a9417090920d69a18f9d22b244ec93c81ee8ddf1b3407486ef0a6a100c9a18a8f138e00940e9956e8fab2f3c18c8cd28ddf0564242c0e90a6a1b5443387fb102e121436a8867102e1fec07485350dde0c543ea472982b203a441a8729167a2ce45928b27135e2cd241ac8170ff6121618c84848fab2cac5a58b2e8e53205c3fd80e9062a1bbe5f98b4b17ed05660ac831513651a5ea798b2e8d2b18cc4c2862708ca3a3433246138a6a3e4c0d980c324224b5c0c545db8a6a063464095a5069e09ac13482f31d763b2478c8dfd037e00cc0358b1d026a39dc722913509ab0304ab7448586262d6c5a58b5681c731ec05280e901c6089e26c848713f9038e07480e30516089c18c831316c618545b4422781d2038c0ff80a50a6a4f64287912f0d9e219c3fd8817169648e434a40e381d207fc39080a50a6a18cc89f84850daa219c3fd881706321354113831f01c64d5c5c78b4b1759135607487bb044d12160748721014a18cc89f81ff0a6a4f6436788670ff6205c113831f0f764d5c0718c2b16963122113c7210a6a32040ff8f1304d6089cad28ec8844f1c8429a8c811e2609a41358dfd03fe3aec1798553031a41647438e7682b3335c57e8cd4814b056407480a5044e31ec3668319090a4ccc8ed448598f62f3a155c6392711056611380a518f6056463d8cd2844f029436a848506322194402886d0e6e03a42cc822716822de435882a109aa2dc41558c35266618dc73d8331027e3342155c31916d60c4c5aa82ab16ea15d49978b6c89ab2d0415086b116f21b5443288050f6a176c5b58c35266618dc4f88b6d233e042c18f82cd25fa2dd463092390b8a2dbc24884d48bb707fc1898b5527e62db417993c913e1089e2cc80a50daa121418c886f10522194402886d0e6e1c6c07485db186a4ccc31b86130d2e1bbc198813f0e52108c73382268e5328045da8ba92b662e6a377c6d5063221bc41490c90846331a34bcb4f1b82) (q (ReplayFast.packedGroup 6 0x14ac27d90330ef20e242604aaf99e20f2a555c4870a5a13dc1ce8fa10906154253bc52b14ed2a76a1e8a9c82e3181435281709553514c41a4a9d890e4ff431a838d1b4e454a547c6e50c62330a515c6350b0e5644201862c93f300549cc49cb8d9e21b439b91c0858f181435286c70dc6455c44f85870c620e541c68233122226844e081170d4208c4abc827e82e31b24163824b0b0a55740b8900e933b26744d7c6a50dca455c44f85870c620e541c28233122226bc69786c9049634324d7cb110a8d267678d861492df143c1b48e3c873743dc01592cb073656424a2c587268524fe2ab8929a3a2508247fc2371c865452475cd81003e06c2464c6431b6d230e16e92fb069d225694391a2910f44c49384875a75e5252430d31509a521168f091a523690abe34f82af056243a426183a501f120d69d78615065a3c4c82b47a9a0522f4a3d0c2ad065a3e8a3c9c4c307a2131a3bfcdc50a911dc629980f7254e4c8a39ec3fd2aa11016394840509491ca607b83932645101620283832bb91a5639086948e0b40946f842738716126c139824705ba0ccc4618df1034e3baa241c63307fa120c22546ef8c661c8433a918901520ff415e46958cea19f629c80a88ceb0ccc83a467381ee473a264c69b0d3e403a223d02503ae164a139cf2f0936149477280ef00560ffc69b85211aa209cc8d9844686cf3cbc07b80ef00ce0d9a1ccc02311960e6407b84c88cc717fc12586c9003201d41c98ea104de1a7ca8a4661856203042bd465d98de17a4632461da02a300c18d8ae48c2b185459d83151805185618c95ce8bcb01dc364824b1a1617fc2f2927d015212a41d883f320de390c6ab448583f612122f2c24b24fa33e48c745e3a2321fa22d2cc5327ae30a22d1cf671f8241cc84785c3212d164e29285928b3f1bd41a744a98b1a12a22cec08d1ce9164e24d8df08af7092ca4f45799426108c505454da2a23cbc903839307060f44ad4802a896b014411b44a98d92092c2ff8e8d0bb91276a1c86111d4a058222dd4150a1d1136a81855a888b1b9433a44379a6a1ea494743fb804a0abc1238ea0874b485c4a2438f8e7658046764387803205ec07595d686eb18cca94837509490e063198401070255420acc53502b10dd6319838708025542191d29f25590c166b2955085fb14d404593f6857b18cc2544299a37e189a0f6c4010055042609f862b0d36042209fc6330a6a1b9409f948f0c55056624280e30ddd04fe0be934881a717941e185dc80af03a409f80d300ae136414c405781a6056409f805701d207b427b829993fa118ca03913883db17bc0f68c15184e31c46e38c3682b331ec09fc0570bde05645fd815900ae034c0e885ef0bce03a42bc829917561b4c432880505fa0af450d8c5116722fac6388c37062a2e94ad98c01063e04fc62242bd8bde03a415e8bb926a90bf602b85ef01d2179c0e880d30af20a640c681ed184e31443228c3685331c6c2a2857a82b3015c06985ef01d24ccc88f80d300ae17bc074933303f607442bc815917561b4c43387fb03da30546138c5116720dbc0f18fd10f26502a0f6c5ef17561b4c43387fb0f6620bc18c88f3169e2e2c1b785a303d90566179938f02b2248a069c05703a21b9431982990e421e8406985ef0b32267462c82fd184e30dc369848d10ca20148c542fd853203a402b859901a6074437286330e421e8462c85ef18f614d434691890bce32cc9f78c931abe0c7c31c8f1304ae1772155c59b28a10a6606980570bde2fec02b80d303a217bc14c8bab0da6219440282ab0c360af450d8c510cfa2faa15ecbab0da6219440293ef0632178a155c5ef17561b4c432912510ce205c0e885991966163431980e90556309c59c8c71062a3004084861d18890aae2f78bab0da6219c3fd87b3139617bc18c81ed1716037c500429980ae03a429a81d10c661c6c3469189186a17ac2f785990ee21c5432b88ff19762c1439e8da52622209a069cd4301d2015c2f795d1223e03a402b80d30bde2eac36988670ff61ecc2cc95d10a6a0bf406a829903da309ca9c8c36853352fca9c8c9a83db17bca2883190b3612d45c540d383f6074417980d282b31634388871308da333a071c1790cb9034e319871b069e46243b840a58cf602a202bc0e902b2038c05280570d4e1ba429a81ff1f36399202bc0e3014a0e2c05280e902b207fc069867310ca449443381fb03e6038c29a8299098e339c34d849f00ae07b431986952782111214cc0a501d205640f980e30a6a06a414c86331e0e258c227429982b203a40ff80d30ce62194892886703f607b64178b070532301495585a50c2a07b4191943482b3038c05281590e4244b41ce41eda1c2169443a415981d2029407182ab01a605640f68cab1f361134252849d070e100471f42ab81ee36aa0f6c0a503da038c069838f0a8d0a66287831916c62e645a6928129cd07b60698673174630142d2872921c1056607480a503da0564655832f044716342a641ed81c603a406980a50a6a1b34365815919563e6c0f68dab03623a6c0bc8f7a83db1a9c07780f700ce3dd413e83050ef2028a0acc7bb01a731ec07180a501d2034c0ac81ed0d2207cc1c580a908c6259422381a9270907b6353871b225a1c140fd8b070daa219c42187150c7211c48ad8ce7093606845d183751d21) (ReplayFast.packedGroup 6 0x2ae411d8507031508663028d2d033609440c1419ba66a0ba44ca899c83170ba44cc824b266a151c5a381730b0e18c4916418381a20e5c996411d8496040c99a82e90c0a04740bf8359067e1c840c181ff1e2631e433a8cf1209d060e17493350c0a0d6419f8a9d04a203420bfc2e915524cd417484e90a0e08ec0bbc9af168d047608183911e5e34b4088c2e9132a151a081c2e928a6000c390899502060474796811101fa05fc34a852f03fe19d41e5831f11d64bd405487830dde557c0258283004a02dc1588661111611b4234823705c61a34221817704da060c6df8359215e4314877886321f1060e863910f2162440c87890d51b960d540208f4e82ef0f842f38b8915ae060a088c2e9023a3cb40818003132a1c842a99453058209cc10c83330f0602a4130826d068a066c34a852f13320f2c47581b1209a0f14377888b08d2062c8e6906f016e09fc6df835902ee441c845903f016a04a4088427fa18e400488790b1220643c486a8dcb007a0d547a7419b8432000c1748995020604741398333015209b4130831f1e5a514c91f827f06b22dfc0038177221614b4241955503360f1421b91ec84ff09b4054806913ce4e347ff827f0762222ca98427f9fda09fc7fe862111160a462368dca84ff0f441e28ff51fee166c2df8db082ef584c0bb421985d204747968219000509ce174811d1e5a000c4ca945304e60c7c1998345015209fc34a852f11d611c4236901320de060c1ac9357177a281213fc003020604741398333015211441a28783063e0ba479689950aa6514c13f8359052227a44f2955503364f2c18c84a90a1d0a4679d8ffb1ffe098c7f58007082a584213fc45113ce38dc7f68f3b1ff63f9c264827f1f2a3fa213fce37204a0b6408f884b1fca46147f5807b03763fcc01982910eb509ce1748f2d04333c4c5ec411d8206000c390855305d2091c125811d01fa51540c686950a5e07fc7898675096a457c12c8cf111d60b4c16b92f5209e557c37785970d423b0c6f28ea31d0e396a08ec259023905de7fe843106263b3a08ec11d06661e0c19682e9132a2c5c125855328a60b040bb835904b60d147ff8f89207e441c809908b017202cc088419b93c227a44f289e3225105de58b831f068a404c0c1411d85d204740bb835904b62dfc885417785d23c4c125945313ce3ff4310825b04a22f7c7ff8feb0bd21ca49138d70823b0ba4789824b132a136408e83590f3e1b3c436873704b63ffc4f089e513c650c208ec2e91e26514c4f38f3b04b609447ff8feb0e5204740fc81d71f29047601985530f0602a47fd84510166561c3a18749082a1fdc049847f023a19a420c900108d63fe2081c2e900061c8435384f70a5626640818177099243a407c80c103360b720bbc25902ee000a0cdc333068a29da0c1c729105905de125824705d213dc4cc81031a7e514c25a825b197e0e2c0038834820714aca91961d0d22127c1c983fb129d01d62a3806b8a5237c2001c2e928a601ac28384e9000609641368f2d22160d6430a406b85d22654353800328a60ba403a806b04b209841368f2d146e0b741998e2b0152040c2a382730c6e101c238846d0c2a0d6486290af2202443c6b090f881470f6c8e1407585d214cc12c8f2d17b101ae353807500d6091c264879280d71de400b83d10985000e174899528a60ba400186c9049643ac2ff83fb04de09fc25a823700d6006433195171d421bec2988d9b1c160ec42b38e148007514c17482c1014605dc27485071f0e01ac07e818d02fe0ccc1a2801f2112000c81e417f81fa0b74461902525f6030437a956e80d713a42838f871e5a3ff4018817f068a42248d58ac3033601aa0bfd0c305820b74871902520da0fb443d90d1211209fc0e48ce482ef0ba40518f2d0d4e13240bb817f06660d1c054801f0ce22f642998361030649e42a382730c6e101c238862e8307028c17486a709923cb40bb817f28a60c7c13785e7171218520bfc2e9146e0b720bbc2e902ee14cc4388ad5068a07cc5624177a8a60ba40bb833302fe151c2c985250306009447f417f84de2b542988ada82ef0ba416e84470a8d028ea2982e904b6094416d80d5014613a4283910b215a0d6455b87a904561972051c2db04b6091c17480a3290a0cb438790250d1e05dc0ba83a482ef0ba478d832d290a4b5467886f302ee029c0bf82192be905de05493e5080e0a62051c6a705b6096c1238bd901ee03bc2998779005605dc19982d305ae38ac1af80a31f1d05de07b80ef00560ba41d286750de6151c69b8176874b03dc1d284bd01de00ac17480a9003e0eb496188f112c60f8216dc25104b6514c17482c10a9a13a42838f05221642b47fe835913ce063439491ab1fc20d140f9902505b6047c871906d019a1e14a42918521a11ca67448a028a9b091c174854d290a0cb438790250d222b8c0bc93230e522b1a571d48525aa404c9ce454d84a20ba45ec887103e615342a348718a6606c40db888710e2131a2a6c59302f6153256bcdbf2c05132634884c882070ccc0818ad695b7001c30e4ad78b26151a56ad01d09852b1616e826f1096047a561c1bd037640f4812906c93c727944f4864313c51b6e3d08bd88bef17dc36d4ab989b226642744ab79b6236f46a28db923e61fe2001ce7f00062c72559c203069d24a649491b49563)))) (q (q (ReplayFast.packedGroup 6 0x1d243fb873f0f8a1f44841908d082a0d5c87a83f70c1218ec306847d20fa1db41fd4177824e4ab43a2878f05e606340f289b70376401c09392ad0e8a1e3c0c689b701d61d043a6873f0fa207ec179806902b6086c00681a70152222c236903902ee3ecc7d783572aca488c7d4825b1f6105de0178087083240ea075c127255a1d143c787410e9a1cfc3e882f300d207ec0ad821b001a0634054846d08e203ac80181a702ee26dc0df8fad20864934822417783de05dc0e29019058f406c9268fa682ef01a4848908f0b460d5c911825b212903ae179821b03f602a4238846d08a2049c95687450f1e1d043a6873f0f8a1f44034815b00b200340c681e501d6069c0f781772122423c8498fc11d2e0d5c87a84190c9e0fda0f7d0a11f9a00bc92590a482ef016414d93471d2e3f1a075c127255a1d143c7818d03ca0bcc10d81fb069e02a4238846d08a21d243fb925900d2056c0788059001a3e44075809102ee105412d82c703de402c80d95cb203d0b1e8499097212a0926334847c843701a400681fb05e6049c0c680a7037207640e981d7271e0d3c0b1911b0de63e440489551076e056495687450f1e079483f92ad0e8a1e3c0f2873f0fa2496402c81ef2032402c80d90172b9643d4adb901e83df4ab43a2878f03ca1cfc329920d24b2420c842905d088e2b9c190923481d703ac0acc0b10166421a075d2ad0e8a49643c781e520fe0a5c9b99019088e405a006c1fb05e6049c0c68469015206e40ec81d303ae3c4c9c7834f0dea3e440d8940101221c944c280eb001a01a40b1815904c6096c0f783c30a8e45641ff802b040a086c0bb824926e642a4565907e849302c424180b30ede41920bbc177016202cc83b417780b24ab43a292590f1e0794839907720b605dc83c421b847e4ab43a2878f04360794808423f816202cc80d421ba082408481b8863206905660fd82f308d202a400681d303b20d3c37a81b101d63c4c7c889850e4a500404886f3271e049c2e1823f043644ec1fd86250c46056210dc12705e607ec23480a903b23c4c9c7834f0de6074c37a94011f2202443928985001a06c407585c3047e0c3c10d942d0cca09247cc421b88d202a40e981d9061e049c17981fb1e264e3c9fa834f0de61bac37886f528023e440488725130a003403481b101d6170c11f8363058e0c1412386cb04350c16015835d07c10b1e1258249056e0c1a11fc06903ae074c0ec81b9031a09bc11b83a5040a151c18284030b724da416380b3255a1cfc3a291fd0f1e08fc8ec9070858f40ec163823f20ee41a428c89b6847f35dc11f42c78f3647f43c7873f136e01c401a9098801b01dc0c682f303f60fa423480a9037207640e981d71e264e3c1a786f528023e440488725130a06c406a82c7024e15ec2ed8f450bf63d447ad8f5523b200343c645fb8a3247647b394bd1ec1176e7bb8f8d1e9252f47ae457b83f60bcc23480a903ae06341f481b903b2074c789938f069e1bd4a008f9101221c944c281b101aa03ac16386f3024e3e140c685db04c6170c2bd8f448bb73dbc7b58f411ea6176c7af45c3929653922bdc18d074a0c142dc857b23b23d9c7b08f510e663d8a2bdc78d0a32497c7aa922b1ead0b1e20a812704a2096412d816309b20b1a28cc78b23f602fc758816e858f3d947c28f6d1eb23dfc7a28f89016a010405f859b03ca1e343c587cb23f60dfc777816e856318c42c382e902e61b9444f8911023a0b1c11982b1022e15ec697444b88960ccc054851902e6170c2388d668b87112c19981730c6619f41e5c3cb17b11466225833308d202a2225c2e92ca60a36372811c82e71b9419682e902e6594c08e4173851a04460b98110851b1e842c985f705d20ab411d90eb290a0d648e59159101602a423685470a32112c049828d04a2098413190c51f12443c87c85c31fb5112e319844a8bef08eca4285f70e424e4a2fbc2e9065a25941a7459781ee1de22c9c8752a3d15b678a85672865153635286e30e364de2292c71b03fe5692268c6c10bed130e176899488f316142fd847901a112d60e893ca895335cc03642158ada2be2065c2150195120e05980b12125111e02f807f08b248da21bc6f3229910a62f4837a87f7005414143ed8d4e3b9422243ad86b2015a1d2c213046d0e8e2709468827f04fc51542bd8a52100c31594830d360af20c9c48d0d66136c3f485e3125a21f443f88830ff6202441491e109a2156401f81930746587a1afc4db091a47fa115c22b17d90b8e39086a502fd0b6e27b8cec85af121c41e42d383a21b4213fc219120e4e6a139c86710ca205c89281648433114c20b885e833710a445d412d9d523f7c0cd812d026e3cfa0cdcfdf1e6e3ce20c2d50f030a54920bfc635226505de03d95ca82e31194332411d85d2040c08e8f2d0c0a05dc390817106b205fc1308183a78a03420bfc2e9218a1a94160826f1f1249e48698b0b23fa1cfc8308fdb24924de4ab0417185d205c4696817e82ef0ba40c5818305d24cd4302833f06b2141c274817102ed060e30282e91e5a166416084a70722455c141819b06b2060c86290ef21a62c2c3cb91fd0f621cfc1308f89006a41841bf8fdb082a55820c5c6c7066a348208ec103266a1a94174811d0c0a086407e818b06b20cfc39081ff0d2a4de433a8aae83170ba455482e9266a) (q (ReplayFast.packedGroup 6 0xd141a68261012242e4853896b0886320401e828321761cac85b402181120104838812702360f141e38021218648fc1dd962903fe1ef4274411b81120104838811b241e3fb208dcf73008241c40958139204e430cac480271ca2049c02090711ee604ac81381c90272430c09195890762072c08d4089808241c40e682e5204e022485d8fcf008241c41a390c31bae3dcc1e990c5077613ac2fac345217113ae85e84cb00b602bc03c81c50d86431c6e595cb246658821a3c127008241c404490bb05ca409c1e88f7302563fb41a284bd068e3c4c07e4347808241c41729027024e022485d83d11ee60d1485c81c500b63f3c101818d015e01e41db90bd08aa271c4b290c7217e0a6c921924c85cb049c020907103923b4c14ec11d024508360608176841702bc929808681133f3c1058f73083a0b943a0874d1bb60c74044420b9f9e082c1ed83c721863bb485e420b9f9e107401d80af218a0984853859b0416431c33482490fe648cc3e5882b2a8e0dfc2fa90bd09d60f14861420b80821b0c838420988ae05b636190c680830d1c7b98625204e04c486183d107ae42ec860816d1f9e1074020416d8c4a409c0948fed068e3dcc022866100831894813812702523fb41a38f73008a04c486183d121760f5c86083c5217a0d4c05a864f20ce02fc03d83db218a11540de805b04c2429c02093950f8e1f2c3e886530fba1c8c3f99547254a332c105820d041211ec35c84cd03be21740b682ff0539198620a80908c9f030c07c80ff031a069c2538fcf0c5710748184625868e3dcc09386251fda04dc86183d121760f5c1ed83c52182431485e835303ae41641ac89c7217a431c6e592230cd252d2312c127146d0d1e0ed8069068d188620c847a8c2f1074ad08dda8bf714249cd45f3878a42f22f8c16f017e409a2a7c1990a9d176e26588468b473a94284851f273642fa2bdd2af1ee5157e22990be8a9f0fcc7f6451d877642f2251c1910a124f948334485a0ce496c85f419d833a39221a3d071068e3dca124c4570491120e1e990c487ff064483343fb87763dca1fcc19903c90fce0c6819120ce030c9bd4363a72e419a1a3c1272bd204d451b8fec8643391c72286fc860f1c7c3008c78860b0d649ab417b82f6128c7a642d98212005216acbc906323192163c6a5151d0a5627188948487278402b89e6847f4c943f4421b949a2a6423a8a7e83df010c21f855e83d3147c4e44177897a48420b8ca15143e26ac50d4159942a285c2f48a1a81e3137c26d8a1280c7197462e401380364ac2002c45d0b8a56ec9858013000a54141d4400d801a07ec1798127031a018c0b5846310a63c4c9c7834f09121bcc37a8077090a02a40eb8163077a06e41ea85471aa2520c34889bd040a0fcc0b888d101e203ac7be8f451ef23e0c7ac8f8b017e183433340f183f6214c842908d03f63d94231816b024e0d3c7c880a91af6075c8408163006a0d541de83d500e2420c845873f0fa2488a075c0b125164aba04fc669244616ec2f887d900ae20442f94063813e018c0fd82f300ee3d9204fc06305e6027c03b80eb1f01027e04f806305e6049c0c6835702b205dc87a80f10fae1f643c791dd03d247640df80771ef905de1d0817704da09641308dcb215e4314444910e82ef3e2c2dd85c51f12096c7b940f183b20bcc04f815906ae018c093818d21ea1f5c3ec878f23ba05dc0f491d9037a01dc0788f4483d33e14884825904c2430498690aa82ef049c160817723b23e14884825910d643020bbc2c1013a06f412180771e8a0b547b9415982b216e487a87d30f2a222c0ac845906ae07ec9c7834f24da1bd43048e8d07ee074c20a92d91f2105668ac8de3271d03ae00681fb05e611b405481d903a6075c1a7816322361bcc37a8f91076e1ffa04fc063001a0bcc03b8f8280c700340fd82f3024e0634034821b01d6056495687450f1e05dc0f281bf00c6437c726888b08da440c879956501e20b5485f4063824e0bcc0fd800d0436056495687450f1e06340bb81e90aa6079404f81bb037e1cfc3e291fd0fa203ac03481ef06ae43d42dc80f100c6151c8ac850926820fe430483fb1a9611d498741ef8aa601a417980f10582018c088854f08da43748358ef905aa0b6428e8617217a2c2c866417785e607ec0069085043605dc4e381fb05e642320bbc2f303f6086c0ac81771c12420a0bbc127255a1cfc3e881fb05e60d5cab2922320e2096c84540f1824a383400c849481d7086c034800d03f60bcc0c6815b01e203ac04d80b1015602cc11f909f1f92069c04880a920ca10542368471213a42941ab81770fa647ec3ca923507ee0bec304860d050641f20bbd5c5244641dc12d90a281d707ec179806902b6086c0068127031a4ab439f87410fa21d340758177052a069c054888b03de11b484282c7249a421a163cfc506ae55949118fbd04b63f2a14ac17701d6049c95687410e9a1cfc00681fb031a0c1494b8dff060e0c8414a82c6864341949268fb4852b07bc3298059038248d474b82fb052a234483e924d1f7d0c1e0fd82f321090c160bb80eb024e4ab43a487f70e7e194c90681fb05e601a40b184d902b603c410d800d031a0244054888b082a11442368305213e418c80c909b08f6070405f800f02de13349ea430585e601a40fd815b01e202441a38127255a) (ReplayFast.packedGroup 6 0x3ae0f2815120e2051c81381bd02a63dcc86080b50042067402983cf041a419c0758e071f9d03ae0f281531ee605448388147204e06741e7802104de06f4924818d01d50b267b98021163d08368628f73004219540e990bf163e1fcc0548471218e092420a841901223f3a0cec1e5028e409c0a890712182054c7b98455074202d401090bb07c200d494e83531cfa179c39f874124b248340ce8fcf041a419c0d391c6841b211c26684cf037a016405a807b017e21cc39382a90afe217441b87b72b960b220f2d0c1014600842149071016a083485d84271ee60f1402283db217a0d4c07e90230c9e06340609067200a409c0f2851910aa141a226c0b50042552430b87911f9e1fdc330847a884f109c22644b9882a107425bd41b1f9d109e010820d217601a4838818d1c923f3c0d390670376109a106d071089a12dc1069026896f0f447b980b50042577c0c6878f136d113605180fc8853430421490bb07a21cbc8608f73016600840c681a903423f3c833802f1c661cfc3a086530e9a021c9268415217e05dc10680b7204e07048eb816e8853028c2268f73078a0f6c85e90c506a6115407e818d03523f3c01d841d1bb6082c2e1874f19961f2c214444d8e5e111e010818d035239247e74427804237d47b9412186ae111c87a83f70c8e182476290c68237008421d84271f9e06ac85f40ed804238d42ed85cf20e2003c75290668147028c861811b2182129c076844d2176458c25c90bd07be111409084b71f9d11162658445028a409a25cc021078e3dcc94e87490fee0b7410c90bf1fe2159c2e68415218e115c42f44b7814611348b190bb01da430c08d90c1094e008425b90bd078e3dcc94e87450f920b7427744b7889a42ec05190c302364304253802107424a941ef87d70f9213bc2aa9071029e07340d48202889b03b405190c3023643042538021071612e41c183d307723dcc85e842b1f9e43fca0d90710b8215542228a628857008471987450e921e3c3fb842b0996409c97d90710aaa10842c49067083207a485f442b804238cc3a287c90e7e48340d584ef217e155483892fb03d213ac8134121a54a00ec20e844c81db0484051811b23420484051811b1dea048407990c50146046c8608021071612e425f838306020eec7e78f73015e38cc3a487f701da3fc4acf90bf218e106412440ed81da3b4476983b10d320aae44e8d788243431405190c302364304010812108560e4415583bb096e32741d884bb0aaa41c468f86c50f3912ee53a8a7d0bde2fea25bc7c119390aae05190c30236430401090bd055611162658a37204d10ae86190c1004242ec8b183dd0ace42fc20b8a4105bb155469190708243431405190c30236008439d838b1a561a4485d83e70dbe11142cd80d90e51028e08d90c1094e008425e84b7097642ec27f84fd0242105416e8f73078a028c85e90c50856170c21c8cca8b870d4c3e987b1272a111613090a688730dfc7dc8a86885718d44dc952086ff17ac86742dd80423b4476980b3006a4a743a087490f621fdc2ad837906fe42f41a88355078642fc8628ff10492166c86390a71cd2175424c41218242046c860802109fe0aae51f8a6308ea29aa090c4bd2176136408d90c1094e008427f84fd024242f41a9842b14961abc36988670f660aac7b9803505ba4a72155c02109fa13fc52584bd217612ec25b80d5014643140e88359141638f451082ab148510ae25e90bb083a0dde93f8fce824313f427f84bd217612dc25380211da20f141e18f73218a00d494e873f0e82194c3d88377083a105c7e790bf21fe012ca0d856706ba51cc7f89071031a069c0778509088a419c09081bb0be10dde0108a4b06fe17bc5244347a53a105c1aa82dda6621d0209cd0ff1f9d046e9e68ed3023604e416e90bd087242ecaf9916307823dcc01a86910d3e1a6c8618415094e1d5c83895bd068e1d0421587b1217e0d541bc42dd8272430c20a84a700420e2c85d916306a612042a481b903b2074c0eb82dd20ce409c05f84cb02261dac3b987b10f860ddc02b84f089d7003c83341ab9cae38ca09cc415094e00841eb84bd1ee642ec01a8139077a42f42ad87cf0e9238cc9078fce827342ec1eb8f73027241c208dc415023613ac0a881ab20e113ae1c5811b22c612048b687572579046e3798415023641c40d5838b218600847688ed3217657cc8b186910d361a7c06384c90242409c1a38f73008a0f641e085c3218a1b7c85e85e109960d36533947714d90d1e24090c30a6210542538ed11da600d4ade87410f62156c1bc90bd06aa0efcac690bf0bbe51ac31194970a8d06ae25383d7097a3dcc85d8139816200d401083bd00da42f43a087b10ab5046e20a84a7071642ec08d83d707aa0ef47b990c5217a00d42ad87c70fa2551c0b6411ba2f21d5a046c893218101062b49070804300848608041112641c2044c0fd01f2031c260403da6723dca010c03d004202240209071024e07e491f8f73241e02347f680190256047c813403d80420104838812713ad0086044804120e2049c0d481ab1fda00847b9812b0272409c861803d02350b9623590be82370724ac49059019a062c3828546807b0224020907103523fb40108f730272159486140218112010c020907103523fb40d19067017606ac0c68021217a017c7688ed31cca))) (q (ReplayFast.packedGroup 6 0x42f481384550899054e04d848700020dda0a3c0011f9e06a483881a720ce06ec0c6809b028e054c0e3c3cd1ee5054e2a980210162079c3c6925902a61da48534153887655820a3c0011f9e06a483881a720ce06ec0c6809b0aa6008486080b503ce1e3492c857b2182051c85e845500023f3c0d490710136154c010818d016a0f44861819b204e051451b414787f600047e781a920e2069c83381bb0136154c010818d218202d46f54041882a10cc2af847a8003026c0c68553008242ec0008f73028e41c40a9843d2181054e0a3907100023dcc04d80ab031a154c0108e330e8a1e3c0f381bf10a642e20a3c1ff013500be0e0802f015600840d68e33082a106439f8749217e194c3fb92830a124c0cb048451218e19a423f4001808242ec0c6809b00420f4486181532182051c83881a107a6419c1dd90c5217a115497d90270996070405f80012b623a3c6e582e503e9051e0a990c10136010485d814707a2430c040852f031a154c01081db0366074c1dd90bd08aa066c8138145003d066e0de95490996044c3c4415380820f3485d4147815e046e1e690c08083026c08d80af015a0104860411b831a026c2a980a32186051c813811b07ae0f1486090bd08aa185a08dc18d0aa600847b98e49218215bc838811b2a91051e05190c30182051c94a411b8f1a03fe92c8e3281f713dc10640eba0ce026c2a980211c9238cc86087450f1e108402040a3813613644cc409b80423b4476980a301d603fc85d80fb023606340a98415085a3f3c01d81ad1ee60f5c1ec83c1041a430c86290bd204e0d4c265809b010e1d3c919921d2446003c863906727261c240cd409b81d6008408d818d02a6105407d842d1f9e03fc85d803b035a3dcc1e090bd07ae430c051820d204e132c04d80ad1c1e41c43eb81a10b9e13aa0d6ce33015639020a9c0eb1aea03ea0a8ccd30b49046e07d80eb023610b4a0d411b8146046c7b9814380ee03f208dc0eb02360f5403480fb08be028c05481cd03ae184407e411b9f9e03ac07d845f0146046c0128019004e030c833840f01fa12240108e330e821d34055806901fe42ec01d8415010e064411b9071287a054465f411b81464ed420740fb81d603b485f80ff217603ac010902701f60f541df83d9218642f47b984cb006a046c0d588ed1f9e1f5c3ed941b0b9e1d2420a800f2b7a1f7c83390710a12071c49c40fba17e03fc85d90c50286430c07d804b008a01447e78f73214e166c989414381d6118c1de90bd08b203fc85d83d71ee600d4862835502721cfc3e887c521ea16e46e58e710c12090424440fba04e03ac05184d90286132c85e84630782054c07d889302c503ee26c80fb09d21f041d941539ee6136485f80ff217603ac0518021031a1d847e781ad0352069c0b184e9109a243c36f4143a04e42fc07f90bb01d600840a183c1217a23b43e987d70e9a173c007906702a606340d081a720e23f3c01d80ad26c9054e01080eb078242f447687d70b9e003c83380ff2176054c20a841b1cf23f3a0a9c7df0a12074c9f2414389b2409c85f80ff217603ac05180211ee60f8c01a8461023604e439f920d001e419c79a89c302c504e67b9802100e1046e07f90bb006a00840c687611f9e06a40d3907120ce47a4ade40ff81d600841e483cd076a430c7b990bd01fe409c265811b217e06ac4768fcf0fae53ac2e781a709d5046e7b990bd2186409c265811b1ae903fe07580ed88c6075c05440eb8146430407590c302a642ec02981e50aaa41c407680c1028603fa076d027218203ac86181e50aaa41c40a990bb00420ffc85e84cb07ce0f4c7b980ed1c6a14242e7800f20ce147c85f87df0356105409c43e781d6430c1ff90c103ca155483881cd01460f9c1f243ffa182079407590c30aaa0aae1d3907083cb43040f292fb204e08240f281cd01d6430c15584cb1c1242f2155c1e502a642ec02980a3074e42f415581c120ce06849ef43f388323f3a1d3c1cd1c110aae07590c32182008400081130e7e0aac9178f7285570794010814f14c507960519071055608340f2902682271f4490683a70022044a155d0c120e202d40a990bb00a603ac0108f7307fe12147e782ab1c6610f40b1874903ae1fdc1f990bf08a61882242c0b50042506c223c415086642fc2298df887ff3dcc860907102a642ec0c6843d07fe3f3a21ec0b5004200bc71987410e8a1d343c78087249a108420a848487ff06347b980eb218643040d3906703763572155c0a300423cd41ff89de82a703ac86180a302a641c40e682ab07cf053c101883115710aae075836902a641c497d9027039a43040108f7307be111c94e846d04061cfc90687c50b46419c57382c10555054e1b480eb2186430405180211da23b4c2aa8153204e075c1068f7307be0f9c94e916f0e7e1d1428487c51c1a1e3c13f8429217e419c1ae8ff10a3610842e58fcf00962312106c0c1008a051407f415382a63dcc0f2c077037a03ac86190c10146008407e9023031a030c21e90670a3221dc2744153820a430407590c30aaa02d40ed80a3004201a494e81630e8a1e3caa4818d01f903ae860802103ca05440a9814720e23dcc81380eb217a0edc85d929d0e7e1f14214820d20cd10a6236865503a642fc2fd8548841b00d4106442788da315a106cb1d031a06440ced1c71f9d) (q (ReplayFast.packedGroup 6 0x194c1ad80011fda07a48ce90670a1223a49809071038617d2024d0c101020394008835b010e105425383d30202431402480850cd2431c235840d04c24efa042d0c1217a115405780011fda00dc010847f0fe61fc43b1874d01090406861855501f5021e86090bd0102430c07280af00023fb401b80870ea21fdc2c480fa81cb020486080af00023fb401b8021217e1064043874f0ec6039c008802100023fb401b90c1218642fc20c81ad1ee602bc04387510fee114c23d84db1d1e1472040c0e51ee6430405780011fda00dc0408021095203b6076885681cb0f44008d0c12176376c3a78763004239247b980011fda00dc08290c3002212ac08980e50be6376c3a787cb24661d2c20e807900be04041a992a519960dec39186b9045217a415291de822700047f680b90176409c0a690668023376c3a78763015e00dc315801101cd04166ed874f0ec602bc2568d93002218aa080c455083a082a07dc96520e103b63a091e306320392063c45f0ac61222055c0011fda1054216936d1f9d028e0dd80011fda02ec81380a31ee602c439c86790f0242ec0b785090a95028e00090271fda02ec01083cd2176364c3af920d263203aa04dc0011fda00840eb81cd03a6409c8389067031e5522022d47d000d00ee94e929f043100d62368ff124aa147c1e191ad0aa100be03f8453082e451a000c09b000203ec01790bb007642f40229027018200d486084b901464e8c05540a38a56458c97d857103ae1c648de4035807642f401790bb01460f047b980350271028e3a087b1007642f401790bb01f6000404d83c1090e0efc7b9941b218a1b8401a8fcf01460d441ae83af217e106c68d837a814700ec85e83bf0782011481380c11da23b4c051869f0d26126413740a3807642f4000809b090e506c7e787450f1e118402290270aa6008405190710842419c90d8e510d920b7a051c4610ec9011601790bb0002026c2a98021008a030c83380c71ee600d405190c102721d143c784870ad2506c83884211f9d028e0638f73008a00ec85e802f21763b4476980a308ae39a486340c7808a026c07d802f018e47140a140eb878242f2022c00101d6419c07681011ee60114a304101a0e200bc85d80fb2186000404d8553004203a43a2878f08420672076c02f2176000404d8569218212e407680ab9ee602ac0ce40ed808a053c07c40eb820a00bc07d80010136074c9cb8e0127ca42fc8e2850901fa03ac0b18045020103ae01790bb0136154c2b4814f218209fc7b940e9806a56f201dc02f01f6430c000809b0aa6008401d84a70a56130406380e9204e132c8a7880f0fa24834476800f06c642fa074c09b007614ac01780fb0982031c8b184a7217600042a9802125f650e48389067252a05147b98035016201b43a087450f621e3c2ad8421082a12da01dc001033a00ec04d80ed090e430201dc02f21760004010941b1f9e03ac85f841b0076409c9d18f730ec238cc39f87c525f64d0483881d7094500ee07590bf08b20004a0d8fcf005e42ec20d803b06a603ec861809b0aa600842658e0f0fbe1f4c3eb85090f62173c3e480fd06f6003c279906701d2030c9f28119031103ae000941b1f9e03b486080fb2186026c2a9802101d6409c265856920e2044ca4690668227297421040eb81da430401790bb0002026c9d18f730ad2075c45890710a9e03aa076c0fb218600bc85d80010136154c22a84b9015e028c23d8f730fe6083491988f9204d00be07d90c30002008401790bd02264304a758fcf028e42fc0a98f730356132c076902682a7044c08d414781f6044c86083cd1ee60004a758fcf005e42f402990c3004238cc39f8745241a1e3c3e48147094e040406080c3204e419c265800e828f03ec86180010136154c010914f204e030497d939703e9044e01790bd01f6430c000802108aa051c0c887f30fde49640a990bf03523f3c7198f73041a03f40a7902720e2132c0de8112835310cca0d4191805e42f40a381e501f6430c22a847300a6000404d85530042079c7b980b3032206a423d8fcf217e1054719839f0e8a0f943c787c90b56001c27984cb204e07a497d81f5a0ce108483841e7805e051c0a1c001028507960008e168353026c2a980b303220fcc23d415381f6430c000809b0aa60084919925911da132c22290271ee64bec7199071090a3f3a0a3c0fb0002051c013835b004642fc1808fcf083202ac0a98f72828f129c85e81531ee602cc0a380b301f6430c22a809b0aa6064423d8fcf082a10aa0a9c4a7217a03ec86184550136154c010844509de0f4c1c5880f218a1f4447683ab217e372cada853d2c1100be1fd802f076a4302017c1531f9e00bc04d80ab082a106485f84672336159a055c0211c661d243fb87450f1e02ac000809b0aa611ec22990bf272e419c210820920e1054e000802129d643041dd8f7301660c8c0c8402f8002026c2a9802f1f9e506ca7581532181064600094eb2182506c04d8553016601020a9c02107763dcc0598446805f030481380c320ce026c2a983bb07720ed47b990c5218200bc0c882aa828f0b243f940fb813613dc000850301f9028e000809b0aa6008425c929d253e217a000c09b0aa600840c680011f9e012c0d481a720e2419c0dd81472176054c86080b503ce1e3492c929d1ee6028c86183c501f6) (ReplayFast.packedGroup 6 0x116422990bd218200d41da90ba806b00d401690bf0012430c0008fed006e3dcc01895bd0e821ec422884ad06aa0de41f58935280e419a01bc02d217e002422c90bd08a602aa004c009218e013c85c8035218600047f6803d1ee600c405895bd0e8a1e3c4e380370136074c7e7855520ce43040c786791af642ea01ec009218e00d4861802d217e00047f689c704c2074c85390670176063c01e826d079a431485d859b06aa53341be87cf0ecd00f60008fed0012431c02790b9007a271c0e99067031e02ec0eb9027037e00d48618021218215548f2819b0a3a42ea01ec471006a430c0ed80011fda00847688ed3016a02b48608fcf0086202c136843f03ae4314130815f079a07bc85385b7217612242cd8ced095a295201bc1bf00023fb401083f88013013c85c81bf006a430c01690bf00fe00047f6829b001242ec0208fcf006e02b401e81c700b2016a020c04f21720a6c0df8035218600b485f807f00023fb40208f7300b200c4058805ba40a56f2020c0092176013c85c829b006a430c1dd90bd00be046c0df802d217e01fc01080b50aaa1d746cb87f7031a01041804009809e42e414d81bf006a430c01690bf00fe00047f684ad010a3dcc043805b0012017c81390bd012e105c055c3c12181025e01690bf06aa00047f6803f00420de43e387cd0f8a09e41fa80e70a1206340c7943920cd021e01690bf00fe00d4861804f217206fc14d80851ee6021c05a80ad21823f3c13690c5012e1f1c3e8954701d5025e01690bf06aa00047f684ad007e0df41bc859b082a55848534087805a42fc03f81bf053602147b9835500023fb4256803f246e1f2c1bc841508364ce47e7408580b202c490280e8810302ec833404f83b2202c01a90c3005a42fc0008fed0042430401e80b50aaa3f3c0408f73006200ecade90bb0e92013c3fb80410121020601a90c3218200b485f80011fda109c85e80812176105c0428086810300d486190c11116431c21390bd005a42fc1ab80810905021e20b88a4810319a491192330fe64e2a01ec0011fda06640084035810200f40008fed010242ec01f802d217e00d485e835708b200842a985630a02140c86080b5082e00ec23d8f730fe60f6c91987cb218a332c1bf837a810300b485f8035217a0d5c22c80011fda00841e483d1079e43047b990c5016a00c4036873f0fa20ea46e589c703a6075c8339027031e2c7201ec0011fda42ec01e846307ae3dcc05481d303ae419c813818f1a6500f685d802d217e00d485e835708b2008486080b5082e00f41ed8f73253a39f439f874924b216e43e887c50fee4e6c1fb95c70a1218ec863847126ce048201ed0bb005a42fc8608417016a42f486283e1007a419c0e980492b8e1fcc3f892330f2a332c9cd8dcb0a125282024c669138e431a01ec02d217e430420b80b500023fb401f835708b2017c03f80210176063c01e824904c2431c853888b1262166c85c87c7260e1df43918609216e0814140403d831e06ec3fa878f23b100d601690bf00fe00047f68021076e42ec01f8355077a430405a8453082e0f141e18f73218a00ec94e933b0aa61cfc2cd86530f8a429c1fb84290c12419c8b880bb03761e6495088e304ea42da016c0351f9e259483880011fda06640088081217600fc0168021018e10541eb81ad1ee500d604390bd12ca41c401e842d218202d401680011fda00d41e283c31fe2419c7b989350a1234740248553235a151a01ac1d30069021e4b29071007a10b486080b500023fb404090bb007e008402f8455010e419c03d80bb0376063c04b87dd06561d7c9018746812f025c23480a903b242e414d8293218e188c95a8280812f00044b28087007a10d40d8403d88d22594838802d00023fb401e90bd0ace4be428483c520ce24d47b9403d807a025c8608455010242ec1a9805f12ca41c405a80011fda00fc1f48021253a39f439f87d10ca64a9435c80ab0aa61954833807b017606ec0c7885b02de1e64391911709220a8c2bf91948157008404b90c1010242ec94e87450f1e259483880b5013602a204bc0c70059020601680011fda1c947e78081002206640ca90710bb2419a049c0c92b1102061e4802d80023fb486180811f9e024c21990bb095a3f0c016899e812711a40008fed010e419c05d80811f9e430c01080ab2176024c0489339031a00747b98d930cf2102c3af80970a123782055c081014749047e7402d810e02047e790c300023fb4055851b0a2e00b405184ad2176013c48d402d8156145c28d808700023fb4016803f123642ea051c2fb00023fb404390670042028a055c2fb08d2021c83380811f9e430c0008fed00424c1485d803f095a028e07d80bb031e4dac3cc408788d2501a042c7cb0fe61622040c0011fda259483881990022020483381d312c502064b2907100023fb40cc80112186028c0eb8962809311b41ae84130c12159c20a80011fda02a404d81d3039a07643c587890f22419c83890b923f61d343fb818f0f3202ac13d82fb218242dc9a8847b08ae431a008c04900023fb400880bb20ce02e48138077204901267b980011fda004405c90270176419c0e790c1015e00dc01080a900da1d043a6924d08d242fa008c0011fda00dc01080111ee603b4719401180220eec00880e500023fb401b8021010e105402480e70ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x332431c845b0e3a084c558811c810f1b9c11084fb0239021602c853b188901d602c8c4500ea14ec638407580b23114021806d01a2126c29586a700ea503c2d692b280eb0164622806d186e2fac600821d11be286a036cc5b00ae016462280430d4e2c2403681730c6d01b602c8c450dce0a1440a810280b30164638806d18b646bc02b92e3055a361461b406d80b231c48d78867102e351c0218c15058e143c95c8c3680b3010c02c8c37092214ac353806d18b601d440c88690daa02061c8931c80eb1424b1b83f10a1901b6003822504a60d6436a875510ce143c417941923ce318a02cc05918b6018e11d805680b330dc0218c15058e143c0e886d510ce205c95c404380b2010c62d805702e64b8a02fc49b02f60dcc772806680b301646a340439a8e017c6288043072e4c7436a8865224a018c0368c7100ea3cac6224075872e4c7436a8865224a219c40b82871e4618d40b289cf268a122c23993570c724e1418f862901de0dd4109839a80db018c1cb805f18a204fc622805b186d018e987805f9a8e01641638d4680b71abc1cb931d18da0e8c23983e9230d0166409930e809f1fec40b929b16962bda024c631153e38f2022c6d5223a0d645f5404389c230da020c04b0186069c07c403d93d600ee18a8a08806f4bac2f6886710da1fec421873722ee269c4b7401d8052007411b4035922e018a018c5a11f1500b628384e91e61008638d93c6802333fc830400f8d5a0744368905117b1002600889731a71000601690bf001e00d485d83b52182000420a84190145000601080111ee600047f68031001e00d485d83b5218202cc03687490fee00b485f845307724314004907108fa0734024403580023fb40088f730062008478e80011fda00d486184ad004200447b9802d217e0d540078031068e43041df90c50f46429c00490710f62478c1bc841508363f3ca3e818d034602046c9403580223dcc007800920e200b485f8021077a0edc86090bb253a1cfc3e2939b0a121f8a008c00f077600d486180112182003c01690bf00023fb401090bb007e0d5420b84ad06f24c243e387cd0a121f143e4931b0c120f1c86281d109ea154c16e4035878a003a008c3c1001f002483880011fda00840078011006e00d401d8149079a42ec1eb90c32c5212b4527403b9ee600047f68031002200b485f90bd0042534201ac00920e2430400781c91da600ec0598034807700b485f8011217a23b43ed8749001241c400781c900023fb40108ed3245200d601a8f72806f004400790bd001241c401690bf00023fb40108037218200ec8aa8f73006202cc927403b806e430400890bd005a42fc2a9803b247e3f3c0578419229100ee01b90c1005a42fc85e845900763dca01bc00920e215a4008800920e2003c0e4802d217e42f41ab80011fda00848aa82031ee6052c01890c303563f3c4768e2729d61f5c3d890bb0f9222942568415008a13c2008c00920e2003c0e48001002200dc861803d0406010486087572366454443b821519b6002483881c9005a00047f690e7024a486c00c90671d2206540478fce808342f401b90c3001e00248388011007a45547b980011fda00c40e4802d217e116401080b3007601b426d874123c60104092921b016e419c0cb80e6808342f4007800920e2004401e91551ee600b485f802100023fb401880b300da1cfc3a0874d0f8a013c85d81c904063b4408b80411f9e0c04220841508864d048b58eb080830024838800f039242f401690bf00023fb4513841920ce46449a0403da17a00dc008800920e2003c0e4802d217e11647688ed30aa615a4860803b1ee6052409184c9007900ee01690bf00023fb40108031016600ec03690bb0e921fdc23d841508320c047e7403d80024eb4861800920e207240168fed0042048c81294852362419ca8589e713b629440b48430806f0024838800f03923b4c0a5829c80230024838800f03920044ac4814b012603340918565007900460049071001e004400c81fb2529004601b800920e2003c0e48ed11da600440fd8123204a132401ec18b00e900460c6800920e2003c0e480011da23b4c0fe852f0ad215ac091811f00220f7c1f284c9004e3f3c56a937d12ba110c1cf4037801241c400781c91da600d60a4829c801f00b485f90bd06ae116400490711da6409c01b800f0996430c0ab83d707b6047486090c5013e05b2007c035204e00b485f90bd11da00047f6802d217e0d5c22c80211da21f4c3eb87950b9e0fdc08a800f29d2182416090672172222c968933d1d360c24388821e806f409c85e802d217e00047f680211ee600c401e803711d900f601e8f73006a409c85e84cb218600248388565039a00047f68031005a42fc85e835708b2008402090c1016601b439f87490fa21f143fb90f526820fdc021847c808342f40049071005a42fc01087570082142421d93411f9e03fc3f0403d80023fb47b98031006a409c01690bf217a11640049071004242ec01e84cb2186159402790c10eae14249a08e250fc1013e0049071039a00b485f845900424a74059873f0e9239f43e287f726364e6c75b80438c761424a5090c6808300248388565279900d60049071006a023201ec03f1c1e00de3eb87db0b9e1d24b228f1e806b105401690bf0832105c7e792412175002601690bf0012) (q (ReplayFast.packedGroup 6 0x1bfc06484ff01d2031c4568a3f1152015ca2d8a690c3618cc5309127284215648bf86390c96299c05a88791d0a0cac1f485f70f1e1444517816923b1031e07484d90d56039c3678865224a13fc49380fb018e00ec18c89fe818f1bfc30d80570dfe031a07dc6ff09ee151a074c4d90d56039c3678865224a219c40b86ff019213fc5218a652a9a249ca10863915062a043a9861b07d25192073c6ff01921aac27f84d903a217b42f7808114862a04319861b0b1a29c4369827309222992064c6ab09b23862063c4f709fe13641ac86d510ca449407480c714fe039c0648a3081cf05ccab98a78818f03a426c83590daa219489284ff018e28fc526892701ce291a078c3910209031e07484d9018d03a627b84d906b21b544378829058213fc5358a49118222f453d8a99174a3f5414d8fef22fe156423b887906561e3c3df91d9062e0ca2073c4ff05190326189803a818f0d6494840498a76150404892f4807f1b6400a403b807600fc50a403b807600f201fc03d006e15349cf4037807a00dc50a803b8076135c50e4037943600dc50e803f0f5e00f201fc0370c06287201bc605141600fc0748a0d007a00dc2878a0f1d9e4d7443388170a764aa45084037807e282c074803d0092285c5068a0f1d9e00da01fca0f01d2283424686131426560443387fb095e0da498e80e6807b00f450d803f143a00ec50a80c701d100feab4803d943e0324505803d142a00ec50e8bff01f500f601e84d90c0a00fc07891c9143a0744163939e807f287c50d803d09b200fc50b86b30c8603c4072939c81e313645068a1310624f4a072c9fd08e6460a01fc03d1436287c9e78a1d0c260394664403d807a2ffc01f8a1e807b287401e81d1273e18c437286a5143e330c01f403d943e287435580c914361b3c01e91268193286c20a80c9143e00fc29685fd090e140450b80f1142a18d430094ad071a3334132883e81e3286c50f942110fa20bc2e3963507420da4a3140c9943a00ec0648a14807f040450a8a1b007e044c30084150192287201fca1b0226283450780f1142600fc080c03b0202287201fc415091a1ad444d8897142a50f41c6962b142e38f42b986432842143c2f18193125a21f4a48810d0ff621741aa91e1055200fc7994113941a283c0788a13141615e423a8823127e08fc3fd8a170c7a57e48bb850f142a0da4082c5f91c7904062cc8a0d1436283c35a80f1091a4f3ca298a1702b2281c2ba8643284224b443e887f10ba20e416185c881f7286c50984750b321bfc506836f02e24f3c50b403b943627ac01d805703a2143c36680fb143e06bc8c740ffa5ae126c79780411e9903ee50e805706b203ec28793cb143503ee50e803b80ae27ac0b9803a81db05cc02b40eba34e57e2074c391263a34b4073ca0f0d5e282c50995a708ea4602044c3910a5654cc27b8051011100f6505886f105200f450995a7084500f631c80e5143e34b45078a0b141a3b3c3028037142e50ec198803c81cb190c31e8a170a1e17e42c286312a6e16bc50793e91419035e16393cb0a1d032650580c7818e50f450b86ad01921b3c4368737071a18d48ab89eb0a1e470418e853513a90326ad38d2d1d9d031e2f685ef142e50f450a40bba33216c2008c2c11f123f6c8698011000102e635986b91b0502de0128f3c815b372cb0540ab845632d2051c1f92295027e352871b002a16d431892ec813731546288643185e042c05e848d1259025e71e8014812754ec8d28858811f10bc1cb8286810f279c8bd404f89ee45e45554045a5c6013c043850f0c621ba4021806d0d4a351c047953529b2011443387fb1fa20da471e95910e361bf413385b4811f1ba46a3804f010e143c31886a518e2330c02785870c6201b46228043184e536402c91ae811b51fc0684087810e182498740878c120744036804f0d4a1ba4390817f07e2010c613806d188a123c2868c3710321374a13406d9a8e4b8c0368c510a4602340e88043184e021c02780d102fa4ffc61b853b18e22bbc06a95fa80db01b4046cc371672013c3188043184e1a9418e8b090c8a3142043c04f25c60214566831d1671021631a86e70d4a330c16c404f986e010c613804f18a2021462d8c370086309c26e935d10ce1fec0278c5123c2015c160886f1052219440286af091a251c56689e515ee035c175808718e23f545d28559059e134c14d845d038a0782043cc5b132a015a042c18d0c89013e0278c71186e010c61384dd18b64d7443387fb28ea305402b83591a86286c9638acd26ae0c7cb02404f986e010c61384dd18b64d7443387fb28ea3054296853b188a0d946a18a1b13ca07fc027406d8aa64c3a02cc48f04e5010e6a380430a6601b462d80d100b24c741c492cb01de2504971405980da316c02c808518e230d4318930e810b010c0368c5b01a2016462886ab010a18c42c38c371faa18e438e8627280a0e4410983e91fe20e8c1b38c44810b0164987406d831a010c60a805918a2250c4a3859900ae0b041ac8c3709c21abc9ae886f1052018c6388fd5174a156477f8fef053621e423b87dd1d2a1e2432891d90652049c17f8641188a1b9c001405980b201b4a7d8f291a8d01b602c8c5b00da015a03ac44b0a1d01b639094fb04023e5c86d93e080b3010c02c8c450dce01b4068951700ea0d640428c71010e) (ReplayFast.packedGroup 6 0x43401c95a702fa0c4c587410d8a76344207dc0e709b2358c52c853b22c60e4408680fb152a13946be410d9ada139454140fba2a2458c64380c307060da4029849b0d4e1b9c0e880571e0623142c78867105e03ec0be850f06264ca467d40fba2c60da40e893ab000d039e26c917927ce1b3411384e881b72774027400b84ce38f2001c0d502fe00d406d80df021a002c094818f0006039c2998d7f0362059c07d8da9052a36649908d0681f714cc0d8902501f5039e086853305aa05fc2f481b102ce40940738da301f7587427b89fd079a04b2073c2d50bd235c40bf82951b1a1b9c7978103031232d2001c0d502fe00d406f80db0252063c16a800b01ce03ec2f48d710216000c65a40fb82fe035401a80db01be002c09480e7031e35fc08580031989039e086818f02fe0b5401a80fb01ce36e42ba81ff0a6635fc1508da903160e4c0c88d991a0e126c299817d12350646aa080d30a1631da0c5c4c71e5e122c63b8d9881cf0b54086817f0bd235c40ff8da309c6062479780e71b19062627182d50bd200d41b4838b1a2e54ec23a8823104a1f9c1898809083e33dcad983e92532363207dc10d031e062465a80fb03fe368a07dc2d5031e14cc6b886b902fe138c07d84c7091621842ac40fb9ae205fc2718db905aa0e2c68b8475127e03ec6de418985aa17a4662818f000708ec0ff8003026f1b9c2a34129875a00d409485ed166d04a61d695e50069041e09485ef020e32ea094c1291546042c6b541298bd617b455181078216209a005c17f006a037c08680db01aa076c09b8129026a06240c58b1306b214cc0059151020e064a005c1db06b2064464c803502fe002c79781950bd617b45518da1104e362c24b86d2832b3cbc299819382fe0eb45518d9f1ad6361c69281b080170edc1e483d11e8e3d2422a80b5075a2a8c36982a110ca4a4c3da81bf059a16fc14b800a832314cc8b2418b83b6062416a818f0a660644083916503b60b540bf81951e5e0edc1e88f47202616fc12b8f42820f041cb1494410315064616a81db031205fc0c881932c52062e7a5903d04ba062a0c9c19307a23cbc0cac08d0a8d064e1749012832314cc0ed90250361063e5808b148313548cb0e839309ee127c3bc818906b2091c16a929503173d2c81683bb0b7e412a0c4c4f70a5624f47a58721209904360868d551642015c2f68d4082ff10e45468a8102f717bc16a417188ea05920b7c1a101f905b681585c5209105a60b494b1195905a602b8ca71e52517c56c416589c64c7a0b1c50f03a24aaa0afc3590da1056624d873b05c1055eae180d082ab2004ac941538c1212d20a6c1731e35052e2998398828f05cca4c40b98d5a02e20a2c04518dd050e1b8952e827f1a3c38641398d4a337a090c17304ed047e1ac8f02813f1ab476a409b813e314c17a811f189a181ca5894531062215401d8be309b213f404d411f813e4f3c629409f8b16027c0928c4a813f048408f86a50c62027c663871b0a9a0cc487d80d1046216aca2389d0813f04e4068811f1c7a331c133809e8273153408fc58b024a047c625412580ae044466341218b160054663411f98aa331ca3680152c72455c1b480bd130230ba08dc38525890466158850e822f126c79792d70a4e069c7a6410f945a043c0be89911f6e0c3a027c38b090e013c8e38436822b07ec44381b0815f02bc30b4113a5960342086c359164104166708a3b021631fa080c63d047d023627e808d0a25039e69d8558811b13f42c984d909fa13dc0468105021a039c26c84fd09ee0234082810d020207cc3bf957f0ab2209440483192b662d42086cc531872156441288090b261854ad9811117d904160ed84fd0b26040608084f7002a1a9c38d8c3506624e9c96e8175143202a4348868f0809040627e861481f71b8c08e40e789fa13dcab5408f8c0a023a055c0ab16a1034ea0f95b2811b13fc27e803b011a0c6450140c7818e280a046c4ff011a00ec18c8a0081933c8c06840c7863200ea046c4f709fe500c27e84ff09b20324063808d2c72034c433882f00760c4c31f92ff01da28d2069c6d526ba0d32046c0c9044a023427f803b29fa13fc06486e5023a015a063c0c901e2031c27f803b01a62a2418980ed1479034e06480f101f6039c2c684f709fe136432b86c5020a040406941058d8a03242c6865701a6092c02b4101847200ec35786cf10de20a443287b510ce205c080831f2b92092c512410182aa0fa432a9117084629c49b78a4281f7039c06480c709fe13642f383590bde02045128a890cae1b148d6803b04724d7443287b52b920c7c71740e78192031c27f84d914de039c51f92910bde020453240e7a87a2994a0c8056819313fc064803b063227d2064c6af019213640e89486819313fc06484f700760c644ff863b26e1032626c81d10d5e1b3c43788290846136427f80c90076039c1a540e980760c644f740e780760c644fd828b2739032627b84ff287a27c418e803b13b2005415d40c789fe136435580c901ce1b3c4329125018e03a407d89272842291ca1e8a8a81f70e4427f84d9147e29a42988635287a272c53340e9818e0e4426c86ab01ce1b3c4329125019213fc71e85f901d2161caa694210c7229149a1805b14e503a627f943f14cd031e35584d901ce1b3c43291250c9221bc4148867102e))) (q (ReplayFast.packedGroup 6 0x241403a891906b224bc4a8918f283218e403c850e80eb017c35786b112b20c4c02f86ad120a43ac03a805f06b21aac33b806b00f601fc03e898312e225f48c7863900f3556c28a407580be1ab448286ab02e650644c1406b80be01d402b806500d626fc4b386b100f2021402f407980be01d403589670d62015c4df86a500ca2c244d891410da61b4446084e70672263a035c05f00ca01ac04f890480d7017c03a805700ca01ac4cd91232b0222dc9a589a880d701e403a806500be1a94035853b16125044042c63105a501ae17c805f08f208cc11a89bd287a046c48888bf12ae02dc0c08139065e01ac04a8979080e02a203cd3d1022a247203ac06500be0d6408f807912a21b44356890521d601d203cc05f06b2019403c94190da21ab4482407986b200e436a40758626260a032c065121a251a032c07500be015c433884300fe01f40328f172b5e3b6c482863900f2240c4e283150e361b149e3897680f3210c03e95af120a50f402f80d1044a210c76d863900fa56bc482807f1e2e01e448a88e70e361b141898715066223ba03cc7ad00f201f4147406580ca5094485406580f625ec02f805710ce205c03f80e1120621242c3806501a2032447388f706260c6c74f88ef118e021447e406590ce205c03d807f00ca144447e40658d4a219489288670fce019447a893b16122402032c5870d4a017c4a28f9d0c7249e4032871b268a2452070c31900be015c43388170fce01ec03f8079126e1eac352831d062a233448e8cc301363af449081090a2224ba03ac05f10ce210c0708ecd021a001c18c8074821b219c42180e11d9a017c48580ed11de0c4c47340e190ce0384086811910ce038408b81730fc9045e18982b112f90436421805f00fa417c76d8e61120903864218937062625dc0b989bb01c23b6ca2289c481c3017c03f807d1d82047a069c0df017901b67f880ac80bf017c5ff810c80bf01b402f810d106252c408b80e101a613f445340d381c20484189883100fe13f44b689890f42034c4aa4121906213f449240e185f220c426c807b00fe01f474f94131de2206c1b4883b01c200ec06e88cd0242248429a824522ba143c3718ecd12a224dc30c93611209048641884d900fe01eca7f8937266a24ac069891881c301fc03d8e9f10361fac40c87fd10621364778871f0d4601e41b580e10626228444893a711463af44604117932624bc08b892f296222bc090898b0e3e1ba418d88dd05f20d82090c31312e21e84988895a822f0c4c4b8406d80be26d44d28cc70f42257c4cb883109b201ecae685051165017e086805f10621c7c351806d05f243ec282889080db0c6c41885050075017e02f87a10e3e1a8c08b82f921f601b409088cd11b64c44467412180f601e40ef80dd033e1e1c3fe91e1063624aa036c06d0135045e38f86a3022e0be499f4117924a0be418d90fb11ad017e02f88d2822b0c54473405f8e3e1a8c02f410d929a0c64489406d8636238202fc2f921f5001e08680570632001c092811100be047c436873706b20c549de8dc11801001e02f8057023e219c4178319000e08940b180ed17b1017e02f8057023e219c4178359022a0c74036812101da045c77383728243015c18c83590a1e4f2c566406d80ae0c6402f811f10ca44945ec8121268a05cc22d405f80ae0c6408a8111024a017c18a8bf700da143c7598c0080db047c437882910ce205c87b863303c650fc5fe95d107160fb4ad1848b23e1017e02b8319022a0d6402f806d1d66143a08ac31d00ae0c6404d8315022a04444cf864517e904565608645157d043602b8063063a043408894dc821b018c60240fb8a6a18ccaa8844f011607b207cce371c721bf2079c0831fa5039e5ce8057172901460a48e1a809312440b2403f80ae58c201cc03905e600e40248899007d012602480e5009213749a64049807e00e426c8ede807f1f5401c8b1b007e015c02484e1161a0124270809b007200fc0b482a10d5e13640e88157044a1b4466388670f660afc06a9151002a0e4402840498072012479480e59ed20c648824051898a1a7c24f81852242084ca864049807e015c3f6403f80721364175804900a200fc29981151109014600a832d290a45441759439093a0964a2b404980720bac079803f2412051c13894f90d924dc482f930e807f2b7c270942280732c1c5bf8d2d03a200e4072803f1a2a4f2c073403f80722dfc26c8b0700a227740248007007e2cca024c9dd0a5652dc024963080a359340ab93830b5a4714b0d849f00a2012407c40e7950a13946b74049807e012201cc03901cb143c18c89ff09ca2e6201cc0fb01ce00e47598b7f160e14ac2cc86a70e420e7431b940f180900e60e8803916fe015c0738b0701f6039459684e5045a2812072c52b09b20c6418d8313021a2e7c55386ab0c7a0392086c4d909ca1abc4fb8a0501d21b441578d8481f72c1c2cc8b7f13ba18dcb2640e797f615dc3668b7f09b207442958fd70da244dc4338865105e1cc415c814480a71ba408e403980721b34274853b106603ec0e893cb22d100e626c915101ce458c0298383072200e406c810d02b2001c1d285391db9043626c9163072200e40738c8702fa51342728a32807313648b1838322a2039c64380c306d2014c24d86a701f61b9c0e8805725ca23142c7881f10da) (q (ReplayFast.packedGroup 6 0x1a4c12d826d015216d467a884108da068c75280311c262b54283401d8c0e002200dd4b1001607ec2c9400990aa002c00482b10c62546c12782d50d8601b478a4009801221540058345003a42bc4a489ad01561a4c02687a7049e583c00d8025006e024418191ed16cd013613780512935007600e82510016215416a8e510d8602b2004c00b10aa0b54004801d04a2098400085bf009a029c0fc81f728520ecc00183e125ee3fda026ccf5052202a2004c949001621545e0800901224ce489540099292215400582d5009a1e9c000826f0b7e01541d3800880ab215468b800b19ea3a2c0f981f92852356c0c783bb01e501364d6868f0d262524005960f008e196c67a876503e607dc144818f062e0412023c9650c5d00de4e1854324c9002e01b800b0a9a2f6402680370016153402386a50a8a1c6c198958502861c52026c0370b0e002c00bc6352375002e00b85450016013405383ca809b248c01b80171f76034200bc00b17b2151401b80d1001649e402386a50dc6013419a80170c62161c31685b3130d005e01b804d0e261c6c0068545066a002c35280470316074406892790d9a1b8c491885308da00e4a198211002e0d84283860521b2444c88a90cb2222083c1ab92be802f08d411986fb0b5216b42d383dd0a0e23c400b404d806e034402385450e36294cad2400b806e011c38d83310e2a013400580150d865032005c03701a20134023871b06621c544bf86a50a8a050c420958522ea0ad431892ed0a6e0154005404d808e1c6c198818116ed011e0448047006e0364068807b0a8a14bc08a804d0a8202440c44089808e00dc06c80d117b21c6c19895a4808f00dc06c80d100f61b1c36286930a8a07fc0fc82010246045c31885a90b5a058404480fd02c60994023823302be039a0b1c565197d05860148027030a2f6208bc03700f608040ff86a50dc6450a073c187265600aa06cc037270601ee06c8bd9006e01ec06c8545022e503206cc0d9006e1534068807b0c621a3c2a2862d24f2261c131944881b300dc38d807b0c621b8c35286fd0d2621040d2940c80f71a3c01b807b0d8a4dc4349803722e2583c5ec854d001d00de38d81610476015c07381f3006e14d40b140378e36058407381f3066e0d3c11d8057192e029c0b485450d9a1b8c13582f304ae09a4a1480d9006e1b4c38a886710da074c31c88170e6e4b741b08507032246b4635419183a219b468c40e782d208ec02b816101ce4d620c5c6e30b6610420c4c1b325e606da073c16101ce1c6c319918902d2151433d854881cf08ec02b8b33006e05a42a28a18806f08ec02b81690312036435486d310ca20140c4869302d208ec02b8545166621040b3952b00ae1b7436680370c820c6407341898476015c0b081fb05e64fcc599403797ca30fc61895b3006d0606238871482d305840ff852f0476015c38d914b02c701e45994161847600fa0afd58512fe4fcc34981cd2986583a089c0571665038e9b8809b18c62cd4a57831517fa04445f380e3007613b48a0886f1052044c0ed953b2c8e3042089c11128ce044c04d82d908463042071d4af166a0c545fe811128ce4dc40fd80e3022731042c38631281a319cb1c8c23289e016436940e38a520b6487e80e30225043e6198319172d018e08584e32a7620943bb87b9101204f48cf95b301aa0c7c087806282bb558492085b682b34b24068415793f2301209cc9272ba63022096c2e90021035e02280d727b904a609483590daa00e40af86ad0d5e04b4189941902e63372096c35902be04a436a80390d5a1abca0c8c328253057c1ac8f030d5e30ec18c8b9e80bf017c195412580be1f72064c0c91e0900462c286a50d9217e409280110b5e1bb41258d0d262e0ebc96540cda026056c06340118bf21614a3d86c9024a0954396838500220e54462922506b217e42c286a5076e1f0406692ca824b00441ac85f90b0a1a94364812509263f8c60993bf070a1bb44b08129076e0eec06688b5049a1644141833b19e500462fc858528f655742fc8f0b0b0a1a9436483af0bae34340088631191100462fc8f0b0d921614352955d0bae34341d7943d025a0eec137956122e20042096c5f9259657b2066c0cd1a4e3f840b080c6825316142fc947a824b1344379902e824313e4418411f80c657ba08dc10d0d2d046661f831319c5045619885248203037c8cb406381c2018c26b80e102020434a6b83310e36060c11995a5022a4f7208bc6050d4a1c6cb1c86310b0e4bb4b1585610a6d04564e891571525043618c94de8203038436e823b00ae535a031c4d7188e04040318c3e820308ec62381010a9a4f72080c10117c21ac4368886d0e6e060c6058abb04be3704823809a820307442f785ed020230fc620943d0d8a15b2080c1d10bda195c62040e1a9923122064c15d1c6d02deab780fc813f279c1ac8242810b14a42a34083839633aa03fc6bf0c2a22342c9407d8a86227203dd3fb01a101e61978175036206cc4b5927e80eb11d4080406b982e2b3c0418b3a80cb110c94b81b7018605da02fc05f00ca01ac0af80570da61b4403a893300be01ac03286d10102057c369805700ea01e418c88fa80f301ac032805f0da6057c89184e109ba229c9a580bc80eb017c49b8081124a1374495406b80be01ac03d807f00fa19dc35886ab0d5a) (ReplayFast.packedGroup 6 0xd2409380030df21a2c3448ef3005a379412d82631c3a00047618207006601c439f91fd047a396c90d861e805b05241e383db029e396c77c8f050996032200fc685003e00b41a4811d00f500b600f86a30d4e0d24073401f8006007c135826d04c6379476180331bca3a8c0c686f90de21bdc01780f9011200b2017cea3031a1be406a81b1204a00b658e8e5a803f000c00f826b11b1007e35380fd00061be437886f7003e00ec016826b01f100b635383192aa9007e03486a701fa000c00f826b2025007e00181d704d6007a001c6a50d461a9c0538003006a095c12f8269005a01b401780fd013e38b47188e291b9e00cc058812f00de023439f82d123fa38ec9d282c120b100be0538003006a09a4016806d04ae1a8c35386f7031a028c6ec802f204a374409894791bf6030c0d3850702ee37346848553016a37b41f08df7015e4be42298df2805f00d413482570146377c02e80031bb2097c6ee80a7005a01b437c86a50d0e1a0c34586a30d4e2a6c6ea81b328020354a2a8089037637440988dfb0a0e154c05980b51bee02dc2f085dd298a0edc4458ded01520b9c6f4859b0a7a0b1414b8c8b194200bc77740b78d4a1a8c72880c11bdd02d66ef86a50d0e1a0c35183bd01b237ba059c0b51bee121c04840a3814e000c01a8269005a01b412f82570d4a1a1c34186a301463a6474e80b70112393c0998eb9017e02cc75a83bd1d5e03662f080c18b7e041c16a40bf840e33a439f91fd047a0d0475340b78df238a40d8812b204a393a051c0a7000600d401686f9025e04d405181b1204a388a051c0a7000600d4016813b025e02c40c6825f0d461a9c0448e731ca6141c67485530e821d143a6878f0146030c0d381771c06398c6ed85631cdd028e058818d03d6392a044c6f90d4e409426a406d8df21bc435386f71d7637f405181351cee0c8481280b6805b09a401d808900da3aec6fe831b005a154c0198de7089239dc0dd90251d25022635180c700761a941d694fc806b000c35180a71e123a8c01a81b9017e37940588089018e4abc1ac874500f61e3c6c740899bca3a8c37c86f10d4e1bdc0448135039e03e405bc0c1016d02fe3518f090d4a1a1c34186a704b209840008ec3017e3be42df85e105aa043c06c800b1502295c548859b1301036637c86a50d461a9c16a810f24320d64782807b14720f4472d8ef70216166c65840bf8df21bc435186a707820f141178f04806b1a8c0538f09000600d405f801f04b2000406c82d501e602a206cc0a71e1200d405f86a506b2048c0838e5a817f029c35286a302fd00d600186a3014e3a8c78480351bca007c05880c7255a0d643a2812300f61e3c72d818d136d00d6343868304b24a34ac5401f9d461be437886f71bca022409a801f01f1000e34386830692073405480030b720ec477c85e12976094412c846508d63b0c6f28f011c3e3bf2001c349014e1a8c0e68f0901b2074405482d501e6000412c8de50df21a9437886a30d4e1bdc01a800301f2483c0b792fb01fa38447418e5b031a070405f90610e7e194c44740f38b7e16f477c846f1e19036606c80a8805b1a8c353802c81cf07fc55c934e81b31a1c37b88aa814f1bc417980a7015207dc1a7833326960362053c2f31e1201dc09386a50d0e1a0c35186f7014e26542f2814706b211b416a8ef90b7616fc7868001245a197a053c0a701ce11b44058de51e0236743a487f701663c241f080f30eb2105412484711e1903ce3528e43152d039e1d884712975036617986830de202a43ce81f71f3e0d3a044c0891cb5028e09782691bf901ee37c86a50de21a8c35386f701fa01ea046c6a50d461a9c73b809f1c4502266f2812f1d4501fe1038e5919d101f603e864d0c7636ea03ec8c91b6901ee12180f880db3b2412f8f0880c70c7c0b38eca80ab0374422405184fa0c2a026c23502b1011e1599632804f009c488401d98f6002c00e403786d2455a00ec07f006e1afcabf80470d7e183c36282d5003a1b1c0268c8f195a32946418051095e1fec4118423198901461b4836f196a455c66092611989013637f811f0d261afc36282d5006e183c0268575258220648d1816710821852026c0370d7e535402686bf00610136023863122ae0e1409f40478d7e00c435f80370d060c6c18c8047156900de35f86c505aa1a0c04d8c391852051401b8c5d1b92305c59d860b0a1e164c023c5350e36320201bc6bf00621854318871b0d7e1a0c349940d10824bb40d285928063185400a8592803b1afc00593750d7e0c640a8400980121b1438d86570e2a0d0c362871b0cae1c5419893630f3900260ed800b0e36002417a82e905e60d0c063801d03fe07cc67a87150d0600c4abf81db00120bd4174800b05e6031c00e81ff06861c6c0f98cf50e2a1a0c0188047198a32b464184e32a76208c3fd831310b231fc647888d006e3652023c009001600741a1871b03e633d438a807f00120bd400582f3018e042c0ed82e905aa00740ff83430e3607cc67a87150d0600c43478e1b22b61d5c23680470f4e013418c8d28809b05b48294031801630e45f68c170136002c38d86ff028a11d40b2867f00c6185200ec00905ea006e0058592801301f400d801d0016002416a800b014600c430a4037811a141a018c00b018e1c6c19881cd02e625fc5598e1b0d22)))) (q (q (ReplayFast.packedGroup 6 0x7fc2258be5269630c401e8ae12246123443388650ff62014258868101aa00d203fc04500f7054c287407390ca4494434951327da4d12036c63305fa0e0425240678a1e53e418c801516c5015e28383de806314d40184007800e015c033806d21d64382036c06700ae04a4433806d000e002c5ea8843242a57c4138920921c101b60038067179a03b4870406780ce01b400580070b724bbc03d406d80da0c4c033805705d2001c005807300fa2da40a98b6280fb0cb4b29814c80e7019c003805702522194892800b26e2055c875951c80cf01b402b82e9000e0d642cc86cd089603b403e80730626331c5b0847500ce0c4203ec00b000e50fc1898b6880e7015c094886d0e6e0d643358639000e03b403681dd00e6015a036c0570016001c094886d0e6e0d642cc86cd167a50fc59a81530a1e01b4335863900e717fc4d1406d8896026c17484751652019e00985ff0bca0cfa003c0570016001c18c806700da112c287863d0c76319c8758c0480db0c64022406786321b340a2805729a604a202dc6ab0d622d4a029c17d21fa19cc02384f71195012e06e92c709be200a01fc6e505063b8a01ad3210065000600090fa80630004640402d800254d2015c001198500a600093a680470004a07401f800244f200dc0010df9004eab48012802f1af4af54013802600cc00d8029002e007c0118cc700b6508a00bc02d002e00aa016c6f30c660e7200bc029002e00b2015c2db0a620b5c02584f7071e00a604780238036008c089801f8c2a006e00d801f00520e2c7cd8969005600d400a402b8a623e6c17e808b1b5612044e181b480530e2c00d801f002603bc07b80290296165c015801508020e040339480805303dc1c58f9b0a6200a4018945d006b00d446a84a48063069c0238014803f006c1c5956310260b6c24390d701de03ec02080468037006c01680130036151a00bc01f13b9004e029917909ee008c009808f05b2044c01840138046014c009917909ee00fc018401380e6014c1c5955722f213dc7978013002e4f1431a869d046a16749c9806c80e7014c005917909ee00c2029d557071603fa011c38b0a6201cc03e802300fa014c1ac803905d22eec08e407d8dca0e2c03e95630239014e029838b00fe558c146407f80a601f6372811d0a620e2c039807705de13fcaca80f522c213041238d590b3a0ff404140538a620e2c0398053004713fcab1802280a701f496980530c3901f6409823b026e0472029c073071614c403e801500a613fc011d3eb2b2a008c8e3945c80fb204c06d82da80e718cc96986f3073a00c4319803903a201cc31a86ed05d2023488540738c661bcc1ce86350dda179c2ff8073001601fc00380891b5a36d46db807d2aa50226003800b0cbe0ba40948865224a00e4044807d221a023627f81028113002c0878daf124e36ca03fc00b02522194892807b00fe043c5e38927179501fe005812910ca449403f863b2aa6055a03fc9cd17a901ee5e28bcd287e2f42039c6330de60e74969803080e30c645ac405980b200ca037c0df1d56465a036d52517b101a6acc859e80cb48049c083e90ff23c5489295e280a346bc65b40258002330c0ff8064802300cc0088051004a101c32d8f14804b18c448880010e3e38f41c8805100160b5400e85870c6202ec01289c11342093c6828709015901469df86310b0e014431492791c7a0e14318858700a2189c20380bb117e472c05440518b0e18c4a158298802300cc2c38631017638f49df962b070a0044a8d891100d25164028951929963a1493c840700d901462c38631277e38f405d80f12c560e14008951b122201a432c806f00a201c4244953e80e300045844051800218c458480010dce161c31880bb0e3e244471e83852c561bd42838e2b070e01445ec406f8b0e18c471e80bb2c560e1448886f5117e033c06292df17b101a600089bd0dea1b9c1d883b7077601bc2ea85d11cd201a445f80cf01963f8496f89d280df00044de86e7299601bc2e988bf227501bea6591ad1c1649e4036c001161242d2034c0010d42085c45f82b70196487a028c05112ad0186246815510b100ce0198bff189e047a019c06100d20464289800b01c24f7402b82e900663c4c18f83048067144c0348061021a00ca034c06f00c2144c03480ed0db901a6030851300d20ab4036406f80c2144c875806d80ae1b72034c0610a26002c07093dd03a200545498f030e42219c43289091086449402b8d870e063622030c0690a264f7403082c701360634b1c8c1d0c8a30b2034c5130016038418c806901024c745c0836913022e42034c0610a264f7418c82c71742556400580e11e0658e4b238b8116de139c2c14061abde144c0e8800b01c24f7408d801501ae4f2ca9e405d8c6207ecb23891101220182027c72103fe27f403c8e04806b120439e4033965e001c61f402f803a25fa016c04f05b5007e27d91610b2a1504052400586320512001c5e902f50006001825b005a007c09380030de20174034826b069e00bc0ea83c31bca000477c8005006500be00f802d00d2000c135826300ba49f401783cf078600d2034c077003d01762ff8002806b1a0c3458e1d00023b0c77b8ef910c600ce6f18f0c805f4ee41608ea3000237947618f05016201fc04e880b00e63c02016c01f040207dc34189ad068a) (q (ReplayFast.packedGroup 6 0x224012803519fa00340028319006e0144a10887d0ff64a6c02e400597fe0012012c03517fe00948ac803f2c72019a01fc03f04be3e9201fc605221d009601a800d004a0b1c318858701fa4ddc3028ffe804b2ffc0338081004a01fc359870111021cdc33680ae804b2ffc012403597fe0204000807d017200fc01b8145006a2c0a01fcbff00fe00d444083192842011201ac81f0e6e479c3378076804b00dc0a2884f004900c618c804e804b00dc3378144801b003405980d517fe00d4034400d81aa07fc29781b102ce3a040e9800d007e00c478980a905ea09a413580b508c611b404c83e1004a490201fc00d05d202a4234811d12f60284910803e80630354045400f97fe1c84018800f00f5022e0ff852f03622ffc390800d226a074c74080a9068214fc928808b267200c400740998dca474c1f780a10f4a0264306800a816b07fc29781b103a61c849a940b381aa587427b90e5024201ca058c0af028901fe18c803c80fb000403e831900fd02be18c8044815b1ba403d40338a4200ca055c4030065029e2038032814b102401940a382fa00ca04fc4a1006502762948032807f1ba401f407983e601e204bcf290111025623a80588123195c362802080030004af0408f80024dd2046c0012c0d01ae000806a8117000406640898002031a043c0010155020e00080868103000416a407f80021ea203ec0010cb901ee000861480ef000438340738002164a037c00124cd01a600089e680cf00046df4065800234a202ec0011871016e0008b7a80b3000460b405380022fb2028c0011851013e0008b8c808b00045e9404380022eda01ec00117ad00e60008b66806f0004639402780022d42011c001173900660008b3a801f0004655954f2bc1002e000949c800f126c01940018002003c003800b2c7234b400a400b800e0004b1c800b273200dca7c4007800e58c4007800b000214cc0098019004613dc31b8053009d0066000800f00222c6c00580010026001c00c802717ca010c607803b0d6211d478740278002004c00c800717860c645df89fb1a022dca00cc0072a5500465788110801f001c599801100320ac4096800126e2004c007401980320002008c00100220066696803c8023002c01e8001030608d4119877928220004040963900721b3c432912510da1cdc43387b3030608941c8801317b2055c9918cc7167e4c3c06a94510272143a000c051002200040228183046a4d344cf805d01050046005800100222e3c02880bd008a016c0c18235044a009c4f98605063657045528867133e1ecc041809728a2591c1c280d5117e57ec039803280230c640134001800201443ea400180b6009c028800b062600040e8815700ce4d7c987400180b61ac401386d3008a0b040c18225232e03540808313046a18c42c3806500d20004074939d2bf60162000c8670ff60c6418d8183046a0004179860500ee00647c4809510ae3f6a000d31d06d245dc9c080330bce18c4179801100020392034c05b0582009c0059399003256e2032d6470089016e0288045004e002c02d81d106b24c741b4831915422cfc5a18b53169201a45a78065184a00cc16c88f280d3016c1ac80511631016e02d806f0252009c189805100ce01a443291252ae64c3a037c0450562016a034c0450562002c028815680b7009ca83804503060894028800b004e01a418c8b531692016c78184e710ce01bc8cb89ed01aa0062034caa1004d0146022807b0562060c11282c700d21aac02880271b224d2c9ce407b80d2011401383130632074403d804d16ca4f2c5b1407b8e4207440c1807b03fe50dcad2407b83a22a846a3935f29f101a6013800b00d201ec03e939906322e145a9407d8016011403d81d100a2009c35881830da2089443387b327320c64a2880df22e6281203dc00b008a0b1c9cc406980163012028c027001654440228051058e4d32028c1d1286e01440348f13269901a6022825f08f101460e880450016197c6a981830c0a097c8874045804e001c0229488809b0ba403e4045804e0134022934b000e53f400393c90e2d01160138045009a001c5788b5e809b0114013804d008a01a40058007004e2d7c18c8015175e139c0288ee910ce1fec9518033057a2dcc2118bbe80d30114013800701aa037c03d831913f6006603b81fb05e6056c24a8581003201a203dc045004e0136003811116bd01160138007155900d603b85031e4d009e00380272c62009c022850f269a00d48ab836913020392022c027006a00de0a98d46806b009c0059398804f00d401b82c7006e14bc0058035004e30143748a9305c603448b98952806f002c0138c2b006a01140ab809b09ce30141588bef0d621b4c433886f0ff620a40268033006e4e02026c09b09ce04242118c18804f01fc4cf803500fe01ec04186310b0e013404d8027094a0c7c5d28c1a804f18c40134083802a267a03dc04500f60b1c01a407f806a01fc02282c700f501fe01a80450136020c01984e7235e2194892943f2ae6038c28796471a9e01fa041c6ab09ce46bc43291250c9221bc4148867102e1fec00395091cba4e042119573276101fe04d807f277a005487e817d09ce46bc43291251e4222e203fc09b09ce309201ac18d000e308401a809b0c8a30c201ac035007b001c59940358016001c6108c5f00fe) (ReplayFast.packedGroup 6 0x76c8ea831f12ca3ac404e80a3061a1a7c01940078002004c3d0800b001e07fc0fd81db000620c426c8007017a296c64682a1259e386c6988d4902161564412928522b21ee481b90410b8a005a003c003176600040098007259a1a4c38f800f03fe00a40fd8a93068a0c341858179003625d440c87fd0031006e0b391a301450066000848d000620c426c800b29de4ea48bb40138002514c0018013062601c2009c00b133e000c189800f03f6000c0748009167d0046000800f03e607fc41883d510aa46ca007c00100222ffc3038855001e021496d401180020044051800b005e2ffc758401180021c7c1a780010c0e0bc442a927a801f000438f834f17fe00a430382f110aa1eea001c0010016003c5ff94b1013600ec00c8003180e004460c835f00264b3c60886431829004e0008003001e52c401d8bff0136002c60380190022306402a8abd06be123448f883109b21b5c1768bdb02160a9c0b2918d06da2fc422b8807101a202419283270ff6205c3bd88250282049402f87ef240611f4a04809d253615643cc8669014628e480640038002135c0008bff0136002c41884d9000630ac6138475127e4f3c61140038002004c5ff801b0dca0064a58803b013620c426c871f003a007c3008e3d0c620da400196490ff24f0c40284752b662faa00fc001003a00642468bff296200ec04d801f08ea008c9e78020804700045ff809b08ea006441884d9127e372462f402182ca2f9a00fc00100321234a58803b17fe026c41884d918b6464c5f5401da8a60002009c00100261b6c0008019091a2ffca58803b01364edc02a81711599004e000800b157e004c613401b8002135c0008bff261e0004287801917fe026c41884d900ea055a00cc001186e4f3c087800117fe026c0078c0908ea20c426c860705ea215449f8c3a801f0004007871f17fe00a497180010032002c00794b100762ffc04d82450a1e0074595801b166a18ec1af84d7167900760008bff001e0c1c38f8029166600045ff871f001e00a4122850f0c160c549e78bfc803300040078307048a143c6188b2d186e000430593cf021d003e00794ab071a006200dd3cf0001006600091670c061a3ca72401597fe0002007c00100162ffca58809b0076003c61b8c27159a077c025945317d5003e00a800f00024b3ca58803b001603f45ff809b00322b0456486070bd221547ff8ad113c60d7a00cc001296200ec00580fd17fe026c0ef80dd1fce181c42a8734802b00040058abf00270bd4000800b183652c401d8bff01364b3c6118011125230aa008c4d70001003e17a8000801b034c04d400baad20002004c0010d7a042c150883109b21c7c06f8dd30eea1edc09e8ead0595001e3038000800b1ad48fc929a800301ec039801100160002001c09d0035000600a80010c621ba401580050012000a002c001001e000c37483190056044400c80530136059c02e9541012d00060018319001a026c02e80050002001c0068111002612440298165012a0512003c00d000e0052009d33301110006002800d0002054402e806f00a201648bb87fb1046026c2118144800b0034009800480130c6400e40059f36007a001c005004a11cc0118003007a0024010804f002a05cc013806500da018c00c4025808600240118021009e00640b39273102e208c0478556804700840048f9b00b6005403286310002013c1b786fb091e010c9e189b303f64b6c0b392731032206c3fe87eb09660bdc21240098042013c0218015001e3e6c318805b00ca0004011808f01d5001e05180070ee20022010c01502e6004c99980890086019401380210012012401140098a66028c00480471a06575a010c0210146001c3b84021802a05cc00993330112010c032802700421dc424581650045008602180270112059caa08022803f006400e800300fe0074057801d0062003c00f8014803b00540078003006e014400e81450032007e0b3817524e62074441942104460202007c0a3001d0076028848f0136000c01b814500b211d400a817300a61adc0a8893f08463c44040882107d216348928f248033000c758800f8dd200ac04e8015001e029c0198471266d003e04e80150012011c007940118ae2392007c1f30151000e374802d002a30d401280030146027400d8009001e02ac0538ff100324a9ca00923b091207c402b400f813a028c019870b28e1002604f80a50065000e61a801d005a00540108003067a33d2001c02d002a1c6c00f8009186a007401086390162003c0128011053e503404080010aea000c3368851105e217497f86bb010d009601680910029003e247800e80331c2c252400f811a013a002d1730009003600282f31cbe01ca005d34b000b2ffc005800f00b20014039807b22723c4c4cc8179009a05ac045800d11a9003e002800b17fe1c84039807b063214bc89c8f13133205e4026807900b6202c054808b001b05dc23480411ab500165ff800b000a095c135800d03a644e4039400d815211c4804400b97fe003c039400598f62ffc01a80250bce33f4002800d02ba006418c800b0dd200ac039401997fe02b4015806b010500362f38721278a0e346848c79249100165ff800500f5002e00c8313007100165ff80890102009401a8cfd0c62002c2be804d000a013c00c802700c2008a002cbff0102))) (q (ReplayFast.packedGroup 3 0x4c3d0800f03f6386c38f81ff005200440018d1308ea40ec18c94c6802f0004003800d000a4b3c38f800f03fe004c014800b03f6076c41884d9002e297c10d8a4d152215746e4882315121fec300917706d238f454940178002003400280130f42003c0fd8e1b000e1c7c0ff80290022000c0058009021639ac687400d8002001400987a1001e07fc0fd8003001602f46b48caf001229fa002c0010026005c00781ff001602f400392cf0f4207ec00c8c95144632a400686430009006600781ff0006540400781ff001602f40fd800300124fe200bc001259e0064009800f03fe20c426c801680331acc35a810e802f) (q (ReplayFast.packedGroup 2 0x4e648f780e480170004a5880052739002600580052699001e001831b000e0004005802f000a000c18993db09862b4c00494b101d1001e002800b005e2b7400140058002135c000800700261e8438f800f03fe00a400581fb03b6000c41884d9000a00340088017190a28a40498c9080230004003800d000a) (ReplayFast.packedGroup 0 0x20bd400080030e3e001400380150012002c06f831b131a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38758 : (runProg 6 (evenMask 217) (s38758,get4 s38758 0) p38758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h84 h88 h90 h96 h100 h107 h111
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s38758 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,(R Z7136 u28 28),(R u1 Z3 1)⟩,⟨(R u96 Z803 96),(R (R Z4781 u86 86) u120 120),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1903,(R (R Z5337 u90 90) u120 120),Z1903,Z1903⟩,⟨(R u100 Z2706 100),Z6032,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z247,Z3884,(R Z7445 u28 28),Z247⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),Z4889,(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,⟨(R u100 Z2057 100),Z5459,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6248,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4227 u86 86),(R Z7757 u28 28),(R Z491 u90 90)⟩,⟨(R u30 Z1455 30),(R Z5023 u107 107),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u100 Z2285 100),(R Z5581 u120 120),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6550 u28 28),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z644,Z4414,Z644,Z644⟩,⟨(R u100 Z1739 100),(R Z5269 u86 86),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2524 57),(R (R Z5815 u107 107) u120 120),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3445,(R Z6841 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,(R Z7205 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4802,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5376 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2758,Z6100,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z317 7),Z3995,Z7478,(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R Z4923 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z5482,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2964 121),Z6304,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4271 u90 90),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1564,(R Z5054 u120 120),Z1564,Z1564⟩,⟨Z2346,Z5748,Z2346,Z2346⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6632,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z679,(R Z4618 u107 107),Z679,Z679⟩,⟨Z1765,(R Z5285 u86 86),Z1765,Z1765⟩,⟨(R Z2584 u58 58),(R Z5840 u120 120),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3517,Z6896,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R Z7256 u28 28),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),Z4852,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1968,(R Z5392 u90 90),Z1968,Z1968⟩,⟨Z2829,Z6144,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z415 65),(R Z4039 u120 120),(R Z7592 u28 28),(R u65 Z415 65)⟩,⟨Z1341,(R (R Z4943 u90 90) u107 107),Z1341,Z1341⟩,⟨Z2183,Z5504,Z2183,Z2183⟩,⟨(R u121 Z3046 121),Z6356,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4299 u90 90),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u96 (R u88 Z1637 88) 96),(R Z5211 u86 86),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u111 Z2437 111),Z5774,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3352,Z6750,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),Z4686,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1851 100),(R Z5301 u86 86),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2625,(R Z5866 u120 120),Z2625,Z2625⟩,⟨Z3611,Z6937,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,Z7299,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4868 u107 107),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u71 Z2010 71),(R Z5408 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2874 u87 87) u120 120),Z6200,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨Z459,Z4095,(R Z7736 u28 28),Z459⟩,⟨Z1390,Z4973,Z1390,Z1390⟩,⟨Z2248,(R Z5557 u107 107),Z2248,Z2248⟩,⟨Z3123,(R Z6454 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z596,Z4346,Z596,Z596⟩,⟨(R u65 Z1701 65),(R Z5230 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2484 111),(R Z5796 u107 107),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3413,Z6780,Z3413,Z3413⟩⟩,⟨⟨Z773,Z4745,Z773,Z773⟩,⟨(R u100 Z1867 100),(R Z5319 u90 90),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2663,Z5980,Z2663,Z2663⟩,⟨Z3665,(R Z7043 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,Z7179,(R u1 Z9 1)⟩,⟨(R u1 Z817 1),(R Z4785 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,(R (R Z5364 u90 90) u107 107),Z1914,Z1914⟩,⟨Z2719,Z6044,Z2719,Z2719⟩⟩,⟨⟨Z270,Z3935,(R Z7449 u28 28),Z270⟩,⟨Z1082,Z4893,Z1082,Z1082⟩,⟨(R (R Z2080 u72 72) u120 120),Z5466,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u121 Z2952 121),Z6262,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z499,(R Z4238 u86 86),(R Z7762 u28 28),Z499⟩,⟨Z1487,(R Z5028 u107 107),Z1487,Z1487⟩,⟨Z2295,(R Z5585 u120 120),Z2295,Z2295⟩,⟨(R u111 Z3245 111),(R Z6562 u28 28),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4555 u107 107),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1746,(R Z5273 u86 86),Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z5824,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3469,(R Z6846 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,Z7220,(R u65 Z33 65)⟩,⟨Z873,Z4812,Z873,Z873⟩,⟨Z1952,(R Z5380 u90 90),Z1952,Z1952⟩,⟨Z2767,Z6110,Z2767,Z2767⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R Z4013 u107 107),(R Z7522 u28 28),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87)⟩,⟨(R u57 Z1250 57),(R Z4929 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2140,Z5489,Z2140,Z2140⟩,⟨Z3018,Z6316,Z3018,Z3018⟩⟩,⟨⟨Z547,(R (R Z4278 u90 90) u107 107),Z547,Z547⟩,⟨(R Z1574 u32 32),(R (R Z5197 u86 86) u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2384 126),(R Z5754 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3321,Z6668,Z3321,Z3321⟩⟩,⟨⟨Z689,Z4651,Z689,Z689⟩,⟨(R Z1788 u36 36),(R (R Z5289 u86 86) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2599,(R Z5850 u120 120),Z2599,Z2599⟩,⟨Z3524,Z6904,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,Z7273,(R u65 Z65 65)⟩,⟨(R u84 Z947 84),(R Z4856 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1973,(R Z5396 u90 90),Z1973,Z1973⟩,⟨Z2833,Z6168,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z424 65),(R Z4057 u90 90),Z7614,(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z4947 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2188,Z5508,Z2188,Z2188⟩,⟨(R u121 Z3059 121),Z6394,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z577,(R Z4305 u90 90),Z577,Z577⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5215 u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u111 (R Z2449 u107 107) 111),(R Z5780 u120 120),(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3359,Z6759,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z736 71),Z4702,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1855 100),(R Z5305 u86 86),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2635,Z5871,Z2635,Z2635⟩,⟨Z3633,Z6941,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z7327,Z141⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4872 u107 107),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z5412 u90 90) u120 120),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z2884,Z6208,Z2884,Z2884⟩⟩,⟨⟨Z465,(R Z4194 u86 86),(R Z7742 u28 28),Z465⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5011,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2255,Z5565,Z2255,Z2255⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6468,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z609,Z4362,Z609,Z609⟩,⟨Z1712,(R Z5234 u86 86),Z1712,Z1712⟩,⟨(R u111 Z2489 111),(R Z5801 u107 107),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3422,Z6789,Z3422,Z3422⟩⟩,⟨⟨(R Z781 u32 32),Z4750,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1871,(R Z5323 u90 90),Z1871,Z1871⟩,⟨Z2667,Z5994,Z2667,Z2667⟩,⟨Z3674,Z7078,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,Z7189,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z4791 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u69 69),(R Z5368 u90 90),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6062 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z3975,Z7455,(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R u7 Z1141 7),Z4897,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5472,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z6276,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,(R Z4246 u86 86),Z7828,Z514⟩,⟨(R Z1498 u94 94),Z5042,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z5723 u107 107),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u111 Z3256 111),Z6572,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z654,Z4582,Z654,Z654⟩,⟨(R u100 Z1752 100),(R (R Z5277 u86 86) u107 107),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2548 121),(R Z5829 u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3475,Z6883,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,Z7226,(R u1 Z37 1)⟩,⟨(R Z888 u20 20),Z4819,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1956,(R (R Z5384 u90 90) u107 107),Z1956,Z1956⟩,⟨(R u126 Z2803 126),Z6118,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4022,(R Z7530 u28 28),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z4933 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5494,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6324,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z553,(R Z4286 u90 90),Z553,Z553⟩,⟨(R u96 Z1583 96),(R (R Z5201 u86 86) u90 90),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u126 Z2391 126),(R (R Z5758 u107 107) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3327,Z6694,Z3327,Z3327⟩⟩,⟨⟨(R Z701 u94 94),(R Z4663 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1797 100),(R Z5293 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2608,Z5855,Z2608,Z2608⟩,⟨Z3538,Z6915,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,Z7285,(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4860,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1977,(R (R Z5400 u90 90) u120 120),Z1977,Z1977⟩,⟨Z2839,Z6176,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z431 65),Z4066,(R Z7648 u28 28),(R u65 Z431 65)⟩,⟨Z1373,(R Z4951 u90 90),Z1373,Z1373⟩,⟨(R Z2210 u47 47),(R Z5539 u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6410 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z585,(R Z4311 u90 90),Z585,Z585⟩,⟨Z1659,(R Z5220 u86 86),Z1659,Z1659⟩,⟨(R u111 (R Z2453 u107 107) 111),Z5784,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3380,Z6764,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z745 71),(R Z4726 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1859 100),(R Z5309 u86 86),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2651,Z5962,Z2651,Z2651⟩,⟨Z3642,(R Z6993 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3864,(R Z7413 u28 28),(R (R Z165 u20 20) u36 36)⟩,⟨Z1023,Z4877,Z1023,Z1023⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z5416 u90 90) u120 120),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R (R Z2903 u24 24) u64 64),Z6216,(R (R Z2903 u24 24) u64 64),(R (R Z2903 u24 24) u64 64)⟩⟩,⟨⟨Z477,(R Z4209 u86 86),(R Z7747 u28 28),Z477⟩,⟨(R u84 Z1429 84),Z5015,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2266 u36 36),Z5572,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u126 Z3200 126),Z6492,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z623,Z4391,Z623,Z623⟩,⟨Z1730,(R Z5261 u86 86),Z1730,Z1730⟩,⟨Z2506,(R Z5805 u107 107),Z2506,Z2506⟩,⟨Z3428,Z6802,Z3428,Z3428⟩⟩,⟨⟨Z785,(R Z4773 u86 86),Z785,Z785⟩,⟨Z1879,(R Z5329 u90 90),Z1879,Z1879⟩,⟨(R (R Z2689 u20 20) u36 36),Z6004,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3690,Z7106,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,Z7196,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4795 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R Z5372 u90 90),Z1928,Z1928⟩,⟨(R Z2745 u61 61),Z6072,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3986 u90 90),Z7463,(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z4902 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),(R Z5476 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2960 121),Z6294,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z525,(R Z4255 u90 90),Z525,Z525⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5048 u120 120),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u111 Z2325 111),(R Z5740 u120 120),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u126 Z3293 126),Z6594,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z663,(R Z4598 u107 107),Z663,Z663⟩,⟨Z1756,(R (R Z5281 u86 86) u107 107),Z1756,Z1756⟩,⟨Z2560,(R Z5835 u120 120),Z2560,Z2560⟩,⟨Z3501,Z6888,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R Z7251 u28 28),(R u1 Z41 1)⟩,⟨Z917,(R Z4823 u120 120),Z917,Z917⟩,⟨Z1962,(R (R Z5388 u90 90) u107 107),Z1962,Z1962⟩,⟨Z2825,(R Z6132 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4030,(R Z7588 u28 28),(R u1 Z389 1)⟩,⟨(R u30 Z1293 30),(R Z4937 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2171,Z5499,Z2171,Z2171⟩,⟨(R u57 Z3032 57),Z6334,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z561,(R Z4294 u90 90),Z561,Z561⟩,⟨Z1591,(R (R (R Z5205 u86 86) u90 90) u120 120),Z1591,Z1591⟩,⟨(R u111 Z2429 111),Z5766,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3337,Z6733,Z3337,Z3337⟩⟩,⟨⟨Z705,Z4674,Z705,Z705⟩,⟨(R u100 Z1847 100),(R Z5297 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2613,(R Z5860 u120 120),Z2613,Z2613⟩,⟨Z3575,Z6924,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,Z7292,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4864,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u7 Z1990 7),(R Z5404 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,Z6188,Z2863,Z2863⟩⟩,⟨⟨Z450,(R Z4086 u107 107),Z7683,Z450⟩,⟨Z1386,Z4959,Z1386,Z1386⟩,⟨Z2242,(R Z5552 u107 107),Z2242,Z2242⟩,⟨Z3118,Z6428,Z3118,Z3118⟩⟩,⟨⟨Z591,(R Z4335 u107 107),Z591,Z591⟩,⟨(R u65 Z1689 65),(R (R Z5226 u86 86) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5788,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3386,(R Z6769 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4740,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u100 Z1863 100),(R Z5313 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2659,Z5970,Z2659,Z2659⟩,⟨Z3649,(R Z6997 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,Z7422,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,Z4885,Z1047,Z1047⟩,⟨Z2050,Z5426,Z2050,Z2050⟩,⟨(R u57 Z2941 57),Z6232,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4218 u86 86) u107 107),(R Z7752 u28 28),(R Z487 u90 90)⟩,⟨(R u84 Z1440 84),Z5019,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2280,Z5576,Z2280,Z2280⟩,⟨(R u126 Z3205 126),(R Z6542 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z631,Z4402,Z631,Z631⟩,⟨(R Z1734 u36 36),(R (R Z5265 u86 86) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2515 57),(R Z5810 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3437,(R Z6819 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u96 Z794 96),(R Z4777 u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1897,(R Z5333 u90 90),Z1897,Z1897⟩,⟨(R u100 Z2695 100),Z6012,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3707,(R Z7131 u28 28),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,Z7173,(R u1 Z5 1)⟩,⟨(R Z806 u72 72),(R Z4782 u86 86),(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z1905,(R Z5338 u90 90),Z1905,Z1905⟩,⟨(R u84 Z2707 84),Z6034,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z267,Z3885,(R Z7446 u28 28),Z267⟩,⟨(R (R (R Z1073 u69 69) u86 86) u87 87),Z4890,(R (R (R Z1073 u69 69) u86 86) u87 87),(R (R (R Z1073 u69 69) u86 86) u87 87)⟩,⟨Z2058,Z5462,Z2058,Z2058⟩,⟨(R u121 Z2949 121),(R Z6254 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4231 u86 86),(R Z7758 u28 28),(R Z492 u90 90)⟩,⟨Z1461,(R Z5024 u107 107),Z1461,Z1461⟩,⟨(R u100 Z2286 100),Z5582,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6552 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z646 u69 69),Z4419,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u100 Z1740 100),(R Z5270 u86 86),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2525 57),(R Z5816 u107 107),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3446,(R Z6842 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,Z7211,(R u65 Z27 65)⟩,⟨Z859,Z4806,Z859,Z859⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5377 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2761,Z6102,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z327 71),Z4007,Z7481,(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),(R Z4926 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z5483,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6310 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4274 u90 90),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1566,(R Z5055 u120 120),Z1566,Z1566⟩,⟨(R u126 Z2377 126),(R Z5750 u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3317,Z6636,Z3317,Z3317⟩⟩,⟨⟨Z680,Z4622,Z680,Z680⟩,⟨Z1779,(R Z5286 u86 86),Z1779,Z1779⟩,⟨(R (R Z2585 u54 54) u58 58),Z5841,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3519,Z6899,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,Z7259,(R u65 Z62 65)⟩,⟨(R Z942 u20 20),Z4853,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1969,(R Z5393 u90 90),Z1969,Z1969⟩,⟨Z2830,Z6148,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z418 65),Z4042,(R Z7593 u28 28),(R u65 Z418 65)⟩,⟨Z1355,(R Z4944 u90 90),Z1355,Z1355⟩,⟨Z2185,Z5505,Z2185,Z2185⟩,⟨(R u121 Z3048 121),(R Z6362 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z573,(R (R Z4301 u90 90) u120 120),Z573,Z573⟩,⟨(R u96 Z1638 96),(R Z5212 u86 86),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 Z2441 111),(R Z5776 u120 120),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3353,Z6751,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),Z4690,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1852 100),(R Z5302 u86 86),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2629,(R Z5867 u120 120),Z2629,Z2629⟩,⟨Z3613,Z6938,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,Z7301,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4869 u107 107),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z5409 u90 90) u120 120),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R (R Z2875 u87 87) u120 120),Z6202,(R (R Z2875 u87 87) u120 120),(R (R Z2875 u87 87) u120 120)⟩⟩,⟨⟨Z460,Z4114,(R Z7737 u28 28),Z460⟩,⟨Z1391,(R Z4976 u120 120),Z1391,Z1391⟩,⟨Z2249,Z5560,Z2249,Z2249⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6456 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z597,Z4350,Z597,Z597⟩,⟨(R u65 Z1703 65),(R Z5231 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2485 111),(R Z5798 u107 107),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3415,Z6781,Z3415,Z3415⟩⟩,⟨⟨Z776,Z4746,Z776,Z776⟩,⟨(R u100 Z1868 100),(R Z5320 u90 90),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2664,Z5984,Z2664,Z2664⟩,⟨Z3670,Z7049,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,Z7182,(R u1 Z13 1)⟩,⟨(R u1 Z819 1),(R Z4788 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1919 u69 69),(R Z5365 u90 90),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2731,Z6048,Z2731,Z2731⟩⟩,⟨⟨Z291,Z3943,(R Z7451 u28 28),Z291⟩,⟨(R u30 Z1084 30),Z4894,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2083,Z5467,Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z6264,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z503,(R Z4239 u86 86),(R Z7764 u28 28),Z503⟩,⟨(R Z1495 u94 94),Z5031,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2313,Z5710,Z2313,Z2313⟩,⟨(R u111 Z3247 111),(R Z6564 u28 28),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R Z651 u69 69),Z4559,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u100 Z1749 100),(R (R Z5274 u86 86) u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2542 121),(R Z5825 u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3470,(R Z6847 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,Z7222,(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z4815,Z882,Z882⟩,⟨Z1953,(R Z5381 u90 90),Z1953,Z1953⟩,⟨Z2769,Z6112,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z335 7),(R Z4014 u107 107),(R Z7526 u28 28),(R u7 Z335 7)⟩,⟨(R u57 Z1251 57),(R Z4930 u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2145,(R Z5491 u120 120),Z2145,Z2145⟩,⟨(R u57 Z3019 57),Z6318,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z548,(R (R Z4279 u90 90) u107 107),Z548,Z548⟩,⟨(R Z1577 u32 32),(R (R Z5198 u86 86) u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u126 Z2386 126),(R Z5755 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3323,Z6672,Z3323,Z3323⟩⟩,⟨⟨Z693,Z4654,Z693,Z693⟩,⟨(R Z1790 u36 36),(R Z5290 u86 86),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2602,(R Z5851 u120 120),Z2602,Z2602⟩,⟨Z3527,(R Z6907 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,Z7274,(R u65 Z66 65)⟩,⟨(R u84 Z952 84),Z4857,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1974,(R Z5397 u90 90),Z1974,Z1974⟩,⟨Z2834,Z6170,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z427 65),(R Z4058 u90 90),Z7628,(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z4948 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2198,Z5534,Z2198,Z2198⟩,⟨(R Z3069 u107 107),Z6396,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z579,(R Z4306 u90 90),Z579,Z579⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5216 u86 86),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u111 (R Z2450 u107 107) 111),Z5781,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3372,Z6760,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),(R Z4711 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1856 100),(R Z5306 u86 86),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2642,(R Z5872 u120 120),Z2642,Z2642⟩,⟨Z3635,Z6944,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,(R Z7355 u28 28),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4873 u107 107) u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u71 Z2019 71),(R Z5413 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6210,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z467,(R Z4195 u86 86),(R Z7743 u28 28),Z467⟩,⟨(R u96 Z1426 96),(R Z5012 u107 107),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2258,Z5566,Z2258,Z2258⟩,⟨(R u126 Z3195 126),Z6472,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z615,Z4382,Z615,Z615⟩,⟨Z1717,(R Z5258 u86 86),Z1717,Z1717⟩,⟨(R u111 Z2490 111),(R Z5802 u107 107),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3424,Z6793,Z3424,Z3424⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4768 u86 86) u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1873,(R (R Z5324 u90 90) u120 120),Z1873,Z1873⟩,⟨Z2668,Z5996,Z2668,Z2668⟩,⟨Z3675,(R Z7085 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R Z7192 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z4792 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u69 69),(R Z5369 u90 90),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6064 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),(R Z3982 u86 86),Z7456,(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨(R u7 Z1143 7),(R Z4898 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),(R Z5473 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2957 121),Z6286,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z515,(R Z4247 u86 86),Z7838,Z515⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5044 u120 120),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5724 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u111 Z3257 111),Z6576,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4591 u107 107),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u100 Z1753 100),(R (R Z5278 u86 86) u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2550 121),(R Z5832 u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3491,Z6884,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R Z7228 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z4820,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1957,(R (R Z5385 u90 90) u107 107),Z1957,Z1957⟩,⟨(R u126 Z2806 126),Z6120,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4023,Z7562,(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R (R Z4934 u86 86) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5496 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z6328,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z555,(R Z4287 u90 90),Z555,Z555⟩,⟨(R u96 Z1585 96),(R (R Z5202 u86 86) u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2393 126),(R Z5759 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3328,Z6712,Z3328,Z3328⟩⟩,⟨⟨(R Z702 u94 94),Z4666,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1817 u107 107),(R Z5294 u86 86),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2610,Z5856,Z2610,Z2610⟩,⟨Z3564,Z6916,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7286,(R u65 Z70 65)⟩,⟨(R u84 Z998 84),Z4861,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1981 7),(R Z5401 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2842,Z6178,Z2842,Z2842⟩⟩,⟨⟨Z436,Z4067,(R Z7650 u28 28),Z436⟩,⟨Z1378,Z4952,Z1378,Z1378⟩,⟨(R Z2212 u47 47),(R Z5542 u107 107),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6412 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z587,Z4330,Z587,Z587⟩,⟨(R u1 Z1663 1),(R Z5221 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z5785,Z2454,Z2454⟩,⟨Z3382,Z6765,Z3382,Z3382⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4734 u86 86),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u100 Z1860 100),(R (R Z5310 u86 86) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2655,Z5964,Z2655,Z2655⟩,⟨Z3644,(R Z6994 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3866,Z7414,(R (R Z166 u20 20) u36 36)⟩,⟨Z1032,Z4878,Z1032,Z1032⟩,⟨Z2030,(R Z5417 u90 90),Z2030,Z2030⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),Z6218,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z479,(R Z4210 u86 86),(R Z7748 u28 28),Z479⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5016,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R Z2267 u36 36),Z5573,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 Z3201 126),(R Z6534 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z625,Z4394,Z625,Z625⟩,⟨Z1731,(R Z5262 u86 86),Z1731,Z1731⟩,⟨Z2507,(R Z5806 u107 107),Z2507,Z2507⟩,⟨Z3430,(R Z6808 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z787 96),(R Z4774 u86 86),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1888,(R Z5330 u90 90),Z1888,Z1888⟩,⟨(R (R Z2691 u20 20) u36 36),Z6006,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3691,(R Z7108 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,Z7197,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R (R Z4796 u90 90) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R (R Z5373 u90 90) u107 107),Z1931,Z1931⟩,⟨Z2749,Z6076,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z306 7),(R Z3987 u90 90),Z7468,(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),Z4903,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),(R (R Z5478 u107 107) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z6296,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z531,(R Z4258 u90 90),Z531,Z531⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5049,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u111 Z2332 111),Z5741,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u126 (R u96 Z3294 96) 126),Z6596,(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4599 u107 107),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1757,(R (R (R Z5282 u86 86) u107 107) u120 120),Z1757,Z1757⟩,⟨Z2576,(R Z5836 u120 120),Z2576,Z2576⟩,⟨Z3503,(R Z6891 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R Z7252 u28 28),(R u1 Z42 1)⟩,⟨Z932,Z4824,Z932,Z932⟩,⟨Z1963,(R (R Z5389 u90 90) u107 107),Z1963,Z1963⟩,⟨Z2826,Z6134,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),Z4034,(R Z7589 u28 28),(R u1 Z392 1)⟩,⟨(R u30 Z1294 30),(R Z4938 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2175,(R Z5500 u120 120),Z2175,Z2175⟩,⟨(R u57 Z3033 57),Z6342,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z564,(R Z4295 u90 90),Z564,Z564⟩,⟨Z1592,(R (R Z5206 u86 86) u90 90),Z1592,Z1592⟩,⟨(R u111 Z2430 111),Z5769,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3339,(R Z6738 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),Z4679,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1848 100),(R Z5298 u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2619,(R Z5861 u120 120),Z2619,Z2619⟩,⟨Z3579,Z6926,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,Z7294,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4865 u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u7 Z1993 7),(R (R Z5405 u90 90) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2865,(R Z6194 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z452,(R Z4087 u107 107),Z7687,Z452⟩,⟨Z1387,Z4969,Z1387,Z1387⟩,⟨Z2243,(R Z5553 u107 107),Z2243,Z2243⟩,⟨Z3119,Z6432,Z3119,Z3119⟩⟩,⟨⟨Z593,Z4339,Z593,Z593⟩,⟨(R u65 Z1692 65),(R Z5227 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z5793 u107 107) u120 120),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3388,Z6770,Z3388,Z3388⟩⟩,⟨⟨Z758,Z4741,Z758,Z758⟩,⟨(R u100 Z1864 100),(R Z5316 u90 90),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2660,Z5972,Z2660,Z2660⟩,⟨Z3651,(R Z6999 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R Z7424 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z4886 u120 120),Z1049,Z1049⟩,⟨(R Z2052 u36 36),Z5427,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2945 57),Z6236,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z488,(R (R Z4219 u86 86) u107 107),(R Z7753 u28 28),Z488⟩,⟨Z1447,Z5020,Z1447,Z1447⟩,⟨Z2281,Z5577,Z2281,Z2281⟩,⟨(R u126 Z3207 126),(R Z6544 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z632,Z4406,Z632,Z632⟩,⟨(R Z1735 u36 36),(R Z5266 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2516 57),(R Z5812 u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3439,Z6827,Z3439,Z3439⟩⟩,⟨⟨(R u96 Z796 96),(R Z4778 u86 86),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1899,(R Z5334 u90 90),Z1899,Z1899⟩,⟨(R u84 Z2696 84),Z6014,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3708,(R Z7132 u28 28),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,Z7175,(R u1 Z6 1)⟩,⟨Z811,(R Z4783 u86 86),Z811,Z811⟩,⟨Z1909,(R Z5339 u90 90),Z1909,Z1909⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6036,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z268,(R Z3911 u90 90),(R Z7447 u28 28),Z268⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z4891 u120 120),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u100 Z2061 100),Z5463,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2950 121),(R Z6256 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z493,(R Z4235 u86 86),(R Z7759 u28 28),Z493⟩,⟨Z1484,(R (R Z5026 u107 107) u120 120),Z1484,Z1484⟩,⟨(R u100 Z2288 100),Z5583,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6554 u28 28),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z647 u69 69),Z4546,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u100 Z1741 100),(R Z5271 u86 86),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2535 121),Z5817,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3447,(R Z6843 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,Z7214,(R u65 Z31 65)⟩,⟨Z864,Z4807,Z864,Z864⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5378 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2764,Z6104,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z329 71),Z4010,Z7482,(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),(R Z4927 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2131 u107 107),Z5486,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6312 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4275 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1571,(R (R Z5193 u86 86) u90 90),Z1571,Z1571⟩,⟨(R u126 Z2380 126),Z5752,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3318,Z6652,Z3318,Z3318⟩⟩,⟨⟨Z682,Z4623,Z682,Z682⟩,⟨Z1782,(R Z5287 u86 86),Z1782,Z1782⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5844 u120 120),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3521,Z6900,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,Z7260,(R u65 Z63 65)⟩,⟨Z943,Z4854,Z943,Z943⟩,⟨Z1971,(R (R Z5394 u90 90) u120 120),Z1971,Z1971⟩,⟨Z2831,Z6162,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z421 65),(R Z4054 u86 86),(R Z7595 u28 28),(R u65 Z421 65)⟩,⟨Z1358,(R Z4945 u90 90),Z1358,Z1358⟩,⟨Z2186,(R Z5506 u120 120),Z2186,Z2186⟩,⟨(R u121 Z3055 121),Z6368,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z574,(R (R Z4302 u90 90) u120 120),Z574,Z574⟩,⟨(R u96 (R u88 Z1640 88) 96),(R (R Z5213 u86 86) u107 107),(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨(R u111 Z2443 111),Z5777,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3355,(R Z6754 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),Z4691,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1853 100),(R Z5303 u86 86),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2632,Z5868,Z2632,Z2632⟩,⟨Z3620,Z6939,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,Z7302,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R Z4870 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2013 71),(R Z5410 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2876 u87 87) u120 120),Z6204,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨Z461,(R (R Z4190 u86 86) u90 90),(R Z7739 u28 28),Z461⟩,⟨Z1392,Z4977,Z1392,Z1392⟩,⟨Z2252,Z5562,Z2252,Z2252⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6460,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z598,(R Z4358 u120 120),Z598,Z598⟩,⟨(R u65 Z1704 65),(R (R Z5232 u86 86) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u111 Z2487 111),(R (R Z5799 u107 107) u120 120),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3417,(R Z6783 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z779 u32 32),(R Z4748 u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1869 100),(R Z5321 u90 90),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2665,(R Z5990 u28 28),Z2665,Z2665⟩,⟨Z3671,(R Z7058 u28 28),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3724,Z7186,(R u1 Z14 1)⟩,⟨(R u1 Z821 1),(R Z4789 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1920 u69 69),(R Z5366 u90 90),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2735,Z6052,Z2735,Z2735⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),Z3947,(R Z7452 u28 28),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨(R u30 Z1093 30),(R Z4895 u120 120),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2086 57),(R Z5470 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),Z6268,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z509,(R (R Z4243 u86 86) u120 120),(R Z7765 u28 28),Z509⟩,⟨(R Z1496 u94 94),Z5036,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5715,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u111 Z3254 111),(R Z6566 u28 28),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z652,Z4562,Z652,Z652⟩,⟨(R u100 Z1750 100),(R Z5275 u86 86),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2544 121),Z5826,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3471,Z6851,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3775,Z7223,Z35⟩,⟨Z883,Z4816,Z883,Z883⟩,⟨Z1954,(R (R Z5382 u90 90) u107 107),Z1954,Z1954⟩,⟨Z2770,Z6114,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z336 7),(R Z4015 u107 107),(R Z7527 u28 28),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R Z4931 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,Z5492,Z2151,Z2151⟩,⟨(R u57 Z3020 57),Z6320,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z550,(R Z4281 u90 90),Z550,Z550⟩,⟨(R u96 Z1580 96),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2388 126),(R Z5756 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3325,Z6684,Z3325,Z3325⟩⟩,⟨⟨Z696,Z4658,Z696,Z696⟩,⟨(R u100 Z1792 100),(R Z5291 u86 86),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2605,Z5853,Z2605,Z2605⟩,⟨Z3528,Z6908,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,Z7276,(R u65 Z67 65)⟩,⟨Z958,Z4858,Z958,Z958⟩,⟨Z1975,(R Z5398 u90 90),Z1975,Z1975⟩,⟨Z2836,Z6172,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z428 65),(R Z4059 u90 90),(R Z7645 u28 28),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R (R Z4949 u90 90) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2204,Z5535,Z2204,Z2204⟩,⟨Z3071,Z6400,Z3071,Z3071⟩⟩,⟨⟨Z581,(R Z4307 u90 90),Z581,Z581⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5218 u86 86),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u111 Z2451 111),Z5782,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3373,Z6762,Z3373,Z3373⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4714,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u100 Z1857 100),(R (R Z5307 u86 86) u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2645,Z5954,Z2645,Z2645⟩,⟨Z3637,Z6945,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3862,(R Z7358 u28 28),(R Z163 u36 36)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4874 u107 107),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5414 u90 90),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),Z6212,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z470,(R Z4198 u86 86),(R Z7744 u28 28),Z470⟩,⟨(R u96 Z1427 96),Z5013,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2261,Z5568,Z2261,Z2261⟩,⟨(R u126 Z3197 126),Z6476,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z620,Z4383,Z620,Z620⟩,⟨Z1720,(R (R Z5259 u86 86) u107 107),Z1720,Z1720⟩,⟨Z2493,(R Z5803 u107 107),Z2493,Z2493⟩,⟨Z3425,(R Z6796 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z783 u32 32),(R Z4769 u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1874,(R Z5325 u90 90),Z1874,Z1874⟩,⟨Z2671,Z5998,Z2671,Z2671⟩,⟨Z3677,(R Z7097 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7193,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4793 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R (R Z5370 u90 90) u120 120),Z1924,Z1924⟩,⟨(R (R Z2743 u54 54) u61 61),Z6068,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z3983 u86 86),Z7459,(R (R Z298 u69 69) u86 86)⟩,⟨(R u7 Z1145 7),Z4900,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R Z5474 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2958 121),Z6288,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z517,(R Z4251 u86 86),Z7851,Z517⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5045,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2321 u47 47) u61 61),Z5730,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3259,Z6580,Z3259,Z3259⟩⟩,⟨⟨Z657,(R Z4594 u107 107),Z657,Z657⟩,⟨(R u100 Z1754 100),(R (R Z5279 u86 86) u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2551 121),Z5833,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3498,Z6886,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R Z7249 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),Z4821,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1959,(R (R Z5386 u90 90) u107 107),Z1959,Z1959⟩,⟨(R u126 Z2815 126),Z6124,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4026,Z7566,(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z4935 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5497,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z6330,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z557,(R Z4290 u90 90),Z557,Z557⟩,⟨(R u96 Z1586 96),(R (R Z5203 u86 86) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u126 Z2394 126),(R Z5760 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3333,Z6713,Z3333,Z3333⟩⟩,⟨⟨(R Z703 u94 94),Z4667,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1845 100),(R (R Z5295 u86 86) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2611,(R Z5857 u120 120),Z2611,Z2611⟩,⟨Z3572,Z6917,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,Z7288,(R u65 Z71 65)⟩,⟨(R u84 Z999 84),Z4862,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1984 7),(R Z5402 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,Z6182,Z2848,Z2848⟩⟩,⟨⟨Z440,Z4082,(R Z7651 u28 28),Z440⟩,⟨Z1384,Z4956,Z1384,Z1384⟩,⟨Z2213,Z5544,Z2213,Z2213⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6416,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z588,Z4331,Z588,Z588⟩,⟨(R u1 Z1666 1),(R Z5224 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,(R Z5786 u120 120),Z2472,Z2472⟩,⟨Z3384,Z6766,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),(R Z4735 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1861 100),(R (R Z5311 u86 86) u120 120),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2656,Z5966,Z2656,Z2656⟩,⟨Z3645,(R Z6995 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3868,Z7416,(R u100 (R u84 Z183 84) 100)⟩,⟨Z1034,Z4883,Z1034,Z1034⟩,⟨Z2044,Z5420,Z2044,Z2044⟩,⟨(R u57 Z2939 57),Z6220,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z481,(R Z4211 u86 86),(R Z7749 u28 28),Z481⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5017,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R Z2268 u36 36),(R Z5574 u120 120),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3202 126),(R Z6536 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z628,Z4398,Z628,Z628⟩,⟨Z1732,(R Z5263 u86 86),Z1732,Z1732⟩,⟨(R u57 Z2509 57),(R (R Z5808 u107 107) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3433,Z6811,Z3433,Z3433⟩⟩,⟨⟨Z788,(R (R Z4775 u86 86) u107 107),Z788,Z788⟩,⟨Z1893,(R (R Z5331 u90 90) u107 107),Z1893,Z1893⟩,⟨(R (R Z2692 u20 20) u36 36),Z6008,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3692,(R Z7129 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,Z7198,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z4797 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,(R Z5374 u90 90),Z1937,Z1937⟩,⟨Z2751,Z6080,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z314 7),Z3990,Z7469,(R u7 Z314 7)⟩,⟨(R Z1151 u24 24),(R (R Z4921 u86 86) u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u121 Z2117 121),(R Z5479 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z6298,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z540,(R Z4259 u90 90),Z540,Z540⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5051 u120 120),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u111 Z2334 111),(R Z5744 u120 120),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u126 Z3302 126),Z6600,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4610 u107 107) u120 120),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1758,(R (R Z5283 u86 86) u107 107),Z1758,Z1758⟩,⟨(R (R Z2581 u54 54) u58 58),Z5837,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R Z7253 u28 28),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),Z4825,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1965,(R Z5390 u90 90),Z1965,Z1965⟩,⟨Z2827,Z6136,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z395 1),(R Z4037 u120 120),(R Z7590 u28 28),(R u1 Z395 1)⟩,⟨(R u30 Z1305 30),(R Z4941 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2177,Z5502,Z2177,Z2177⟩,⟨(R u57 Z3034 57),Z6348,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4297 u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1595,(R (R Z5207 u86 86) u90 90),Z1595,Z1595⟩,⟨(R u111 Z2431 111),(R Z5771 u120 120),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3341,Z6744,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),(R Z4682 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1849 100),(R Z5299 u86 86),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2620,Z5862,Z2620,Z2620⟩,⟨Z3609,Z6933,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R Z7297 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),Z4866,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1996 7),(R Z5406 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2868,(R Z6196 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z453,Z4091,(R Z7734 u28 28),Z453⟩,⟨Z1388,(R Z4970 u107 107),Z1388,Z1388⟩,⟨Z2245,(R Z5554 u107 107),Z2245,Z2245⟩,⟨Z3120,Z6444,Z3120,Z3120⟩⟩,⟨⟨Z594,Z4342,Z594,Z594⟩,⟨(R u65 Z1698 65),(R Z5228 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5794 u107 107),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3390,Z6774,Z3390,Z3390⟩⟩,⟨⟨Z765,(R Z4742 u107 107),Z765,Z765⟩,⟨(R u100 Z1865 100),(R Z5317 u90 90),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2661,Z5974,Z2661,Z2661⟩,⟨Z3661,Z7032,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,Z7429,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,Z4887,Z1067,Z1067⟩,⟨(R Z2053 u36 36),(R Z5428 u120 120),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2946 57),Z6240,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4223 u86 86),(R Z7754 u28 28),(R Z489 u90 90)⟩,⟨(R u30 Z1449 30),(R Z5021 u107 107),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u100 Z2282 100),(R Z5578 u120 120),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6546 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z635,Z4407,Z635,Z635⟩,⟨(R Z1736 u36 36),(R Z5267 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2518 57),(R Z5813 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3441,(R Z6839 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z797,(R Z4779 u86 86),Z797,Z797⟩,⟨Z1900,(R Z5335 u90 90),Z1900,Z1900⟩,⟨(R u84 Z2701 84),Z6022,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3710,(R Z7133 u28 28),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R Z7178 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z4784 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,(R Z5363 u90 90),Z1911,Z1911⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6040,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z269,Z3919,(R Z7448 u28 28),Z269⟩,⟨(R u30 Z1081 30),Z4892,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u100 Z2067 100),(R Z5464 u107 107),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2951 121),Z6260,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z496,(R Z4237 u86 86),(R Z7761 u28 28),Z496⟩,⟨Z1485,(R Z5027 u107 107),Z1485,Z1485⟩,⟨(R Z2291 u107 107),(R Z5584 u120 120),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6556 u28 28),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z649 u69 69),(R Z4554 u107 107),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1743,(R Z5272 u86 86),Z1743,Z1743⟩,⟨(R u121 Z2538 121),Z5823,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3454,(R Z6844 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R Z7217 u28 28),(R u65 Z32 65)⟩,⟨Z871,(R Z4810 u120 120),Z871,Z871⟩,⟨Z1951,(R (R Z5379 u90 90) u120 120),Z1951,Z1951⟩,⟨Z2766,Z6108,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z331 71),Z4011,(R Z7491 u28 28),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R (R Z4928 u86 86) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z5488,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6314,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z546,(R (R Z4277 u90 90) u107 107),Z546,Z546⟩,⟨Z1572,(R (R Z5194 u86 86) u90 90),Z1572,Z1572⟩,⟨(R u126 Z2382 126),(R Z5753 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3319,Z6656,Z3319,Z3319⟩⟩,⟨⟨Z683,Z4650,Z683,Z683⟩,⟨(R Z1787 u36 36),(R Z5288 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2593,Z5846,Z2593,Z2593⟩,⟨Z3522,Z6902,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,Z7270,(R u65 Z64 65)⟩,⟨(R u84 Z945 84),Z4855,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1972,(R Z5395 u90 90),Z1972,Z1972⟩,⟨Z2832,Z6164,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z422 65),(R Z4055 u86 86),(R Z7596 u28 28),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),(R Z4946 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2187,(R Z5507 u120 120),Z2187,Z2187⟩,⟨(R u121 Z3057 121),Z6376,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z576,(R (R Z4303 u90 90) u120 120),Z576,Z576⟩,⟨(R u96 (R u88 Z1641 88) 96),(R Z5214 u86 86),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u111 (R Z2448 u107 107) 111),Z5779,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3357,Z6757,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z733 71),(R Z4698 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1854 100),(R (R Z5304 u86 86) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2634,(R Z5869 u120 120),Z2634,Z2634⟩,⟨Z3632,Z6940,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R Z7322 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1011 84),(R Z4871 u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2016 71),(R Z5411 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2877 u87 87),Z6206,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨Z462,(R (R Z4191 u86 86) u90 90),(R Z7740 u28 28),Z462⟩,⟨Z1393,Z5007,Z1393,Z1393⟩,⟨Z2254,(R Z5563 u120 120),Z2254,Z2254⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6464,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z599,(R Z4359 u120 120),Z599,Z599⟩,⟨Z1706,(R Z5233 u86 86),Z1706,Z1706⟩,⟨(R u111 Z2488 111),(R Z5800 u107 107),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3420,Z6784,Z3420,Z3420⟩⟩,⟨⟨Z780,Z4749,Z780,Z780⟩,⟨(R u100 Z1870 100),(R Z5322 u90 90),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2666,(R Z5992 u28 28),Z2666,Z2666⟩,⟨Z3672,(R Z7072 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,Z7188,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R Z4790 u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u69 69),(R Z5367 u90 90),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2738,Z6056,Z2738,Z2738⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3974,Z7454,(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1099 u24 24) u54 54),Z4896,(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R u57 Z2089 57),Z5471,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z6272,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z512,(R Z4245 u86 86),(R Z7768 u28 28),Z512⟩,⟨(R Z1497 u94 94),Z5040,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5716,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3255,(R Z6568 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z653,(R Z4579 u120 120),Z653,Z653⟩,⟨(R u100 Z1751 100),(R Z5276 u86 86),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2547 121),Z5828,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3472,Z6872,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,Z7225,(R u1 Z36 1)⟩,⟨Z884,(R Z4817 u107 107),Z884,Z884⟩,⟨Z1955,(R (R Z5383 u90 90) u107 107),Z1955,Z1955⟩,⟨Z2771,Z6116,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z338 7),Z4019,(R Z7529 u28 28),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z4932 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5493,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6322,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z551,(R Z4283 u90 90),Z551,Z551⟩,⟨(R u96 Z1582 96),(R (R Z5200 u86 86) u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2390 126),(R Z5757 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3326,Z6688,Z3326,Z3326⟩⟩,⟨⟨(R Z699 u94 94),(R Z4662 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1794 100),(R Z5292 u86 86),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2607,(R Z5854 u120 120),Z2607,Z2607⟩,⟨Z3533,Z6910,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,Z7277,(R u65 Z68 65)⟩,⟨(R Z969 u87 87),(R Z4859 u107 107),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1976,(R Z5399 u90 90),Z1976,Z1976⟩,⟨Z2838,Z6174,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z430 65),Z4063,(R Z7647 u28 28),(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),(R Z4950 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2209,Z5538,Z2209,Z2209⟩,⟨(R (R Z3092 u58 58) u64 64),Z6404,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z583,(R Z4309 u90 90),Z583,Z583⟩,⟨(R u96 (R Z1655 u94 94) 96),(R (R Z5219 u86 86) u120 120),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u111 (R Z2452 u107 107) 111),(R Z5783 u120 120),(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3375,Z6763,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),(R Z4722 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1858 100),(R Z5308 u86 86),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2647,Z5958,Z2647,Z2647⟩,⟨Z3641,(R Z6961 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3863,(R Z7360 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1020 84),(R Z4875 u107 107),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u71 Z2022 71),(R (R Z5415 u90 90) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6214,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z473,(R Z4199 u86 86),(R Z7746 u28 28),Z473⟩,⟨(R u84 Z1428 84),Z5014,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2264 u36 36),(R Z5569 u120 120),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u126 Z3198 126),Z6488,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z621,(R Z4386 u107 107),Z621,Z621⟩,⟨Z1729,(R Z5260 u86 86),Z1729,Z1729⟩,⟨Z2498,(R (R Z5804 u107 107) u120 120),Z2498,Z2498⟩,⟨Z3427,Z6797,Z3427,Z3427⟩⟩,⟨⟨(R Z784 u32 32),(R Z4770 u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1876,(R Z5326 u90 90),Z1876,Z1876⟩,⟨Z2677,Z6002,Z2677,Z2677⟩,⟨Z3689,Z7100,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,Z7195,(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z4794 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R Z5371 u90 90),Z1925,Z1925⟩,⟨(R (R Z2744 u54 54) u61 61),Z6070,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3985 u90 90),Z7460,(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z4901 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),(R Z5475 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2959 121),Z6292,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z522,(R Z4254 u90 90),Z522,Z522⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5047,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u111 Z2323 111),Z5738,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u126 Z3291 126),Z6584,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4595 u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1755,(R (R Z5280 u86 86) u107 107),Z1755,Z1755⟩,⟨Z2556,Z5834,Z2556,Z2556⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3786,(R Z7250 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4822,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1960,(R (R (R Z5387 u90 90) u107 107) u120 120),Z1960,Z1960⟩,⟨(R (R Z2821 u86 86) u120 120),(R Z6130 u28 28),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨Z387,Z4027,(R Z7568 u28 28),Z387⟩,⟨(R Z1282 u90 90),(R Z4936 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2166,Z5498,Z2166,Z2166⟩,⟨(R u57 Z3031 57),Z6332,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z559,(R Z4291 u90 90),Z559,Z559⟩,⟨(R u96 Z1589 96),(R (R Z5204 u86 86) u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2396,(R Z5765 u120 120),Z2396,Z2396⟩,⟨Z3335,Z6731,Z3335,Z3335⟩⟩,⟨⟨(R Z704 u94 94),Z4670,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1846 100),(R Z5296 u86 86),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2612,Z5859,Z2612,Z2612⟩,⟨Z3574,Z6920,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7289,Z88⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4863,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u7 Z1987 7),(R Z5403 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2862,Z6184,Z2862,Z2862⟩⟩,⟨⟨Z447,Z4083,Z7659,Z447⟩,⟨Z1385,(R Z4957 u107 107),Z1385,Z1385⟩,⟨(R Z2214 u47 47),(R Z5548 u120 120),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3117,Z6424,Z3117,Z3117⟩⟩,⟨⟨Z590,(R Z4334 u107 107),Z590,Z590⟩,⟨(R u1 Z1672 1),(R Z5225 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5787 u120 120),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3385,Z6767,Z3385,Z3385⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4737,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u100 Z1862 100),(R Z5312 u86 86),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2658,Z5968,Z2658,Z2658⟩,⟨Z3647,(R Z6996 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3875,Z7418,(R u100 (R u84 Z187 84) 100)⟩,⟨Z1044,Z4884,Z1044,Z1044⟩,⟨Z2045,Z5423,Z2045,Z2045⟩,⟨(R u57 Z2940 57),Z6226,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,(R Z4215 u86 86),(R Z7750 u28 28),Z484⟩,⟨(R u96 Z1439 96),(R Z5018 u120 120),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u100 Z2279 100),Z5575,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3204 126),(R Z6538 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z629,Z4399,Z629,Z629⟩,⟨(R Z1733 u36 36),(R Z5264 u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u57 Z2512 57),(R Z5809 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3434,Z6813,Z3434,Z3434⟩⟩,⟨⟨(R u96 Z790 96),(R Z4776 u86 86),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1894,(R Z5332 u90 90),Z1894,Z1894⟩,⟨Z2694,Z6010,Z2694,Z2694⟩,⟨Z3696,(R Z7130 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,Z7201,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4798 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5375 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2755,Z6084,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z315 7),Z3994,Z7474,(R u7 Z315 7)⟩,⟨Z1235,(R Z4922 u86 86),Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R Z5480 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6300,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4269 u90 90),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1553,Z5053,Z1553,Z1553⟩,⟨(R u111 Z2336 111),Z5745,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6628,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4614 u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1763,(R (R Z5284 u86 86) u107 107),Z1763,Z1763⟩,⟨(R (R Z2582 u54 54) u58 58),Z5838,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3506,Z6894,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R Z7255 u28 28),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z4850 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1966,(R Z5391 u90 90),Z1966,Z1966⟩,⟨Z2828,Z6140,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z398 1),(R Z4038 u120 120),(R Z7591 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4942 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2180,(R Z5503 u120 120),Z2180,Z2180⟩,⟨(R u121 Z3045 121),Z6350,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4298 u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1605 u87 87),(R Z5208 u86 86),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u111 Z2435 111),Z5772,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3351,Z6749,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R Z4683 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1850 100),(R (R Z5300 u86 86) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2623,Z5864,Z2623,Z2623⟩,⟨Z3610,Z6934,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,Z7298,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4867,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u71 Z2007 71),(R Z5407 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2873 u87 87) u120 120),Z6198,(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩⟩,⟨⟨Z456,Z4094,(R Z7735 u28 28),Z456⟩,⟨Z1389,Z4972,Z1389,Z1389⟩,⟨Z2246,(R (R Z5556 u107 107) u120 120),Z2246,Z2246⟩,⟨Z3121,Z6448,Z3121,Z3121⟩⟩,⟨⟨Z595,Z4343,Z595,Z595⟩,⟨(R u65 Z1700 65),(R Z5229 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2482 111),(R Z5795 u107 107),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3412,Z6779,Z3412,Z3412⟩⟩,⟨⟨Z771,Z4744,Z771,Z771⟩,⟨(R u100 Z1866 100),(R (R Z5318 u90 90) u107 107),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2662,Z5978,Z2662,Z2662⟩,⟨Z3663,Z7038,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R Z7444 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),Z4888,(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨(R Z2055 u36 36),Z5429,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2947 57),Z6244,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4226 u86 86),(R Z7755 u28 28),(R Z490 u90 90)⟩,⟨(R u30 Z1450 30),(R Z5022 u107 107),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u100 Z2283 100),Z5580,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3211,(R Z6548 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z641,(R Z4410 u120 120),Z641,Z641⟩,⟨(R Z1738 u36 36),(R (R Z5268 u86 86) u107 107),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2522 57),(R (R Z5814 u107 107) u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3443,(R Z6840 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u96 Z800 96),(R Z4780 u86 86),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1902,(R Z5336 u90 90),Z1902,Z1902⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6028,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,⟨Z3712,(R Z7135 u28 28),Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38758 ok38758)
